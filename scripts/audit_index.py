"""Independent direct recount of every pin-group summary in a repeated stress run.
The expensive table rebuild is an audit, outside the recognition algorithm.
"""

from pathlib import Path
import sys
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_linear as s

t = s.t
tally = Counter()
base = t.Index.update


def audited(self, st, block, groups):
    base(self, st, block, groups)
    a, w = st.a, self.w
    tally["tables"] += 1
    parents, counts = {}, {}
    for c, items in enumerate(groups):
        h = st.par[items[0]]
        hits = [0] * a.m
        for x in items:
            if st.par[x] != h:
                raise ValueError("parent")
            for j in range(a.m):
                hits[j] += (st.summary[x][2 * (j // w) + 1] >> (j % w)) & 1
        if a.m >= w:
            for j, val in enumerate(hits):
                real = sum(
                    ((plane >> (j % w)) & 1) << power
                    for power, plane in enumerate(self.count[c][j // w])
                )
                if real != val:
                    raise ValueError(("count", j, val, real))
                tally["lane counts"] += 1
        parents.setdefault(h, []).append(c)
        for j, val in enumerate(hits):
            if val:
                counts.setdefault((h, j), set()).add(c)
    if len(set(self.label)) != len(groups) or max(self.label) > 2 * a.n - 2:
        raise ValueError("labels")
    for h, gs in parents.items():
        for j in range(a.m):
            ids = counts.get((h, j), set())
            if self.num[h][j] != len(ids) or self.total[h][j] != sum(
                self.label[c] for c in ids
            ):
                raise ValueError("parent summaries")
            for c in gs:
                if self.some[c][j // w] >> (j % w) & 1 != int(c in ids):
                    raise ValueError("pin OR")
                count = len(ids) - (c in ids)
                expected = (
                    -2 if count > 1 else -1 if count == 0 else next(iter(ids - {c}))
                )
                if self.external(c, h, j, groups) != expected:
                    raise ValueError(("target", c, j, ids))
                tally["external target tests"] += 1


if __name__ == "__main__":
    t.Index.update = audited
    s.tiny()
    s.grow()
    print(dict(tally))
