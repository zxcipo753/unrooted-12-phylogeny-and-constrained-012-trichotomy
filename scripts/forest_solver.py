"""Parent-forest enumeration for kF and kP. The fixed point and the final
refinement use the same rules as verify_mixed_atlas.py.
"""

from pathlib import Path
from itertools import combinations, product
from random import Random
from collections import Counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import adversarial as a
from verify_mixed_atlas import refine, valid_pairs, valid_directed, make_directed

stats = Counter()


def orders(cs, mode):
    loss = mode == "kP"
    special = [i for i, c in enumerate(cs) if c[1 if loss else 2]]
    h = len(special)
    # Vertices 0..h-1 are the primary marks. Extra marks are gains.
    gain = {}
    if loss:
        for j, i in enumerate(special):
            if cs[i][0]:
                gain[j] = h + len(gain)
    r = h + len(gain)
    for parents in product(range(r + 1), repeat=r):
        anc = []
        for i in range(r):
            path = set()
            while i != r and i not in path:
                path.add(i)
                i = parents[i]
            if i != r:
                break
            anc.append(path)
        if len(anc) != r or any(g not in anc[v] for v, g in gain.items()):
            continue
        ops = []
        for v, w in combinations(range(h), 2):
            if v in anc[w]:
                v, w = w, v
            i, j = special[v], special[w]
            if w not in anc[v]:
                ops.append(("D", i, j))
            elif loss and v in gain and w not in gain:
                if w in anc[gain[v]]:
                    ops.append(("S", i, j))
                elif gain[v] in anc[w]:
                    ops.append(("N", i, j))
                else:
                    raise ValueError("incomparable ancestors")
            else:
                ops.append(("I", i, j))
        yield tuple(ops)


def strengthened(cols, mode):
    loss = mode == "kP"
    for relations in orders(cols, mode):
        if not loss and any(
            form == "D" and cols[i][0] & cols[j][0] for form, i, j in relations
        ):
            continue
        cs = [list(c) for c in cols]
        while True:
            prev = tuple(map(tuple, cs))
            for form, i, j in relations:
                si, pi, fi = cs[i]
                sj, pj, fj = cs[j]
                if form == "D":
                    cs[i][2] |= (pj if loss else sj | pj) & ~si
                    cs[j][2] |= (pi if loss else si | pi) & ~sj
                elif loss:
                    cs[j][1] |= pi
                    cs[i][2] |= (sj | fj) & ~si
                    if form == "S":
                        cs[j][1] |= si
                    elif form == "N":
                        cs[i][1] |= pj & ~si
                else:
                    cs[j][1] |= (si | pi) & ~sj
                    cs[i][2] |= fj
            if loss:
                for c in cs:
                    if c[0]:
                        continue
                    for s, _, _ in cs:
                        if s & c[1] and c[1] & ~s and not s & c[2]:
                            c[1] |= s
            if any(s & p or s & f or p & f for s, p, f in cs):
                break
            if tuple(map(tuple, cs)) == prev:
                up, sep = [], []
                for form, i, j in relations:
                    if form == "D":
                        sep.append((i, j))
                    elif form == "N" and not cs[j][1] & cs[i][0]:
                        up.append((j, i))
                    else:
                        up.append((i, j))
                yield prev, tuple(up), tuple(sep)
                break


def solve(n, cols, mode):
    if mode not in ("kF", "kP"):
        raise ValueError(mode)
    ans = [(0, 0)] * len(cols)
    ids = [i for i, (s, p, f) in enumerate(cols) if s | p]
    kept = tuple(cols[i] for i in ids)
    if not kept:
        return tuple(ans)
    for data, up, sep in strengthened(kept, mode):
        ab = refine(n, data, mode, up, sep)
        if ab is not None:
            for i, v in zip(ids, ab):
                ans[i] = v
            return tuple(ans)
    return None


def run():
    rng = Random(882403)
    for n in range(3, 9):
        a.build(n)
        for side in ("kP", "kF"):
            for t in range(250):
                cap = 2 if side == "kP" else 3
                original = []
                H = rng.choice(a.h)
                for j in range(rng.randint(2, 7)):
                    s, p, f = (
                        a.plant(H) if t % 2 or rng.randrange(4) else a.random_col()
                    )
                    if j >= cap:
                        if side == "kP":
                            p = 0
                        else:
                            f = 0
                    original.append((s, p, f))
                truth = a.full
                for col in original:
                    truth &= a.dc(col)
                val = solve(n, original, side)
                if (val is not None) != bool(truth):
                    raise ValueError((n, side, original, val))
                if val is not None and not (
                    valid_pairs(n, original, val)
                    and valid_directed(n, original, *make_directed(n, val))
                ):
                    raise ValueError(("replay", n, original, val))
                stats[side + " " + str(bool(truth))] += 1
    print(dict(stats))


if __name__ == "__main__":
    run()
