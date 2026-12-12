"""Individual clade-extension queries on feasible order branches."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from random import Random
from verify_mixed_atlas import (
    directed_index,
    cell_index,
    all_columns,
    size,
    bits,
    order_branches,
    directed_close,
    factors,
    check,
)


def main():
    r = Random(224281)
    for n in (4, 5, 6):
        idx = directed_index(n)
        u = (1 << n) - 1
        masks = {c: cell_index(n, idx, c) for c in all_columns(n)}
        for mode in ("kF", "kP", "rP", "rF"):
            sc = 1 if mode.endswith("P") else 2
            rr = mode.startswith("r")
            pool = [c for c in masks if not rr or not c[sc] & ~1]
            count = [0, 0]
            queries = 0
            for _ in range(500):
                bit = 1 << r.randrange(size(idx[1][0]))
                allowed = [c for c in pool if masks[c] & bit]
                cs = tuple(r.choices(allowed, k=r.randint(2, 6)))
                if not rr and sum(bool(c[sc]) for c in cs) > 3:
                    continue
                for cols, up, sep in order_branches(cs, mode):
                    trees = idx[1][0]
                    for c in cols:
                        trees &= masks[c]
                    if not trees:
                        continue
                    queries += 1
                    for d in range(1, u):
                        if size(d) == 1:
                            continue
                        fam = [u, *bits(u)]
                        passed = (
                            directed_close(cols, (d,), fam)
                            and factors(cols, fam, mode, up, sep) is not None
                        )
                        expected = trees & idx[1][d]
                        check(
                            passed == bool(expected),
                            (mode, n, cs, cols, up, sep, d, passed, expected),
                        )
                        count[int(passed)] += 1
            print(n, mode, queries, count, flush=True)


if __name__ == "__main__":
    main()
