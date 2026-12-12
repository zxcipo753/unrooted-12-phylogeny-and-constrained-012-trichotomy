"""Additional one-sided tests using the root-bipartition oracle and planted trees."""

import sys, random
from pathlib import Path
from collections import Counter

sys.path.insert(0, str(Path(__file__).resolve().parent))
import linear_directed as t
import adversarial as a

o = t.o
R = random.Random(161290)
modes = Counter()


def check_go(n, cols, s, req, w, mode):
    ans = t.solve(n, cols, s, req)
    if (ans is not None) != w or w and not o.valid(n, cols, req, ans):
        raise ValueError((n, cols, s, req, w, mode))
    modes[mode + " " + str(w)] += 1


def V(n, x):
    return tuple(1 & (x >> i) for i in range(n))


def encode(n, cs, side):
    return [
        tuple(1 if s >> i & 1 else side if (b | c) >> i & 1 else 0 for i in range(n))
        for s, b, c in cs
    ]


def tiny():
    for n, k in [(4, 260), (5, 720), (6, 1300), (7, 1250), (8, 970)]:
        a.build(n)
        for _ in range(k):
            H = R.choice(a.h)
            reqs = R.choices(H, k=R.randrange(5))
            if R.randrange(5) == 0:
                reqs.append(R.randint(1, a.u))
            pre = [a.plant(H) for _ in range(R.randint(2, 12))]
            if R.random() < 0.45:
                pre.append(a.random_col())
            for side in [2, 3]:
                cs = tuple(
                    (s, p if side == 3 else 0, f if side == 2 else 0) for s, p, f in pre
                )
                b = a.full
                for d in reqs:
                    b &= a.mask[d]
                for c in cs:
                    b &= a.dc(c)
                check_go(
                    n,
                    encode(n, cs, side),
                    side,
                    tuple(V(n, x) for x in reqs),
                    bool(b),
                    "recursive topologies",
                )


def grow():
    for n in (9, 16, 31, 64, 121, 257):
        for rep in range(45):
            active = [1 << x for x in range(n)]
            H = active[:]
            while len(active) > 1:
                x = active.pop(R.randrange(len(active)))
                y = active.pop(R.randrange(len(active)))
                H.append(x | y)
                active.append(x | y)
            for side in (2, 3):
                cs = []
                for _ in range(R.choice([2, 3, 6, n, n + n // 2])):
                    x = R.choice(H[n:])
                    y = R.choice([z for z in H if not z & ~x] + [0])
                    s = x ^ y
                    if side == 3:
                        p = y & R.getrandbits(n)
                        f = 0
                    else:
                        p = 0
                        f = R.getrandbits(n) & ~x
                    cs.append((s, p, f))
                reqs = tuple(V(n, x) for x in R.sample(H, R.randrange(5)))
                check_go(n, encode(n, cs, side), side, reqs, True, "planted")
        cs = [(1 << i, 1 << (i + 1), 0) for i in range(n - 1)]
        check_go(n, encode(n, cs, 3), 3, (), True, "chain")
        cs.append((1 << (n - 1), 1, 0))
        check_go(n, encode(n, cs, 3), 3, (), False, "cycle")
        cs = [(3 << i, 0, 0) for i in range(n - 1)]
        check_go(n, encode(n, cs, 2), 2, (), True, "interval path")
        cs[0] = (3, 0, 1 << (n - 1))
        cs[-1] = (3 << (n - 2), 0, 1)
        check_go(n, encode(n, cs, 2), 2, (), False, "interval obstruction")


def ranges():
    for n in [2, 3, 5, 8, 12, 35, 67, 128, 256, 517]:
        for rep in range(230):
            seq = []
            ans = [-1] * n
            for j in range(R.randrange(1, n * 2)):
                l, r = sorted(R.sample(range(n + 1), 2))
                seq.append([(l, r)])
                for x in range(l, r):
                    if ans[x] == -1:
                        ans[x] = j
            if ans != t.first_hits(n, seq):
                raise ValueError("first hits")
            modes["range assignments"] += 1


if __name__ == "__main__":
    tiny()
    print(modes, flush=True)
    grow()
    ranges()
    print(modes, t.log, flush=True)
