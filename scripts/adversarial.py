"""Root-bipartition oracle for testing unrooted, one-sided and mixed algorithms."""

from functools import cache
from random import Random
from pathlib import Path
from collections import Counter
import sys, json

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_mixed_atlas as mx, verify_onesided_and_obstructions as od, verify_unrooted_linear as ur

R = Random(56280139)
stats = Counter()


def insist(x, *args):
    if not x:
        raise ValueError(args)


def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


@cache
def roots(u):
    if u & (u - 1) == 0:
        return [(u,)]
    return [
        (u,) + x + y
        for a in subsets(u)
        if a < u and a & (u & -u)
        for x in roots(a)
        for y in roots(u ^ a)
    ]


def build(n):
    global h, mask, full, u
    dc.cache_clear()
    uc.cache_clear()
    roots.cache_clear()
    u = (1 << n) - 1
    h = roots(u)
    full = (1 << len(h)) - 1
    b = [bytearray((len(h) + 7) // 8) for _ in range(u + 1)]
    for k, H in enumerate(h):
        for c in H:
            b[c][k // 8] |= 1 << (k % 8)
    mask = [int.from_bytes(t, "little") for t in b]
    mask[0] = full


@cache
def dc(c):
    s, p, f = c
    z = 0
    for x in subsets(u ^ (s | p | f)):
        z |= mask[s | p | x] & mask[p | x]
    return z


@cache
def uc(z):
    ans = 0
    for a in subsets(z):
        b = z ^ a
        ans |= (mask[a] | mask[u ^ a]) & (mask[b] | mask[u ^ b])
    return ans


def V(y):
    return tuple((y >> j) & 1 for j in range(u.bit_length()))


def plant(H):
    a = R.choice(H)
    b = R.choice([0] + [x for x in H if x & a == x])
    return a ^ b, b & R.randint(0, u), (u ^ a) & R.randint(0, u)


def random_col():
    s = R.randint(0, u) if R.randrange(4) else 0
    p = R.randint(0, u) & ~s
    f = R.randint(0, u) & ~(p | s)
    return s, p, f


def identical(which, ans, want, info):
    insist((ans is not None) == bool(want), which, ans, bool(want), info)
    stats[which + " " + ("yes" if want else "no")] += 1


def mixed(n, q):
    for trial in range(q):
        H = R.choice(h)
        k = R.randint(2, 9)
        cols = tuple(
            plant(H) if trial % 2 or R.randrange(3) else random_col() for _ in range(k)
        )
        truth = full
        for c in cols:
            truth &= dc(c)
        for fn in (mx.structured, mx.sparse, mx.row_dp):
            ans = fn(n, cols)
            identical(fn.__name__, ans, truth, (n, cols))
            if ans is not None:
                insist(mx.valid_pairs(n, cols, ans), cols, ans)
        # Test a prescribed SINGLE clade and entire conditioned branches, not just the first returned witness.
        mode = R.choice(["kP", "kF", "rF", "rP"])
        ix = 1 if mode.endswith("P") else 2
        if mode.startswith("r"):
            z = 1 << R.randrange(n)
            cols = tuple(
                tuple(e if j != ix else e & z for j, e in enumerate(c)) for c in cols
            )
        elif sum(bool(c[ix]) for c in cols) > 4:
            continue
        want = full
        for c in cols:
            want &= dc(c)
        a = mx.asym(n, cols, mode)
        identical(mode, a, want, (n, cols))
        if a is not None:
            insist(mx.valid_pairs(n, cols, a), cols, a)
        if not want:
            continue
        for br, (cs, up, sep) in enumerate(mx.order_branches(cols, mode)):
            if br >= 20:
                break
            truth = full
            for c in cs:
                truth &= dc(c)
            if not truth:
                continue
            for d in range(1, u) if n <= 5 else [R.randrange(1, u) for i in range(14)]:
                if not d & (d - 1):
                    continue
                hh = [u] + [1 << i for i in range(n)]
                ok = (
                    mx.directed_close(cs, (d,), hh)
                    and mx.factors(cs, hh, mode, up, sep) is not None
                )
                insist(
                    ok == bool(truth & mask[d]),
                    "extension",
                    mode,
                    n,
                    cs,
                    up,
                    sep,
                    d,
                    hh,
                    ok,
                )
                stats["clade " + mode + " " + ("yes" if ok else "no")] += 1


def one(n, k):
    for i in range(k):
        H = R.choice(h)
        req = tuple(R.choices(H, k=R.randrange(4)))
        raw = [plant(H) if i % 2 else random_col() for _ in range(R.randrange(1, 11))]
        for s in (2, 3):
            cols = tuple((a, b if s == 3 else 0, c if s == 2 else 0) for a, b, c in raw)
            target = full
            for c in cols:
                target &= dc(c)
            for c in req:
                target &= mask[c]
            data = tuple(
                tuple(
                    1 if a & 1 << x else s if (b | c) & 1 << x else 0 for x in range(n)
                )
                for a, b, c in cols
            )
            od.run(n, data, s, tuple(map(V, req)), bool(target))
            stats["directed " + str(s) + " " + str(bool(target))] += 1


def zero(n, k):
    for i in range(k):
        H = R.choice(h)
        sides = set(H) | {u ^ t for t in H}

        def union():
            a = R.choice(sorted(sides))
            return a | R.choice([b for b in sorted(sides) if not a & b])

        req = R.choices(sorted(sides), k=R.randrange(4))
        zs = [union() if i % 2 else R.randint(0, u) for _ in range(R.randrange(1, 12))]
        if i % 3 == 0:
            zs.append(R.randint(0, u))
        target = full
        for z in zs:
            target &= uc(z)
        for z in req:
            target &= mask[z] | mask[u ^ z]
        data = tuple(V(u ^ z) for z in zs)
        ans, lab, *_ = ur.measured(n, data, tuple(map(V, req)))
        identical("unrooted", ans, target, (n, zs, req))
        if ans:
            insist(ur.validate(n, data, req, ans, lab), n, zs, req)


if __name__ == "__main__":
    for n, k in [(4, 800), (5, 1600), (6, 1800), (7, 1300), (8, 430)]:
        build(n)
        mixed(n, k)
        one(n, k // 2)
        zero(n, k)
        print(n, dict(stats), flush=True)
    print(json.dumps(dict(stats), sort_keys=True))
