"""Independent checks of the filter bound and both weight recurrences.
An antichain is a family of distinct nonempty proper maximal supports.
We relax the filter to the existence of an unpinned hierarchy displaying the loss.
Any set passing the actual algorithm's tests passes this relaxed filter.
"""

from pathlib import Path
from collections import Counter
from itertools import combinations
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import adversarial as ao
from check_forests import splits

rng = Random(338172)
stat = Counter()


def insist(x, *case):
    if not x:
        raise ValueError(case)


def antichains(options, chosen=()):
    yield chosen
    for i, x in enumerate(options):
        yield from antichains([y for y in options[i + 1 :] if x & ~y], chosen + (x,))


def connected(A):
    if not A:
        return False
    U = A[0]
    for _ in range(len(A)):
        for x in A:
            if x & U:
                U |= x
    return all(x & U for x in A)


def family(A, exhaust):
    u = ao.u
    valid = ao.full
    for s in A:
        valid &= ao.dc((s, 0, 0))
    if not valid:
        return
    paid = [s for s in A if ao.mask[u ^ s] & valid]
    if not paid:
        return
    if exhaust:
        fs = [l for r in range(1, len(A) + 1) for l in combinations(A, r)]
    else:
        fs = [A]
    for B in fs:
        if not connected(B):
            continue
        hits = [s for s in B if s in paid]
        total = 0
        for x in B:
            total |= x
        if total != u:
            stat["omitting a row"] += 1
            insist(len(hits) <= 2, "proper", u, B, hits)
        if any(x & y and (x | y) == u for x, y in combinations(B, 2)):
            stat["shortcut, not subject to cap"] += 1
            continue
        for s in hits:
            tmp = 0
            for x in B:
                if x != s:
                    tmp |= x
            insist(s & ~tmp, "private row", B, s)
            others = [x for x in B if x != s]
            insist(not others or connected(others), "disconnects", B, s)
            traces = [s & x for x in others if s & x]
            for x, y in combinations(traces, 2):
                insist(not (x & ~y and y & ~x), "not nested", B, s, x, y)
            stat["private rows and deletions"] += 1
        if total == u:
            stat["covering, no shortcut"] += 1
            insist(len(hits) <= 3, "cover", B, hits)
            if len(hits) == 3:
                stat["cap attained, possibly repeated"] += 1
    if u == 15 and set(A) == {3, 5, 9}:
        insist(len(paid) == 3, paid)
        stat["explicit tight example"] += 1


def arity():
    for r in range(3, 32):
        for c in splits(r - 1, r):
            for x in set(c):
                # Twice the discounted weights. The case without a tail is smaller.
                insist(sum(c) + max(0, r - x - 1) <= 2 * (r - 1), r, c, x)
                stat["arity inequalities"] += 1
        insist(4 * r + 3 * (r - 1) <= 11 * (r - 1), r)


if __name__ == "__main__":
    for n in (2, 3, 4, 5):
        ao.build(n)
        for A in antichains(list(range(1, ao.u))):
            stat["exhaustive n=" + str(n)] += 1
            family(A, True)
    for n in (6, 7, 8):
        ao.build(n)
        for rep in range(2100):
            H = rng.choice(ao.h)
            S = set()
            for _ in range(rng.randint(3, 10)):
                a = rng.choice(H)
                b = rng.choice([0] + [x for x in H if x != a and x & ~a == 0])
                if a ^ b != ao.u:
                    S.add(a ^ b)
            A = tuple(sorted(x for x in S if not any(x != y and not x & ~y for y in S)))
            family(A, False)
            stat["sampled n=" + str(n)] += 1
    arity()
    insist(stat["explicit tight example"] == 1, stat)
    print(dict(stat))
