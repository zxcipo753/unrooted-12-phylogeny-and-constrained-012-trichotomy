"""Finite checks of parent maps for laminar families, including equal clades."""

from itertools import combinations, product
from collections import Counter

stats = Counter()


def verify(x, *detail):
    if not x:
        raise RuntimeError(detail)


def forests(k):
    for p in product(range(k + 1), repeat=k):
        anc = []
        for i in range(1, k + 1):
            x = i
            seen = set()
            while x and x not in seen:
                seen.add(x)
                x = p[x - 1]
            if x:
                break
            anc.append(seen)
        else:
            yield tuple(anc)


def rel(a, b):
    return 1 if a <= b else 2 if b <= a else 0


def orders(k):
    # Parent ancestry is reversed relative to subset inclusion.
    indices = list(combinations(range(k), 2))
    coded = {tuple(rel(t[j], t[i]) for i, j in indices) for t in forests(k)}
    verify(len(coded) == (k + 1) ** (k - 1), k, len(coded))
    stats["labelled forests"] += len(coded)
    # Values on 4 labelled rows. Ties use the same global index order throughout.
    for x in product(range(1, 16), repeat=k):
        if any(x[i] & x[j] and x[i] & ~x[j] and x[j] & ~x[i] for i, j in indices):
            continue
        pattern = tuple(
            1 if not x[i] & ~x[j] else 2 if not x[j] & ~x[i] else 0 for i, j in indices
        )
        verify(pattern in coded, x, pattern)
        stats["laminar tuples including ties"] += 1


def splits(s, n):
    if not n:
        yield []
        return
    for x in range(1, min(s, n) + 1):
        for tail in splits(x, n - x):
            yield [x] + tail


if __name__ == "__main__":
    for k in range(1, 6):
        orders(k)
    print(dict(stats))
