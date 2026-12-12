"""Finite checks for binary (1,2)-phylogeny and constrained persistence."""
import ast
from itertools import combinations, product
import json
from pathlib import Path
from random import Random


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def size(mask):
    return bin(mask).count("1")


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def cross(a, b):
    return bool(a & b and a & ~b and b & ~a)


def four(u, a, b):
    return cross(a, b) and bool(u & ~(a | b))


def orient(u, a):
    return u ^ a if a & 1 else a


def split_close(u, zeros, q, log=None, base=()):
    """Empty sides dropped, taxon bit 1 serves as the orientation marker."""
    h = list(base)
    known = {0, *h}

    def insert(a, reason):
        t = orient(u, a)
        if t in known:
            return True
        if any(cross(t, b) for b in h):
            return False
        h.append(t)
        known.add(t)
        if log is not None:
            log.append((t, reason))
        return True

    for a in q:
        if not insert(a, None):
            return None
    forced = set()
    for d in h:
        for z in zeros:
            if z not in forced and four(u, d, z):
                forced.add(z)
                for a in (z & d, z & ~d):
                    if not insert(a, (d, z)):
                        return None
    return tuple(h)


def topologies(n):
    """Labeled unrooted binary trees by insertion of the highest leaf."""
    if n == 1:
        yield ()
    elif n == 2:
        yield ((0, 1),)
    else:
        v = 2 * n - 3
        for edges in topologies(n - 1):
            old = tuple((a + int(a >= n - 1), b + int(b >= n - 1))
                        for a, b in edges)
            for i, (a, b) in enumerate(old):
                yield old[:i] + old[i + 1:] + ((a, v), (b, v), (n - 1, v))


def raw_patterns(n, edges):
    """Enumerate all vertex bits. Count monochromatic forest components."""
    vertices = n + max(0, n - 2)
    masks = [(1 << a) | (1 << b) for a, b in edges]
    leaf_mask = (1 << n) - 1
    ok = set()
    for zero in range(1 << vertices):
        c0 = size(zero)
        c1 = vertices - c0
        for e in masks:
            if zero & e == e:
                c0 -= 1
            elif not zero & e:
                c1 -= 1
        if c0 <= 2 and c1 <= 1:
            ok.add(zero & leaf_mask)
    return ok


def cut_sides(n, edges):
    sides = {0, (1 << n) - 1}
    for x, y in edges:
        seen = {x}
        for _ in range(len(edges)):
            for a, b in edges:
                if (a, b) != (x, y) and (a in seen or b in seen):
                    seen.update((a, b))
        a = sum(1 << i for i in seen if i < n)
        sides.update((a, ((1 << n) - 1) ^ a))
    return sides


def raw_index(n):
    t = 1 << n
    col, side = [0] * t, [0] * t
    count = 0
    for edges in topologies(n):
        ok = raw_patterns(n, edges)
        parts = cut_sides(n, edges)
        possible = {a | b for a in parts for b in parts if not a & b}
        check(ok == possible, ("split criterion", n, edges, ok ^ possible))
        for z in ok:
            col[z] |= 1 << count
        for x in parts:
            side[x] |= 1 << count
        count += 1
    check(count == (0, 1, 1, 1, 3, 15, 105, 945)[n], ("tree count", n))
    return col, side


def intersect(index, keys):
    t = index[0]
    for k in keys:
        t &= index[k]
    return t


def children(h):
    # Each nonmaximal member has a unique least proper superset.
    kids = {a: [] for a in h}
    for a in h:
        p = min((b for b in h if b != a and a & b == a),
                key=size, default=None)
        if p is not None:
            kids[p].append(a)
    return kids


def resolve(n, zeros, q=()):
    """None on rejection, otherwise (closed hierarchy, zero pieces)."""
    u = (1 << n) - 1
    if n < 2:
        return (), tuple((z, 0) for z in zeros)
    h = split_close(u, zeros, (u ^ 1,) + tuple(bits(u ^ 1)) + tuple(q))
    failed = set()
    while h is not None:
        many = next((t for t in children(h).values() if len(t) > 2), None)
        if many is None:
            chosen = []
            for z in zeros:
                if z in (0, u) or orient(u, z) in h:
                    chosen.append((z, 0))
                else:
                    d = next((a for a in h if four(u, a, z)), None)
                    check(d is not None, ("unresolved binary split", n, zeros, h))
                    chosen.append((z & d, z & ~d))
            return h, tuple(chosen)
        index = {clade: j for j, clade in enumerate(h)}
        for a, b in combinations(many, 2):
            key = tuple(sorted((index[a], index[b])))
            if key in failed:
                continue
            trial = split_close(u, zeros, (a | b,), base=h)
            if trial is not None:
                h = trial
                break
            failed.add(key)
        else:
            return None
    return None


def matrix(n, zeros):
    return tuple(tuple(int(not (z >> i) & 1) for z in zeros)
                 for i in range(n))


def make_unrooted(n, zeros, pieces):
    u = (1 << n) - 1
    flips = {}
    for j, pair in enumerate(pieces):
        for x in pair:
            if x and x != u:
                flips.setdefault(orient(u, x), []).append(j)
    # Ancestors first. A placement gets overwritten by its smaller clades.
    labels = [tuple(int(not z & 1) for z in zeros)]
    edges = []
    rows = [0] * n
    for a in sorted(flips, key=lambda y: -size(y)):
        parent = rows[(a & -a).bit_length() - 1]
        state = list(labels[parent])
        for j in flips[a]:
            state[j] ^= 1
        edges.append((parent, len(labels)))
        for b in bits(a):
            rows[b.bit_length() - 1] = len(labels)
        labels.append(tuple(state))
    return tuple(edges), tuple(labels), tuple(rows)


def graph(m, data, edges, labels, rows, alphabet):
    """Basic shape, labels, and taxon placements for raw graphs."""
    v = len(labels)
    if not v or len(edges) != v - 1 or len(data) != len(rows):
        return None
    if any(len(row) != m or any(x not in alphabet for x in row)
           for row in labels):
        return None
    if any(type(i) is not int or i < 0 or i >= v for i in rows):
        return None
    adj = [set() for _ in labels]
    for a, b in edges:
        if (type(a) is not int or type(b) is not int or min(a, b) < 0
                or max(a, b) >= v or a == b or a in adj[b]):
            return None
        adj[a].add(b)
        adj[b].add(a)
    seen = {0}
    todo = [0]
    while todo:
        a = todo.pop()
        for b in adj[a] - seen:
            seen.add(b)
            todo.append(b)
    return adj if len(seen) == v else None


def valid_raw(m, data, edges, labels, rows):
    """Direct test on the supplied graph. No split or event information."""
    adj = graph(m, data, edges, labels, rows, (0, 1))
    if adj is None or any(tuple(r) != tuple(labels[t]) for r, t in zip(data, rows)):
        return False
    for j in range(m):
        unseen = set(range(len(labels)))
        count = [0, 0]
        while unseen:
            a = unseen.pop()
            color = labels[a][j]
            count[color] += 1
            if count[0] > 2 or count[1] > 1:
                return False
            todo = [a]
            while todo:
                v = todo.pop()
                for w in adj[v]:
                    if w in unseen and labels[w][j] == color:
                        unseen.remove(w)
                        todo.append(w)
    return True


def valid_splits(u, zeros, q, h, pieces):
    if len(zeros) != len(pieces) or any(a < 0 or a > u for a in h):
        return False
    sides = {0, u} | set(h) | {u ^ a for a in h}
    if not set(q) <= sides or any(four(u, a, b) for a, b in combinations(h, 2)):
        return False
    for z, (a, b) in zip(zeros, pieces):
        if a not in sides or b not in sides or (a & b) or (a | b) != z:
            return False
    return True


def valid_log(u, zeros, q, log):
    """Check a purported successful derivation, including saturation."""
    sides = {0, u}
    initial = set(q) | {u ^ d for d in q}
    for a, reason in log:
        if a in sides or not 0 <= a <= u or any(four(u, a, b) for b in sides):
            return False
        if reason is None:
            if a not in initial:
                return False
        else:
            d, z = reason
            if d not in sides or z not in zeros or not four(u, d, z):
                return False
            if a not in {z & d, z & ~d, u ^ (z & d), u ^ (z & ~d)}:
                return False
        sides.update((a, u ^ a))
    return initial <= sides and all((a & z) in sides for a in sides
                                    for z in zeros if four(u, a, z))


def compare_unrooted(n, zeros, q, idx, family_counts, test_log=False):
    col, side = idx
    u = (1 << n) - 1
    compatible = intersect(col, zeros)
    expected = compatible & intersect(side, q)
    trace = [] if test_log else None
    h = split_close(u, zeros, q, trace)
    check(bool(expected) == (bool(compatible) and h is not None),
          ("extension", n, zeros, q, h))
    if h is not None:
        check(compatible & intersect(side, h) == expected, ("necessity", n, zeros, q))
        if test_log:
            check(valid_log(u, zeros, q, trace), ("log", n, zeros, q, trace))
    ans = resolve(n, zeros, q)
    check((ans is not None) == bool(expected), ("decision", n, zeros, q, ans))
    if ans is not None:
        check(valid_splits(u, zeros, q, *ans), ("invalid pieces", n, zeros, q, ans))
        tree = make_unrooted(n, zeros, ans[1])
        check(len(tree[0]) <= 2 * len(zeros) and
              valid_raw(len(zeros), matrix(n, zeros), *tree), ("raw", n, zeros, q, tree))
    family_counts[int(bool(expected))] += 1


def directed_close(cols, q):
    h = []

    def add(a):
        if not a or a in h:
            return True
        if any(cross(a, x) for x in h):
            return False
        h.append(a)
        return True

    if not all(add(d) for d in q):
        return False
    for d in h:
        for s, p, f in cols:
            if not s:
                continue
            if s != d and s & d == s and p & ~d:
                return False
            if cross(s, d):
                b = d & ~s
                if p & ~b or b & f or not add(d | s) or not add(b):
                    return False
    return True


def one_sided(n, cols, q=()):
    """Return pairs (gain, loss) for a uniform direction of pins."""
    check(not any(p for _, p, _ in cols) or not any(f for _, _, f in cols),
          "mixed pins supplied to one-sided solver")
    u = (1 << n) - 1
    pending = [i for i, (s, _, _) in enumerate(cols) if s]
    red = list(dict.fromkeys(d for d in q if d))
    if any(cross(a, b) for a, b in combinations(red, 2)):
        return None
    ans = [(u, u) if p else (0, 0) for _, p, _ in cols]
    while pending:
        black = {i: cols[i][0] | cols[i][1] for i in pending}
        w = black[pending[0]]
        old = 0
        while old != w:
            old = w
            for a in list(black.values()) + red:
                if w & a:
                    w |= a
        if w in red:
            red.remove(w)
            continue
        local = [i for i in pending if w & black[i]]
        local_cols = [(cols[i][0], cols[i][1], cols[i][2] & w) for i in local]
        for i in local:
            s, _, f = cols[i]
            d = w ^ s
            if not f & w and directed_close(local_cols, [a for a in red if w & a] + [d]):
                ans[i] = (w, d)
                pending.remove(i)
                if d and d not in red:
                    red.append(d)
                break
        else:
            return None
    return tuple(ans)


def make_directed(n, pairs):
    events = {}
    for j, (a, b) in enumerate(pairs):
        for w in (a, b):
            if w:
                events.setdefault(w, []).append(j)
    rows = [0] * n
    labels = [(0,) * len(pairs)]
    edges = []
    for w in sorted(events, key=lambda y: -size(y)):
        v = rows[(w & -w).bit_length() - 1]
        for j in events[w]:
            state = list(labels[v])
            state[j] += 1
            edges.append((v, len(labels)))
            v = len(labels)
            labels.append(tuple(state))
        for b in bits(w):
            rows[b.bit_length() - 1] = v
    return tuple(edges), tuple(labels), tuple(rows)


def valid_directed(n, cols, edges, labels, rows):
    """Check the root and every single event and pinned cell directly."""
    m = len(cols)
    adj = graph(m, range(n), edges, labels, rows, (0, 1, 2))
    if adj is None or any(labels[0]):
        return False
    marked = set()
    todo = [(0, -1)]
    while todo:
        v, parent = todo.pop()
        for w in adj[v]:
            if w == parent:
                continue
            delta = [j for j in range(m) if labels[v][j] != labels[w][j]]
            if len(delta) != 1:
                return False
            j = delta[0]
            code = j, labels[w][j]
            if code in marked or labels[w][j] != labels[v][j] + 1:
                return False
            marked.add(code)
            todo.append((w, v))
    for k, v in enumerate(rows):
        b = 1 << k
        for x, (s, p, f) in zip(labels[v], cols):
            if (x == 1) != bool(b & s) or (b & p and x != 2) or (b & f and x != 0):
                return False
    return True


def submasks(a):
    b = a
    while True:
        yield b
        if not b:
            return
        b = (b - 1) & a


def directed_index(n):
    """Enumerate legal ternary transitions on every rooted binary topology."""
    exact, clades = {}, [0] * (1 << n)
    for k, edges in enumerate(topologies(n + 1)):
        # The extra leaf n is the all-pre-gain stem.
        adj = [[] for _ in range(2 * n)]
        for a, b in edges:
            adj[a].append(b)
            adj[b].append(a)
        order = [(n, -1)]
        for v, p in order:
            order.extend((a, v) for a in adj[v] if a != p)
        desc = [int(v < n) << v for v in range(2 * n)]
        clades[0] |= 1 << k
        for v, p in reversed(order[1:]):
            desc[p] |= desc[v]
            clades[desc[v]] |= 1 << k
        # Edges are identified by their child, with -1 denoting no event.
        for gain in [-1] + list(range(n)) + list(range(n + 1, 2 * n)):
            for loss in ([-1] if gain < 0 else [-1] + [a for a, _ in order[1:]]):
                states = [0] * len(adj)
                for v, p in order[1:]:
                    states[v] = states[p] + int(v == gain)
                    if v == loss:
                        if states[v] != 1:
                            break
                        states[v] = 2
                else:
                    s = sum(1 << i for i in range(n) if states[i] == 1)
                    b = sum(1 << i for i in range(n) if states[i] == 2)
                    exact[s, b] = exact.get((s, b), 0) | (1 << k)
    return exact, clades


def cell_index(n, oracle, c):
    s, p, f = c
    allowed = 0
    for t in submasks(((1 << n) - 1) ^ (s | p | f)):
        allowed |= oracle[0].get((s, p | t), 0)
    return allowed


def compare_directed(n, cols, q, oracle, counts):
    unp = oracle[1][0]
    for col in cols:
        unp &= cell_index(n, oracle, col)
    expected = unp & intersect(oracle[1], q)
    check(bool(expected) == (bool(unp) and directed_close(cols, q)),
          ("directed extension", n, cols, q))
    ans = one_sided(n, cols, q)
    check((ans is not None) == bool(expected), ("directed decision", n, cols, q, ans))
    if ans is not None:
        events = list(q) + [x for ab in ans for x in ab]
        check(not any(cross(a, b) for a, b in combinations(events, 2)),
              ("directed clades", n, cols, q, ans))
        tree = make_directed(n, ans)
        check(len(tree[0]) <= 2 * len(cols) and valid_directed(n, cols, *tree),
              ("directed tree", n, cols, q, ans))
    counts[int(bool(expected))] += 1


def random_mixed(n, oracle, rng, tally):
    """Cross-check the small exact search itself on arbitrary mixed domains."""
    for _ in range(500):
        cols = []
        for _ in range(rng.randrange(1, 8)):
            states = [rng.randrange(4) for _ in range(n)]
            cols.append(tuple(sum(1 << i for i in range(n) if states[i] == val)
                              for val in (1, 2, 0)))
        feasible = oracle[1][0]
        for c in cols:
            feasible &= cell_index(n, oracle, c)
        ab = mixed_search(n, cols)
        check(bool(feasible) == (ab is not None), ("mixed oracle", n, cols))
        if ab is not None:
            check(valid_directed(n, cols, *make_directed(n, ab)), "mixed raw replay")
        tally[int(bool(feasible))] += 1


def directed_cases():
    rng = Random(225813)
    counts = {"pre": [0, 0], "post": [0, 0]}
    mixed_rng = Random(194036)
    mixed_tally = [0, 0]
    for n in range(1, 7):
        oracle = directed_index(n)
        random_mixed(n, oracle, mixed_rng, mixed_tally)
        u = (1 << n) - 1
        for mode in counts:
            cols = [(s, p if mode == "post" else 0, p if mode == "pre" else 0)
                    for s in range(u + 1) for p in submasks(u ^ s)]
            if n <= 3:
                for ab in product(cols, repeat=2):
                    for d in range(u + 1):
                        compare_directed(n, ab, (d,), oracle, counts[mode])
            else:
                for _ in range(2200):
                    case = tuple(rng.choice(cols) for _ in range(rng.randrange(1, 9)))
                    q = tuple(rng.randrange(u + 1) for _ in range(rng.randrange(3)))
                    compare_directed(n, case, q, oracle, counts[mode])
        if n == 4:
            mixed = ((2, 8, 0), (4, 2, 1))
            x, y = [cell_index(n, oracle, c) for c in mixed]
            d = oracle[1][9]
            check(x & y and x & d and y & d and not x & y & d and
                  directed_close(mixed, (9,)), "mixed extension counterexample")
    return {"one_sided": counts, "mixed_search": mixed_tally}


def mixed_search(n, cols):
    """Complete small oracle. Branch on inclusion for a crossing of lower bounds.

    Each branch increases a lower bound. No knowledge of the formula, path,
    or reduction is used. Singleton choices of pair relations are propagated.
    """
    u = (1 << n) - 1
    slots = range(2 * len(cols))
    pairs = tuple(combinations(slots, 2))

    def solve(lo, hi):
        while True:
            old = lo[:], hi[:]
            for i, (s, _, _) in enumerate(cols):
                a = 2 * i
                b = a + 1
                lo[b] |= lo[a] & ~s
                lo[a] = s | lo[b]
                hi[b] &= hi[a] & ~s
                hi[a] &= s | hi[b]
            if any(x & ~y for x, y in zip(lo, hi)):
                return None
            for a, b in pairs:
                ab = not lo[a] & ~hi[b]
                ba = not lo[b] & ~hi[a]
                separate = not lo[a] & lo[b]
                possible = ab + ba + separate
                if not possible:
                    return None
                if possible == 1:
                    if separate:
                        hi[a] &= ~lo[b]
                        hi[b] &= ~lo[a]
                    else:
                        x, y = (a, b) if ab else (b, a)
                        lo[y] |= lo[x]
                        hi[x] &= hi[y]
            if old == (lo, hi):
                break
        for a, b in pairs:
            if cross(lo[a], lo[b]):
                for x, y in ((a, b), (b, a)):
                    child = lo[:]
                    child[y] |= child[x]
                    result = solve(child, hi[:])
                    if result is not None:
                        return result
                return None
        return tuple(zip(lo[::2], lo[1::2]))

    return solve([x for s, p, _ in cols for x in (s | p, p)],
                 [x for s, _, f in cols for x in (u ^ f, u ^ (s | f))])


def signed_bit(lit):
    return 1 << (2 * abs(lit) - int(lit > 0))


def reduction(v, formula):
    # Row zero is t. Each clause block is a, d0..d3, s1..s3.
    n = 1 + 2 * v + 8 * len(formula)
    u = (1 << n) - 1
    cols = []
    for i in range(1, v + 1):
        inner = u & ~((1 << (1 + 2 * i)) - 1)
        for lit in (i, -i):
            cols.append((inner | signed_bit(lit), 1, 0))
    for k, clause in enumerate(formula):
        a = 1 << (1 + 2 * v + 8 * k)
        cols.append((a, 1 | (a << 4), a << 1))
        for j, lit in enumerate(clause):
            cols.append((a << (5 + j), (a << (j + 1)) | (a << (j + 2)),
                         signed_bit(lit)))
    return n, tuple(cols)


def from_assignment(truth, choices):
    """Explicit main path and attached branches. Indices of positions start at 0."""
    v = len(truth)
    m = 2 * v + 4 * len(choices)
    labels = [(0,) * m]
    edges = []
    rows = [-1] * (1 + 2 * v + 8 * len(choices))

    def event(parent, j):
        state = list(labels[parent])
        state[j] += 1
        edges.append((parent, len(labels)))
        labels.append(tuple(state))
        return len(labels) - 1

    def branch(x, start, base, left, right):
        for j in range(left, right):
            x = event(x, base + 1 + j)
            rows[start + 5 + j] = x
            x = event(x, base + 1 + j)
        for j in range(left, right + 1):
            rows[start + 1 + j] = x

    node = 0
    order = [(2 * i + int(not b), 2 * i + int(b)) for i, b in enumerate(truth)]
    for first, last in order:
        node = event(node, first)
        rows[1 + first] = node
        node = event(node, last)
    for k, pick in enumerate(choices):
        base = 2 * v + 4 * k
        start = 1 + 2 * v + 8 * k
        node = event(node, base + 1 + pick)
        rows[start + 5 + pick] = node
        node = event(node, base + 1 + pick)
        branch(node, start, base, 0, pick)
        node = event(node, base)
        rows[start] = node
        node = event(node, base)
        branch(node, start, base, pick + 1, 3)
    for first, last in reversed(order):
        node = event(node, first)
        rows[1 + last] = node
        node = event(node, last)
    rows[0] = node
    return tuple(edges), tuple(labels), tuple(rows)


def decode_truth(v, tree):
    edges, labels, rows = tree
    parent = {b: a for a, b in edges}

    def path(x):
        seq = [x]
        while seq[-1]:
            seq.append(parent[seq[-1]])
        return seq[::-1]

    spine = set(path(rows[0]))
    ranks = [len(spine.intersection(path(x))) for x in rows]
    return tuple(ranks[2 * j + 1] < ranks[2 * j + 2] for j in range(v))


def choices_for(truth, formula):
    return tuple(tuple(j for j, lit in enumerate(clause)
                       if truth[abs(lit) - 1] == (lit > 0)) for clause in formula)


def formula_test(v, formula, counts, exhaustive=True):
    n, cols = reduction(v, formula)
    check(len(cols) == 2 * v + 4 * len(formula) and
          all(s and size(p) <= 2 and size(f) <= 1 and not (s & p or s & f or p & f)
              for s, p, f in cols), ("domains", formula))
    satisfiable = False
    for t in product((False, True), repeat=v):
        for picks in product(*choices_for(t, formula)):
            satisfiable = True
            tree = from_assignment(t, picks)
            check(len(tree[0]) == 2 * len(cols) and valid_directed(n, cols, *tree)
                  and decode_truth(v, tree) == t, ("construction", formula, t, picks))
            counts["constructed"] += 1
    if exhaustive:
        ab = mixed_search(n, cols)
        check((ab is not None) == satisfiable, ("reduction decision", formula, ab))
        if ab is not None:
            tree = make_directed(n, ab)
            check(valid_directed(n, cols, *tree) and
                  all(choices_for(decode_truth(v, tree), formula)),
                  ("reduction decode", formula, ab))
        counts["searched"][int(satisfiable)] += 1
    else:
        counts["truth_tables"][int(satisfiable)] += 1


def reduction_cases():
    counts = {"constructed": 0, "searched": [0, 0], "truth_tables": [0, 0]}
    unary = tuple(product((1, -1), repeat=3))
    for length in (1, 2):
        for formula in product(unary, repeat=length):
            formula_test(1, formula, counts)
    for clause in product((1, -1, 2, -2), repeat=3):
        formula_test(2, (clause,), counts)
    # Test every sign pattern, orientation and subset of positions on the path.
    by_mask = [0, 0]
    for clause in unary:
        n, cols = reduction(1, (clause,))
        for value, mask in product((False, True), range(8)):
            fixed = list(cols)
            e = int(not value)
            late = e ^ 1
            fixed[e] = (cols[e][0], 1 | (1 << (late + 1)), 0)
            fixed[late] = (cols[late][0], 1, 1 << (e + 1))
            for j in range(3):
                s, p, f = cols[3 + j]
                fixed[3 + j] = (s, p | ((mask >> j) & 1), f | (1 ^ ((mask >> j) & 1)))
            ab = mixed_search(n, fixed)
            allowed = bool(mask) and all(value == (lit > 0) for j, lit in enumerate(clause)
                                         if mask & (1 << j))
            check(allowed == (ab is not None), ("position mask", clause, value, mask))
            if ab is not None:
                check(valid_directed(n, fixed, *make_directed(n, ab)), "mask witness")
            by_mask[int(allowed)] += 1
    counts["position_masks"] = by_mask
    # One clause with three independent signs, and formulas with shared variables.
    for signs in product((-1, 1), repeat=3):
        clause = tuple((i + 1) * x for i, x in enumerate(signs))
        formula_test(3, (clause,), counts)
    rng = Random(101128)
    for _ in range(24):
        formula = tuple(tuple(rng.choice((-2, -1, 1, 2)) for _ in range(3))
                        for _ in range(2))
        formula_test(2, formula, counts)
    for v in (2, 3):
        unsat = tuple(tuple(k * sign for k, sign in zip(range(1, v + 1), signs))
                      for signs in product((-1, 1), repeat=v))
        padded = tuple(c + c[:3 - v] for c in unsat)
        formula_test(v, padded, counts)
        for i in range(len(padded)):
            formula_test(v, padded[:i] + padded[i + 1:], counts, False)
    return counts


def pairings(rows):
    """All matchings of maximum cardinality, sufficient by extension."""
    if len(rows) < 2:
        yield ()
        return
    if len(rows) % 2:
        for p in pairings(rows[1:]):
            yield p
    for j in range(1, len(rows)):
        for p in pairings(rows[1:j] + rows[j + 1:]):
            yield (rows[0] | rows[j],) + p


def triple_comparison(n, col):
    triples = [z for z in range(1 << n) if size(z) == 3]
    match = list(pairings(tuple(1 << k for k in range(n))))
    hits = [sum(1 << k for k, pairs in enumerate(match) if any(a & z == a for a in pairs))
            for z in triples]
    cnt = [0, 0]

    def visit(i, trees, masks):
        if i == len(triples):
            check(bool(trees) == bool(masks), ("matching", n, trees, masks))
            cnt[int(bool(trees))] += 1
            return
        visit(i + 1, trees, masks)
        visit(i + 1, trees & col[triples[i]], masks & hits[i])

    visit(0, col[0], (1 << len(match)) - 1)
    check(sum(cnt) == 1 << len(triples), "triple family count")
    return cnt


def forcing_cases():
    """Enumerate every disjoint pair and oriented requirement, even formal splits."""
    totals = [0, 0]
    for n in range(1, 8):
        ground = frozenset(range(n))
        cuts = [(frozenset(i for i in ground if mask & (1 << i)), mask)
                for mask in range(1 << n)]
        for allocation in product(range(3), repeat=n):
            x, y, ones = (frozenset(i for i in ground if allocation[i] == k)
                          for k in range(3))
            zz = x | y
            mask = sum(1 << i for i in zz)
            for d, code in cuts:
                test = bool((zz & d) and (zz - d) and (ones & d) and (ones - d))
                totals[int(test)] += 1
                check(test == four((1 << n) - 1, code, mask), "quadrant predicate")
                if test:
                    other = ground - d
                    compatible = all(a <= d or a <= other or d <= a or other <= a
                                     for a in (x, y))
                    check(compatible == ({x, y} == {zz & d, zz - d}),
                          ("forcing", n, d, x, y))
    return {"tested": sum(totals), "four_crossings": totals[1]}


def unrooted_cases():
    rng = Random(1936012)
    stats = {}
    for n in range(1, 8):
        idx = raw_index(n)
        col, side = idx
        u = (1 << n) - 1
        hard = [z for z in range(u + 1) if size(z) >= 3 and size(u ^ z) >= 2]
        qlist = [a for a in range(2, u, 2) if 2 <= size(a) <= n - 2]
        check(all((col[z] == col[0]) == (z not in hard) for z in range(u + 1)),
              ("universal columns", n))
        if n <= 5:
            cnt = [0, 0]
            for j in range(len(hard) + 1):
                for zs in combinations(hard, j):
                    for k in range(max(0, n - 3) + 1):
                        for q in combinations(qlist, k):
                            compare_unrooted(n, zs, q, idx, cnt)
            stats["reduced_with_splits_n" + str(n)] = cnt
        else:
            cnt = [0, 0]
            if n == 7:
                check(not intersect(col, (7, 14, 30, 60, 120, 112, 96, 64, 0)),
                      "sliding zero sets restricted to rows 1,3,4,5,6,7,8")
            width = 3 if n == 6 else 2
            for j in range(width + 1):
                for zs in combinations(hard, j):
                    compare_unrooted(n, zs, (), idx, cnt)
            stats["reduced_width_" + str(width) + "_n" + str(n)] = cnt
            cnt = [0, 0]
            for k in range(15000):
                z = tuple(rng.sample(hard, rng.randint(1, 9)))
                q = tuple(rng.sample(qlist, rng.randint(0, 3)))
                compare_unrooted(n, z, q, idx, cnt, True)
            stats["sample_n" + str(n)] = cnt
            planted = [0, 0]
            for _ in range(500):
                t = 1 << rng.randrange(size(col[0]))
                allowed = [z for z in hard if col[z] & t]
                qq = [a for a in qlist if side[a] & t]
                z = tuple(rng.choice(allowed) for _ in range(12))
                q = tuple(rng.sample(qq, rng.randrange(len(qq) + 1)))
                compare_unrooted(n, z, q, idx, planted, True)
            stats["planted_n" + str(n)] = planted
        if n in (5, 6):
            stats["triple_topology_vs_matching_n" + str(n)] = triple_comparison(n, col)
        if n <= 4:
            # Labeled matrices, keeping duplicates and constants.
            cnt = [0, 0]
            for w in range(4):
                for z in product(range(1 << n), repeat=w):
                    compare_unrooted(n, z, (), idx, cnt)
            stats["ordered_width_3_n" + str(n)] = cnt
    return stats


def adversarial():
    cycle = (12, 10, 5, 3)  # zero masks for supports 12, 13, 24, 34
    data = matrix(4, cycle)
    star = (tuple((0, i) for i in range(1, 5)), ((1,) * 4,) + data, (1, 2, 3, 4))
    check(valid_raw(4, data, *star), "four-cycle star")
    check(one_sided(4, tuple((15 ^ z, 0, 0) for z in cycle)) is None, "rooted cycle")
    check(resolve(5, tuple(z | 16 for z in cycle)) is None, "outgroup obstruction")
    check(resolve(5, (7, 11, 21, 25)) is None, "triple obstruction")
    # A column with a single one on a star has a zero center.
    check(valid_raw(1, matrix(6, (62,)), tuple((0, i) for i in range(1, 7)),
                    ((0,),) + matrix(6, (62,)), tuple(range(1, 7))), "co-singleton")
    cases = [(0, ()), (0, (0, 0)), (1, (0, 1, 0, 1)), (2, (0, 1, 2, 3)),
             (4, cycle), (4, ()), (6, (0, 63, 7, 7, 56, 56)), (6, (42, 22, 29)),
             (6, (58, 50, 30)), (8, (0, 255, 15, 15, 240, 3, 3, 192)),
             (12, tuple(4095 ^ (15 << i) for i in range(9)))]
    sliding = tuple(15 << i for i in range(9))
    check(resolve(12, sliding) is None and
          all(split_close(4095, sliding, (a | b,)) is None
              for a, b in combinations(bits(4095), 2)), "all cherry trials fail")
    for n, z in cases:
        ans = resolve(n, z)
        check(ans is not None, ("adversarial instance", n, z))
        tree = make_unrooted(n, z, ans[1])
        check(len(tree[0]) <= 2 * len(z) and valid_raw(len(z), matrix(n, z), *tree),
              ("adversarial tree", n, z))
    no = (42, 22, 29)
    yes = (58, 50, 30)
    check(split_close(63, no, (46,)) is None and
          split_close(63, (), (46, 6, 16)) is not None and
          [z for z in no if four(63, 46, z)] == [22], "second-round conflict")
    check(valid_splits(63, no, (), (42, 20, 2, 8), ((42, 0), (2, 20), (8, 21))),
          "displayed six-row witness")
    log = []
    h = split_close(63, yes, (48,), log)
    check(h is not None and set(h) == {48, 16, 14, 10, 2}
          and valid_log(63, yes, (48,), log), "second-round success")
    for n, cols in [(0, ()), (0, ((0, 0, 0),)), (4, ()),
                    (4, ((0, 5, 0), (0, 0, 0), (7, 8, 0))),
                    (3, ((1, 0, 2), (1, 0, 4)))]:
        ab = one_sided(n, cols)
        check(ab is not None and valid_directed(n, cols, *make_directed(n, ab)),
              ("rooted boundary", n, cols))
    return len(cases)


def negative_controls():
    failures = []

    def reject(name, accepted):
        check(not accepted, ("control accepted", name))
        failures.append(name)

    path = ((0, 1), (1, 2))
    reject("two one components", valid_raw(1, ((1,), (1,)), path,
                                           ((1,), (0,), (1,)), (0, 2)))
    reject("three zero components", valid_raw(1, ((0,),) * 3,
            ((0, 1), (0, 2), (0, 3)), ((1,), (0,), (0,), (0,)), (1, 2, 3)))
    reject("cycle with isolated vertex", valid_raw(0, (), path + ((2, 0),), ((),) * 4, ()))
    reject("extra edge", valid_raw(0, (), path + ((2, 0),), ((),) * 3, ()))
    reject("self-loop", valid_raw(0, (), ((0, 0),), ((), ()), ()))
    reject("parallel edges", valid_raw(0, (), ((0, 1), (1, 0)), ((),) * 3, ()))
    reject("bad endpoint", valid_raw(0, (), ((0, 2),), ((), ()), ()))
    reject("empty tree", valid_raw(0, (), (), (), ()))
    reject("nonbinary ancestral state", valid_raw(1, (), (), ((2,),), ()))
    reject("wrong state width", valid_raw(1, (), (), ((),), ()))
    reject("row mismatch", valid_raw(1, ((0,),), (), ((1,),), (0,)))
    reject("missing placement", valid_raw(1, ((1,),), (), ((1,),), ()))
    reject("bad placement", valid_raw(1, ((1,),), (), ((1,),), (-1,)))
    reject("incompatible splits", valid_splits(15, (), (), (3, 5), ()))
    reject("overlapping pieces", valid_splits(31, (7,), (), (3, 1, 7), ((3, 7),)))
    reject("wrong union", valid_splits(31, (7,), (), (3, 4), ((3, 0),)))
    reject("absent split", valid_splits(31, (7,), (), (3,), ((3, 4),)))
    reject("missing requirement", valid_splits(31, (), (6,), (), ()))
    reject("crossing prescriptions", split_close(15, (), (3, 5)) is not None)
    zeros = (58, 50, 30)
    q = (48,)
    log = []
    split_close(63, zeros, q, log)
    reject("unsaturated closure", valid_log(63, zeros, q, log[:-1]))
    reject("unknown forcing split", valid_log(63, zeros, q, [(16, (48, 30))] + log))
    reject("wrong forced side", valid_log(63, zeros, q, log + [(8, (48, 30))]))
    reject("unjustified seed", valid_log(63, zeros, q, log + [(8, None)]))
    reject("unknown column", valid_log(63, zeros, q, log + [(8, (48, 24))]))
    reject("noncrossing source", valid_log(63, zeros, q, log + [(8, (48, 58))]))
    reject("post without gain", valid_directed(1, ((0, 1, 0),), ((0, 1),),
                                               ((0,), (2,)), (1,)))
    reject("two gains", valid_directed(2, ((3, 0, 0),), ((0, 1), (0, 2)),
                                       ((0,), (1,), (1,)), (1, 2)))
    reject("wrong post pin", valid_directed(1, ((0, 1, 0),), (), ((0,),), (0,)))
    reject("wrong pre pin", valid_directed(1, ((0, 0, 1),), path,
                                           ((0,), (1,), (2,)), (2,)))
    reject("wrong root", valid_directed(1, ((1, 0, 0),), (), ((1,),), (0,)))
    reject("forbidden (6)", directed_close(((1, 4, 0),), (3,)))
    reject("forced forbidden loss", directed_close(((3, 0, 4),), (6,)))
    reject("mixed obstruction", mixed_search(4, ((2, 8, 0), (4, 2, 1), (9, 0, 6)))
           is not None)
    check(len(set(failures)) == len(failures) >= 12, "control count")
    return failures


def ast_counts():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    nodes = list(ast.walk(tree))
    banned = {"eval", "exec", "compile", "__import__"}
    counts = [sum(isinstance(a, ast.Call) and
                  (getattr(a.func, "id", "") in banned or
                   getattr(a.func, "attr", "") in banned) for a in nodes),
              sum(isinstance(a, ast.Pass) for a in nodes),
              sum(isinstance(a, ast.Assert) for a in nodes),
              sum(isinstance(a, ast.ExceptHandler) for a in nodes)]
    check(counts == [0, 0, 0, 0], ("AST", counts))
    return counts


def main():
    result = {"ast": ast_counts(), "adversarial_yes": adversarial(),
              "negative_controls": negative_controls(), "count_order": ["NO", "YES"],
              "forcing": forcing_cases(), "unrooted": unrooted_cases(),
              "directed": directed_cases(),
              "reduction": reduction_cases(), "status": "PASS"}
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
