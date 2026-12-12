"""Finite checks for binary (1,2)-phylogeny and constrained persistence."""
import ast
from collections import deque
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
    """Full-scan unrooted closure reference. Row 0 (bit 1) orients sides."""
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


def directed_close(cols, q, h=None):
    """Full-scan directed closure reference."""
    if h is None:
        h = []
    forced = set()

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
        for j, (s, p, f) in enumerate(cols):
            if not s:
                continue
            if s != d and s & d == s and p & ~d:
                return False
            if j not in forced and cross(s, d):
                b = d & ~s
                if p & ~b or b & f or not add(d | s) or not add(b):
                    return False
                forced.add(j)
    return True


class ActiveHierarchy:
    """Unified active-node amortized closure for unrooted and one-sided modes."""

    def __init__(self, n, cols, mode):
        self.n = n
        self.u = (1 << n) - 1
        self.raw = tuple(cols)
        self.mode = mode
        self.free = mode == "u"
        self.root = (self.u ^ 1) if self.free else self.u
        leaves = list(bits(self.root))
        self.ch = {x: [] for x in leaves}
        if len(leaves) > 1:
            self.ch[self.root] = leaves
        self.items = []
        for i, col in enumerate(self.raw):
            if self.free:
                t, p, f = orient(self.u, col), 0, 0
            else:
                t, p, f = col
            if not t or (t in self.ch and not p):
                continue
            counts = {b: (int(bool(b & t)), int(bool(b & p))) for b in leaves}
            self.items.append([self.root, t, p, f, i, counts, size(t), size(p)])

    def copy(self):
        clone = ActiveHierarchy.__new__(ActiveHierarchy)
        clone.n = self.n
        clone.u = self.u
        clone.raw = self.raw
        clone.mode = self.mode
        clone.free = self.free
        clone.root = self.root
        clone.ch = {k: v[:] for k, v in self.ch.items()}
        clone.items = [
            [e[0], e[1], e[2], e[3], e[4], dict(e[5]), e[6], e[7]]
            for e in self.items
        ]
        return clone

    def name(self, x):
        return orient(self.u, x) if self.free else x

    def add(self, q):
        todo = deque(self.name(x) for x in q)
        charges = [0] * len(self.items)
        init_deg = [len(self.ch[e[0]]) if e[0] is not None else 0
                    for e in self.items]
        while todo:
            d = todo.popleft()
            if not d or d in self.ch:
                continue
            h = min((x for x in self.ch if x & d == d), key=size)
            inside = []
            outside = []
            for b in self.ch[h]:
                if not (b & d):
                    outside.append(b)
                elif b & d == b:
                    inside.append(b)
                else:
                    return False
            check(len(inside) >= 2 and len(outside) >= 1, ("grouping", d, h))
            old_deg = len(self.ch[h])
            for idx, entry in enumerate(self.items):
                loc, t, p, f, i, costs, t_sz, p_sz = entry
                if loc != h:
                    continue
                small = inside if len(inside) <= len(outside) else outside
                cnt = sum(costs[b][0] for b in small)
                pins = sum(costs[b][1] for b in small)
                if small is outside:
                    cnt = t_sz - cnt
                    pins = p_sz - pins
                check((cnt, pins) == (size(d & t), size(d & p)),
                      ("active counts", self.mode, h, d, t, p, cnt, pins))
                step_work = 1 + len(small)
                charges[idx] += step_work
                check(charges[idx] <= 3 * init_deg[idx],
                      ("amortization total", charges[idx], init_deg[idx]))
                d_sz = size(d)
                if 0 < cnt < d_sz and cnt < t_sz:
                    if self.free:
                        z = self.raw[i]
                        todo.append(orient(self.u, z & d))
                        todo.append(orient(self.u, z & ~d))
                    else:
                        b = d & ~t
                        if (p & ~b) or (f & b):
                            return False
                        todo.append(d | t)
                        todo.append(b)
                    entry[0] = None
                elif cnt == t_sz and d != t:
                    if pins != p_sz:
                        return False
                    new_deg = len(inside)
                    check(step_work <= 3 * (old_deg - new_deg),
                          ("move potential", step_work, old_deg, new_deg))
                    entry[0] = d
                elif d == t and not p:
                    entry[0] = None
                else:
                    new_deg = len(outside) + 1
                    check(step_work <= 3 * (old_deg - new_deg),
                          ("stay potential", step_work, old_deg, new_deg))
                    costs[d] = (cnt, pins)
            self.ch[h] = outside + [d]
            self.ch[d] = inside
        return True


def compress_rows(n, cols, mode):
    """Merge rows with equal binary profiles and aggregate pins per class."""
    groups = {}
    row_to_class = [0] * n
    for r in range(n):
        bit = 1 << r
        if mode == "u":
            key = tuple(int(not (z & bit)) for z in cols)
        else:
            key = tuple(int(bool(s & bit)) for s, _, _ in cols)
        cid = groups.get(key)
        if cid is None:
            cid = len(groups)
            groups[key] = cid
        row_to_class[r] = cid
    d = len(groups)
    class_masks = [0] * d
    for r, cid in enumerate(row_to_class):
        class_masks[cid] |= 1 << r

    def project(mask):
        return sum(1 << cid for cid, gm in enumerate(class_masks) if gm & mask)

    if mode == "u":
        reduced = tuple(project(z) for z in cols)
    else:
        reduced = tuple((project(s), project(p), project(f)) for s, p, f in cols)
    return d, reduced, tuple(row_to_class)


def refine_active(n, cols, mode, q=()):
    """Unified binary refinement using ActiveHierarchy and failed sibling pairs."""
    ah = ActiveHierarchy(n, cols, mode)
    if not ah.add(q):
        return None
    node_id = {node: idx for idx, node in enumerate(ah.ch)}
    failed = set()
    while True:
        many = next((kids for kids in ah.ch.values() if len(kids) > 2), None)
        if many is None:
            return ah
        for a, b in combinations(many, 2):
            ia, ib = node_id[a], node_id[b]
            key = (ia, ib) if ia < ib else (ib, ia)
            if key in failed:
                continue
            trial = ah.copy()
            if trial.add((a | b,)):
                ah = trial
                for node in ah.ch:
                    if node not in node_id:
                        node_id[node] = len(node_id)
                break
            failed.add(key)
        else:
            return None


def resolve_unrooted(n, zeros, q=()):
    """Unified unrooted solver on n rows (no row compression when q may be present)."""
    u = (1 << n) - 1
    if n < 2:
        return (), tuple((z, 0) for z in zeros)
    ah = refine_active(n, zeros, "u", q)
    if ah is None:
        return None
    check(all(e[0] is None for e in ah.items), ("unrooted live column at binary", n, zeros))
    h = tuple(ah.ch)
    chosen = []
    for z in zeros:
        if z in (0, u) or orient(u, z) in ah.ch:
            chosen.append((z, 0))
        else:
            d = next((a for a in ah.ch if four(u, a, z)), None)
            check(d is not None, ("unresolved binary split", n, zeros, h))
            chosen.append((z & d, z & ~d))
    return h, tuple(chosen)


def resolve_compressed(n, zeros):
    """Finite reference implementation of compressed unrooted recognition."""
    d, reduced, row_to_class = compress_rows(n, zeros, "u")
    if d > 2 * len(zeros) + 1:
        return None
    ans = resolve_unrooted(d, reduced)
    if ans is None:
        return None
    edges, labels, d_rows = make_unrooted(d, reduced, ans[1])
    expanded_rows = tuple(d_rows[cid] for cid in row_to_class)
    return edges, labels, expanded_rows


def one_sided_binary(n, cols, q=()):
    """Unified one-sided binary refinement using ActiveHierarchy."""
    if any(p for _, p, _ in cols) and any(f for _, _, f in cols):
        return None
    mode = "p" if any(p for _, p, _ in cols) else "f"
    u = (1 << n) - 1
    ans = [(u, u) if p else (0, 0) for _, p, _ in cols]
    if n <= 1:
        return tuple((s, 0) if s else ans[i] for i, (s, _, _) in enumerate(cols))
    ah = refine_active(n, cols, mode, q)
    if ah is None:
        return None
    for i, (s, p, f) in enumerate(cols):
        if not s:
            continue
        d = next((x for x in ah.ch if cross(x, s)), None)
        if d is not None:
            a, b = d | s, d & ~s
        else:
            t = s | p
            a = min((x for x in ah.ch if x & t == t), key=size)
            b = a & ~s
            if b:
                check(p and not f and s in ah.ch[a] and b in ah.ch[a],
                      ("binary location", i, ah.ch, cols))
        check(a in ah.ch and (not b or b in ah.ch) and not (p & ~b or b & f),
              ("binary endpoint", i, ah.ch, cols))
        ans[i] = a, b
    return tuple(ans)


def one_sided_compressed(n, cols):
    """Finite reference implementation of compressed one-sided recognition."""
    if any(p for _, p, _ in cols) and any(f for _, _, f in cols):
        return None
    mode = "p" if any(p for _, p, _ in cols) else "f"
    d, reduced, row_to_class = compress_rows(n, cols, mode)
    if d > 2 * len(cols) + 1:
        return None
    pairs = one_sided_binary(d, reduced)
    if pairs is None:
        return None
    edges, labels, d_rows = make_directed(d, pairs)
    expanded_rows = tuple(d_rows[cid] for cid in row_to_class)
    return edges, labels, expanded_rows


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
    if n >= 2:
        ah = ActiveHierarchy(n, zeros, "u")
        ok_ah = ah.add(q)
        base_full = split_close(u, zeros, (u ^ 1,) + tuple(bits(u ^ 1)) + tuple(q))
        check((base_full is not None) == ok_ah
              and (not ok_ah or set(base_full) == set(ah.ch)),
              ("active unrooted closure", n, zeros, q))
    if h is not None:
        check(compatible & intersect(side, h) == expected, ("necessity", n, zeros, q))
        if test_log:
            check(valid_log(u, zeros, q, trace), ("log", n, zeros, q, trace))
    ans = resolve_unrooted(n, zeros, q)
    check((ans is not None) == bool(expected), ("decision", n, zeros, q, ans))
    if ans is not None:
        check(valid_splits(u, zeros, q, *ans), ("invalid pieces", n, zeros, q, ans))
        tree = make_unrooted(n, zeros, ans[1])
        check(len(tree[0]) <= 2 * len(zeros)
              and valid_raw(len(zeros), matrix(n, zeros), *tree),
              ("raw", n, zeros, q, tree))
    if not q:
        comp_tree = resolve_compressed(n, zeros)
        check((comp_tree is not None) == bool(expected),
              ("compressed unrooted", n, zeros))
        if comp_tree is not None:
            check(len(comp_tree[0]) <= 2 * len(zeros)
                  and valid_raw(len(zeros), matrix(n, zeros), *comp_tree),
                  ("compressed raw", n, zeros, comp_tree))
    family_counts[int(bool(expected))] += 1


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


def splitting_cases(n, oracle):
    """Each bit compares realizability on the very same directed topology."""
    u = (1 << n) - 1
    universe = oracle[1][0]
    trees = (0, 1, 1, 3, 15, 105, 945)[n]
    check(universe == (1 << trees) - 1, ("directed topology count", n))
    columns = feasible = 0
    for s in range(1, u + 1):
        for f in submasks(u ^ s):
            rest = u ^ (s | f)
            single = {b: cell_index(n, oracle, (s, b, f)) for b in bits(rest)}
            for p in submasks(rest):
                if not p:
                    continue
                original = cell_index(n, oracle, (s, p, f))
                copies = universe
                for b in bits(p):
                    copies &= single[b]
                check(original == copies, ("post-loss splitting", n, s, p, f))
                columns += 1
                feasible += size(original)
    check(columns == 4**n - 2 * 3**n + 2**n, ("split column count", n))
    return trees * columns - feasible, feasible


def valid_certificate(n, cols, pairs, q=()):
    """Validate event pairs directly against Equation (4), range, and laminarity."""
    if len(pairs) != len(cols):
        return False
    u = (1 << n) - 1
    for (a, b), (s, p, f) in zip(pairs, cols):
        if not (0 <= a <= u and 0 <= b <= u):
            return False
        if a != (s | b) or (p & ~b) or (b & (s | f)):
            return False
    events = [x for x in q if x] + [x for ab in pairs for x in ab if x]
    return not any(cross(a, b) for a, b in combinations(events, 2))


def check_directed_answer(n, cols, q, feasible):
    """Verify unified one-sided binary refinement (and row compression when q empty)."""
    ans = one_sided_binary(n, cols, q)
    detail = n, cols, q, ans
    check((ans is not None) == feasible, ("directed decision", detail))
    if ans is not None:
        check(valid_certificate(n, cols, ans, q), ("certificate", detail))
        tree = make_directed(n, ans)
        check(len(tree[0]) <= 2 * len(cols) and valid_directed(n, cols, *tree),
              ("directed tree", detail))
    if all(x == 0 for x in q):
        comp_tree = one_sided_compressed(n, cols)
        check((comp_tree is not None) == feasible, ("compressed directed", detail))
        if comp_tree is not None:
            check(len(comp_tree[0]) <= 2 * len(cols)
                  and valid_directed(n, cols, *comp_tree),
                  ("compressed directed tree", detail))


def compare_directed(n, cols, q, oracle, counts, mode):
    unp = oracle[1][0]
    for col in cols:
        unp &= cell_index(n, oracle, col)
    expected = unp & intersect(oracle[1], q)
    u = (1 << n) - 1
    full_h = [u, *bits(u)]
    ok_full = directed_close(cols, q, full_h)
    ah = ActiveHierarchy(n, cols, mode)
    ok_ah = ah.add(q)
    check(ok_full == ok_ah and (not ok_full or set(full_h) == set(ah.ch)),
          ("active directed closure", mode, n, cols, q))
    check(bool(expected) == (bool(unp) and directed_close(cols, q)),
          ("directed extension", n, cols, q))
    check_directed_answer(n, cols, q, bool(expected))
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
            check(valid_certificate(n, cols, ab), ("mixed certificate", n, cols, ab))
            check(valid_directed(n, cols, *make_directed(n, ab)), "mixed raw replay")
        tally[int(bool(feasible))] += 1


def erase_bit(mask, i):
    return (mask & ((1 << i) - 1)) | ((mask >> (i + 1)) << i)


def verify_interval_path(n, supports, order):
    """Build and verify the serialized rooted interval path for a deletion of C_s."""
    m = len(supports)
    pos = {r: idx for idx, r in enumerate(order)}
    gains = [[] for _ in range(n)]
    losses = [[] for _ in range(n)]
    for j, sup in enumerate(supports):
        if not sup:
            continue
        idxs = [pos[r] for r in range(n) if (sup >> r) & 1]
        lo, hi = min(idxs), max(idxs)
        check(len(idxs) == hi - lo + 1, ("non-interval support", n, supports, order, j))
        gains[lo].append(j)
        losses[hi].append(j)
    labels = [(0,) * m]
    edges = []
    rows = [-1] * n
    cur = 0
    for step_idx, r in enumerate(order):
        for j in gains[step_idx]:
            st = list(labels[cur])
            st[j] = 1
            edges.append((cur, len(labels)))
            cur = len(labels)
            labels.append(tuple(st))
        rows[r] = cur
        for j in losses[step_idx]:
            st = list(labels[cur])
            st[j] = 2
            edges.append((cur, len(labels)))
            cur = len(labels)
            labels.append(tuple(st))
    # Confirm the constructed graph is genuinely a path (max degree <= 2).
    deg = [0] * len(labels)
    for a, b in edges:
        deg[a] += 1
        deg[b] += 1
    check(max(deg) <= 2, ("not a path", deg))
    dir_cols = tuple((sup, 0, 0) for sup in supports)
    check(valid_directed(n, dir_cols, tuple(edges), tuple(labels), tuple(rows)),
          ("interval path directed", n, supports, order))
    u = (1 << n) - 1
    zeros = [u ^ sup for sup in supports]
    bin_labels = tuple(tuple(int(x == 1) for x in lab) for lab in labels)
    check(valid_raw(m, matrix(n, zeros), tuple(edges), bin_labels, tuple(rows)),
          ("interval path unrooted", n, supports, order))


def check_cycle_deletions_constructive(s):
    """Verify compressed solvers and explicit interval-path witnesses for C_s deletions."""
    u = (1 << s) - 1
    edge_supports = [(1 << i) | (1 << ((i + 1) % s)) for i in range(s)]
    edge_zeros = [u ^ sup for sup in edge_supports]
    if s >= 5:
        check(resolve_compressed(s, edge_zeros) is None, ("unrooted C_s", s))
    else:
        tree = resolve_compressed(s, edge_zeros)
        check(tree is not None and valid_raw(s, matrix(s, edge_zeros), *tree),
              ("unrooted C_4", s))
    dir_cols = tuple((sup, 0, 0) for sup in edge_supports)
    check(one_sided_compressed(s, dir_cols) is None, ("directed C_s", s))
    # Every single-column deletion and every single-row deletion is feasible in all models,
    # both via the general compressed solvers and via the explicit serialized interval path.
    for i in range(s):
        sub_sup = edge_supports[:i] + edge_supports[i + 1:]
        sub_z = edge_zeros[:i] + edge_zeros[i + 1:]
        t_u = resolve_compressed(s, sub_z)
        check(t_u is not None and valid_raw(len(sub_z), matrix(s, sub_z), *t_u),
              ("C_s col del unrooted", s, i))
        sub_d = dir_cols[:i] + dir_cols[i + 1:]
        t_d = one_sided_compressed(s, sub_d)
        check(t_d is not None and valid_directed(s, sub_d, *t_d),
              ("C_s col del directed", s, i))
        col_order = tuple((i + 1 + k) % s for k in range(s))
        verify_interval_path(s, sub_sup, col_order)
        row_sup = [erase_bit(sup, i) for sup in edge_supports]
        u_sub = (1 << (s - 1)) - 1
        row_z = [u_sub ^ sup for sup in row_sup]
        t_ru = resolve_compressed(s - 1, row_z)
        check(t_ru is not None and valid_raw(s, matrix(s - 1, row_z), *t_ru),
              ("C_s row del unrooted", s, i))
        row_d = tuple((sup, 0, 0) for sup in row_sup)
        t_rd = one_sided_compressed(s - 1, row_d)
        check(t_rd is not None and valid_directed(s - 1, row_d, *t_rd),
              ("C_s row del directed", s, i))
        # Path order on remaining vertices after deleting vertex i (mapped by erase_bit).
        row_order = tuple(((i + 1 + k) % s) - int(((i + 1 + k) % s) > i)
                          for k in range(s - 1))
        verify_interval_path(s - 1, row_sup, row_order)


def directed_cases(unrooted_oracles):
    rng = Random(225813)
    counts = {"pre": [0, 0], "post": [0, 0]}
    mixed_rng = Random(194036)
    mixed_tally = [0, 0]
    split_tally = [0, 0]
    dir_oracles = {}
    for n in range(1, 7):
        oracle = directed_index(n)
        dir_oracles[n] = oracle
        for i, total in enumerate(splitting_cases(n, oracle)):
            split_tally[i] += total
        random_mixed(n, oracle, mixed_rng, mixed_tally)
        u = (1 << n) - 1
        for mode_name, mode_code in (("pre", "f"), ("post", "p")):
            cols = [(s, p if mode_code == "p" else 0, p if mode_code == "f" else 0)
                    for s in range(u + 1) for p in submasks(u ^ s)]
            if n <= 3:
                for ab in product(cols, repeat=2):
                    for d in range(u + 1):
                        compare_directed(n, ab, (d,), oracle, counts[mode_name], mode_code)
            else:
                for _ in range(2200):
                    case = tuple(rng.choice(cols) for _ in range(rng.randrange(1, 9)))
                    q = tuple(rng.randrange(u + 1) for _ in range(rng.randrange(3)))
                    compare_directed(n, case, q, oracle, counts[mode_name], mode_code)
        if n == 4:
            mixed = ((2, 8, 0), (4, 2, 1))
            x, y = [cell_index(n, oracle, c) for c in mixed]
            d = oracle[1][9]
            check(x & y and x & d and y & d and not x & y & d
                  and directed_close(mixed, (9,)), "mixed extension counterexample")
    # Direct binary-tree enumeration of minimal forbidden cycles C_s.
    cycle_stats = {"unrooted": {}, "directed": {}}
    for s in range(4, 8):
        u = (1 << s) - 1
        u_sub = (1 << (s - 1)) - 1
        sup = [(1 << i) | (1 << ((i + 1) % s)) for i in range(s)]
        zeros = [u ^ x for x in sup]
        col_s, _ = unrooted_oracles[s]
        col_sm1, _ = unrooted_oracles[s - 1]
        whole_u = bool(intersect(col_s, zeros))
        col_dels_u = [bool(intersect(col_s, zeros[:i] + zeros[i + 1:])) for i in range(s)]
        row_dels_u = [bool(intersect(col_sm1, [u_sub ^ erase_bit(x, i) for x in sup]))
                      for i in range(s)]
        check(whole_u == (s == 4) and all(col_dels_u) and all(row_dels_u),
              ("cycle oracle unrooted", s, whole_u, col_dels_u, row_dels_u))
        cycle_stats["unrooted"][str(s)] = {"feasible": whole_u,
                                           "row_deletions_yes": sum(row_dels_u),
                                           "col_deletions_yes": sum(col_dels_u)}
        if s <= 6:
            d_s = dir_oracles[s]
            d_sm1 = dir_oracles[s - 1]

            def dir_feasible(m_n, oracle_d, supports):
                w = oracle_d[1][0]
                for x in supports:
                    w &= cell_index(m_n, oracle_d, (x, 0, 0))
                return bool(w)

            whole_d = dir_feasible(s, d_s, sup)
            col_dels_d = [dir_feasible(s, d_s, sup[:i] + sup[i + 1:]) for i in range(s)]
            row_dels_d = [dir_feasible(s - 1, d_sm1, [erase_bit(x, i) for x in sup])
                          for i in range(s)]
            check((not whole_d) and all(col_dels_d) and all(row_dels_d),
                  ("cycle oracle directed", s, whole_d, col_dels_d, row_dels_d))
            cycle_stats["directed"][str(s)] = {"feasible": whole_d,
                                               "row_deletions_yes": sum(row_dels_d),
                                               "col_deletions_yes": sum(col_dels_d)}
    for s in range(4, 11):
        check_cycle_deletions_constructive(s)
    check(counts == {"pre": [4055, 8719], "post": [5361, 7413]}, "one-sided coverage")
    check(mixed_tally == [1079, 1921], "mixed coverage")
    check(split_tally == [2396808, 218138], "splitting coverage")
    return {"one_sided": counts, "mixed_search": mixed_tally,
            "post_loss_splitting": split_tally, "cycles": cycle_stats}


def active_and_compression_cases():
    """Cross-check active-node closure vs full scan and row compression across modes."""
    rng = Random(87531)
    closure_counts = {"u": [0, 0], "p": [0, 0], "f": [0, 0]}
    comp_counts = {"u": [0, 0], "p": [0, 0], "f": [0, 0]}

    def single_cols(n, mode):
        if mode == "u":
            return list(range(1 << n))
        out = []
        for cell in product(range(3), repeat=n):
            s = sum(1 << i for i, y in enumerate(cell) if y == 1)
            p = sum(1 << i for i, y in enumerate(cell) if y == 2)
            out.append((s, p, 0) if mode == "p" else (s, 0, p))
        return out

    def test_closure(n, mode, cols, q):
        u = (1 << n) - 1
        if mode == "u":
            base = (u ^ 1,) + tuple(bits(u ^ 1))
            plain = split_close(u, cols, base + tuple(q))
        else:
            base = [u, *bits(u)]
            plain = base if directed_close(cols, q, base) else None
        ah = ActiveHierarchy(n, cols, mode)
        ok = ah.add(q)
        check((plain is not None) == ok and (not ok or set(plain) == set(ah.ch)),
              ("active vs full", n, mode, cols, q))
        closure_counts[mode][int(ok)] += 1

    def test_compression(n, mode, cols):
        if mode == "u":
            plain = resolve_unrooted(n, cols)
            comp = resolve_compressed(n, cols)
            check((plain is not None) == (comp is not None),
                  ("compress unrooted", n, cols))
            if comp is not None:
                check(len(comp[0]) <= 2 * len(cols)
                      and valid_raw(len(cols), matrix(n, cols), *comp),
                      ("compress unrooted replay", n, cols))
            yes = plain is not None
        else:
            plain = one_sided_binary(n, cols)
            comp = one_sided_compressed(n, cols)
            check((plain is not None) == (comp is not None),
                  ("compress directed", n, mode, cols))
            if comp is not None:
                check(len(comp[0]) <= 2 * len(cols)
                      and valid_directed(n, cols, *comp),
                      ("compress directed replay", n, mode, cols))
            yes = plain is not None
        comp_counts[mode][int(yes)] += 1

    for mode in ("u", "p", "f"):
        for n in (3, 4, 5):
            u = (1 << n) - 1
            qs = [a for a in range(1, u) if size(a) > 1 and (mode != "u" or not (a & 1))]
            for col in single_cols(n, mode):
                for pair in combinations(qs, 2):
                    test_closure(n, mode, (col,), pair)
        for n in range(3, 11):
            batch = single_cols(n, mode) if n <= 6 else None
            for it in range(900):
                m_cnt = rng.randrange(1, 10)
                if batch is not None:
                    cols = tuple(rng.choice(batch) for _ in range(m_cnt))
                else:
                    raw = []
                    for _ in range(m_cnt):
                        s = rng.getrandbits(n)
                        p = rng.getrandbits(n) & ~s
                        raw.append(s if mode == "u" else
                                   ((s, p, 0) if mode == "p" else (s, 0, p)))
                    cols = tuple(raw)
                if it % 2:
                    parts = list(bits((1 << n) - 1))
                    q = []
                    for _ in range(rng.randrange(1, n)):
                        a = parts.pop(rng.randrange(len(parts)))
                        b = parts.pop(rng.randrange(len(parts)))
                        parts.append(a | b)
                        q.append(a | b)
                    rng.shuffle(q)
                else:
                    q = [rng.getrandbits(n) for _ in range(rng.randrange(1, 5))]
                test_closure(n, mode, cols, q)
                if it % 3 == 0:
                    test_compression(n, mode, cols)
        for cols in product(single_cols(3, mode), repeat=2):
            test_compression(3, mode, cols)
    # Explicit d > 2m + 1 early-rejection checks (all 8 distinct 3-bit rows with m=3).
    cube_z = tuple(sum(1 << r for r in range(8) if not ((r >> j) & 1)) for j in range(3))
    cube_d = tuple((255 ^ z, 0, 0) for z in cube_z)
    check(compress_rows(8, cube_z, "u")[0] == 8
          and resolve_compressed(8, cube_z) is None
          and resolve_unrooted(8, cube_z) is None, "cube unrooted d > 2m+1")
    check(compress_rows(8, cube_d, "f")[0] == 8
          and one_sided_compressed(8, cube_d) is None
          and one_sided_binary(8, cube_d) is None, "cube directed d > 2m+1")
    check(closure_counts == {"u": [5298, 3758], "p": [69555, 14271], "f": [64178, 19648]},
          ("active closure coverage", closure_counts))
    check(comp_counts == {"u": [574, 1890], "p": [1515, 1614], "f": [1318, 1811]},
          ("row compression coverage", comp_counts))
    tot_closure = sum(sum(v) for v in closure_counts.values())
    tot_comp = sum(sum(v) for v in comp_counts.values())
    check(tot_closure == 176708 and tot_comp == 8722,
          ("active/compression coverage", tot_closure, tot_comp))
    return {"closure": closure_counts, "compression": comp_counts,
            "closure_total": tot_closure, "compression_total": tot_comp}


def mixed_search(n, cols):
    """Complete small oracle. Branch on inclusion for a crossing of lower bounds.

    Propagates certificate constraints, singleton pair relations, and the general
    laminar implication S_i proper-subset X => A_i subset X. No knowledge of the
    formula, path, or reduction is used.
    """
    u = (1 << n) - 1
    slots = range(2 * len(cols))
    pairs = tuple(combinations(slots, 2))
    supports = tuple((i, s) for i, (s, _, _) in enumerate(cols) if s)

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
            for i, s in supports:
                a = 2 * i
                for x in slots:
                    if x != a and (lo[x] & s == s) and (lo[x] & ~s):
                        lo[x] |= lo[a]
                        hi[a] &= hi[x]
            if any(x & ~y for x, y in zip(lo, hi)):
                return None
            for a, b in pairs:
                ab = not (lo[a] & ~hi[b])
                ba = not (lo[b] & ~hi[a])
                separate = not (lo[a] & lo[b])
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


def reduction_exact(v, formula):
    """Split post-loss pins in increasing row order. The last row is r."""
    n, cols = reduction(v, formula)
    r = 1 << n
    return n + 1, tuple((s, b, f or r) for s, p, f in cols for b in bits(p))


def reduction_one_pin(v, formula):
    """Single pin per column (|P|+|F|=1, k_both=0) with 4c private rows at the end."""
    c = len(formula)
    n_base = 1 + 2 * v + 8 * c
    n = n_base + 4 * c
    u = (1 << n) - 1
    cols = []
    for i in range(1, v + 1):
        inner = u & ~((1 << (1 + 2 * i)) - 1)
        for lit in (i, -i):
            cols.append((inner | signed_bit(lit), 1, 0))
    for k, clause in enumerate(formula):
        a = 1 << (1 + 2 * v + 8 * k)
        d0, d1, d2, d3 = a << 1, a << 2, a << 3, a << 4
        s1, s2, s3 = a << 5, a << 6, a << 7
        priv = 1 << (n_base + 4 * k)
        blocks = (
            (a, priv, 1, d3, d0),
            (s1, priv << 1, d0, d1, signed_bit(clause[0])),
            (s2, priv << 2, d1, d2, signed_bit(clause[1])),
            (s3, priv << 3, d2, d3, signed_bit(clause[2])),
        )
        for z, zp, p, q, f in blocks:
            cols.append((z, p, 0))
            cols.append((z, q, 0))
            cols.append((z | zp, 0, f))
    return n, tuple(cols)


def valid_exact(v, c, n, cols):
    u = (1 << n) - 1
    return (n == 2 + 2 * v + 8 * c and len(cols) == 2 * v + 8 * c
            and all(0 < s <= u and 0 < p <= u and 0 < f <= u
                    and size(p) == size(f) == 1 and not (s & p or s & f or p & f)
                    for s, p, f in cols))


def valid_one_pin(v, c, n, cols):
    u = (1 << n) - 1
    if n != 1 + 2 * v + 12 * c or len(cols) != 2 * v + 12 * c:
        return False
    for s, p, f in cols:
        if not (0 < s <= u and 0 <= p <= u and 0 <= f <= u):
            return False
        if (s & p) or (s & f) or (p & f):
            return False
        if size(p) + size(f) != 1:
            return False
    # Every column vertex has pin-degree 1, so the pin-only bipartite graph is a star forest.
    return True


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


def from_assignment_exact(truth, choices):
    """Subdivide each clause or position event into two single-copy events."""
    old_edges, old_labels, old_rows = from_assignment(truth, choices)
    variables = 2 * len(truth)
    labels = [(0,) * (variables + 8 * len(choices))]
    edges = []
    endpoint = [0]
    for a, b in old_edges:
        j = next(i for i, x in enumerate(old_labels[b]) if x != old_labels[a][i])
        first = j if j < variables else 2 * j - variables
        parent = endpoint[a]
        for k in range(first, first + (1 if j < variables else 2)):
            state = list(labels[parent])
            state[k] += 1
            edges.append((parent, len(labels)))
            parent = len(labels)
            labels.append(tuple(state))
        endpoint.append(parent)
    return tuple(edges), tuple(labels), tuple(endpoint[x] for x in old_rows) + (0,)


def from_assignment_one_pin(truth, choices):
    """Replace each clause/position (gain, z, loss) block by the 6-edge one-pin block."""
    v = len(truth)
    c = len(choices)
    old_edges, old_labels, old_rows = from_assignment(truth, choices)
    variables = 2 * v
    m_new = variables + 12 * c
    labels = [(0,) * m_new]
    edges = []
    endpoint = [0] * len(old_labels)
    priv_rows = [-1] * (4 * c)

    def step(parent, col_idx):
        state = list(labels[parent])
        state[col_idx] += 1
        edges.append((parent, len(labels)))
        labels.append(tuple(state))
        return len(labels) - 1

    # Map each base clause/position gain edge (a -> b) to its immediate loss edge (b -> d).
    out_edges = {a: [] for a in range(len(old_labels))}
    for a, b in old_edges:
        out_edges[a].append(b)
    visited = set()
    for a, b in old_edges:
        if (a, b) in visited:
            continue
        j = next(i for i, x in enumerate(old_labels[b]) if x != old_labels[a][i])
        if j < variables:
            visited.add((a, b))
            endpoint[b] = step(endpoint[a], j)
        else:
            check(len(out_edges[b]) == 1, ("one-pin block shape", a, b, j))
            d = out_edges[b][0]
            check(old_labels[d][j] == 2, ("one-pin block loss", a, b, d, j))
            visited.add((a, b))
            visited.add((b, d))
            r = j - variables
            c1, c2, c3 = variables + 3 * r, variables + 3 * r + 1, variables + 3 * r + 2
            cur = step(endpoint[a], c3)
            cur = step(cur, c1)
            cur = step(cur, c2)
            endpoint[b] = cur
            cur = step(cur, c1)
            cur = step(cur, c2)
            priv_rows[r] = cur
            cur = step(cur, c3)
            endpoint[d] = cur
    check(all(x >= 0 for x in priv_rows), "all private rows placed")
    new_rows = tuple(endpoint[x] for x in old_rows) + tuple(priv_rows)
    return tuple(edges), tuple(labels), new_rows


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


def formula_test(v, formula, counts):
    n, cols = reduction(v, formula)
    c = len(formula)
    check(n == 1 + 2 * v + 8 * c and len(cols) == 2 * v + 4 * c
          and all(s and 1 <= size(p) <= 2 and size(f) <= 1 and not (s & p or s & f or p & f)
                  for s, p, f in cols), ("domains", formula))
    exact_n, exact = reduction_exact(v, formula)
    check(valid_exact(v, c, exact_n, exact), ("exact domains", formula))
    one_n, one_cols = reduction_one_pin(v, formula)
    check(valid_one_pin(v, c, one_n, one_cols), ("one-pin domains", formula))
    satisfying = {t for t in product((False, True), repeat=v)
                  if all(any(t[x - 1] if x > 0 else not t[-x - 1] for x in clause)
                         for clause in formula)}
    for name, rows, matrix_cols, construct in (
            ("base", n, cols, from_assignment),
            ("exact", exact_n, exact, from_assignment_exact),
            ("one_pin", one_n, one_cols, from_assignment_one_pin)):
        for t in sorted(satisfying):
            choices = choices_for(t, formula)
            check(all(choices), ("missing true position", formula, t))
            for picks in product(*choices):
                tree = construct(t, picks)
                check(len(tree[0]) == 2 * len(matrix_cols)
                      and (name != "exact" or tree[2][-1] == 0)
                      and valid_directed(rows, matrix_cols, *tree)
                      and decode_truth(v, tree) == t,
                      (name, "construction", formula, t, picks))
                counts[name]["constructed"] += 1
        ab = mixed_search(rows, matrix_cols)
        check((ab is not None) == bool(satisfying), (name, "decision", formula, ab))
        if ab is not None:
            check(valid_certificate(rows, matrix_cols, ab),
                  (name, "certificate", formula, ab))
            tree = make_directed(rows, ab)
            check(len(tree[0]) <= 2 * len(matrix_cols)
                  and valid_directed(rows, matrix_cols, *tree)
                  and decode_truth(v, tree) in satisfying,
                  (name, "decode", formula, ab))
            u_base = (1 << n) - 1
            if name == "exact":
                base = []
                start = 0
                for _, p, _ in cols:
                    block = ab[start:start + size(p)]
                    a, b = max(block, key=lambda pair: size(pair[0]))
                    check(all(x & ~a == 0 for x, _ in block), "largest split gain")
                    base.append((a & u_base, b & u_base))
                    start += len(block)
                check(start == len(ab)
                      and valid_certificate(n, cols, base)
                      and valid_directed(n, cols, *make_directed(n, base)),
                      ("rejoined exact witness", formula))
            elif name == "one_pin":
                base = [(a & u_base, b & u_base) for a, b in ab[:2 * v]]
                for r in range(4 * c):
                    (a1, b1), (a2, b2), (a3, _) = ab[2 * v + 3 * r:2 * v + 3 * r + 3]
                    check((a1 & ~a2 == 0) or (a2 & ~a1 == 0), "comparable singleton gains")
                    a_star, b_star = (a1, b1) if size(a1) >= size(a2) else (a2, b2)
                    check(a_star & ~a3 == 0, "support inclusion forces gain inclusion")
                    base.append((a_star & u_base, b_star & u_base))
                check(len(base) == len(cols)
                      and valid_certificate(n, cols, base)
                      and valid_directed(n, cols, *make_directed(n, base)),
                      ("rejoined one-pin witness", formula))
        counts[name]["searched"][int(bool(satisfying))] += 1


def reduction_cases():
    counts = {name: {"constructed": 0, "searched": [0, 0]}
              for name in ("base", "exact", "one_pin")}
    unary = tuple(product((1, -1), repeat=3))
    for length in (1, 2):
        for formula in product(unary, repeat=length):
            formula_test(1, formula, counts)
    for clause in product((1, -1, 2, -2), repeat=3):
        formula_test(2, (clause,), counts)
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
                check(valid_certificate(n, fixed, ab)
                      and valid_directed(n, fixed, *make_directed(n, ab)), "mask witness")
            by_mask[int(allowed)] += 1
    counts["position_masks"] = by_mask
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
        padded = tuple(cl + cl[:3 - v] for cl in unsat)
        formula_test(v, padded, counts)
        for i in range(len(padded)):
            formula_test(v, padded[:i] + padded[i + 1:], counts)
    for name in ("base", "exact", "one_pin"):
        check(counts[name] == {"constructed": 1216, "searched": [4, 178]},
              ("reduction coverage", name, counts))
    check(by_mask == [90, 38], "path coverage")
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
    check(totals == [204306, 131616], ("forcing coverage", totals))
    return {"tested": sum(totals), "four_crossings": totals[1]}


def unrooted_cases():
    rng = Random(1936012)
    stats = {}
    oracles = {}
    for n in range(1, 8):
        idx = raw_index(n)
        oracles[n] = idx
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
            for _ in range(15000):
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
            cnt = [0, 0]
            for w in range(4):
                for z in product(range(1 << n), repeat=w):
                    compare_unrooted(n, z, (), idx, cnt)
            stats["ordered_width_3_n" + str(n)] = cnt
    check(stats["reduced_with_splits_n5"] == [54308, 3036], "five-row coverage")
    check(stats["triple_topology_vs_matching_n5"] == [548, 476], "five-row triple coverage")
    check(stats["triple_topology_vs_matching_n6"] == [996300, 52276], "six-row triple coverage")
    total_no = sum(v[0] for k, v in stats.items() if not k.startswith("triple_"))
    total_yes = sum(v[1] for k, v in stats.items() if not k.startswith("triple_"))
    check([total_no, total_yes] == [77716, 27052], ("unrooted coverage", total_no, total_yes))
    return stats, oracles


def adversarial():
    cycle = (12, 10, 5, 3)  # zero masks for supports 12, 13, 24, 34
    data = matrix(4, cycle)
    star = (tuple((0, i) for i in range(1, 5)), ((1,) * 4,) + data, (1, 2, 3, 4))
    check(valid_raw(4, data, *star), "four-cycle star")
    check_directed_answer(4, tuple((15 ^ z, 0, 0) for z in cycle), (), False)
    check(resolve_compressed(5, tuple(z | 16 for z in cycle)) is None, "outgroup obstruction")
    check(resolve_compressed(5, (7, 11, 21, 25)) is None, "triple obstruction")
    check(valid_raw(1, matrix(6, (62,)), tuple((0, i) for i in range(1, 7)),
                    ((0,),) + matrix(6, (62,)), tuple(range(1, 7))), "co-singleton")
    cases = [(0, ()), (0, (0, 0)), (1, (0, 1, 0, 1)), (2, (0, 1, 2, 3)),
             (4, cycle), (4, ()), (6, (0, 63, 7, 7, 56, 56)), (6, (42, 22, 29)),
             (6, (58, 50, 30)), (8, (0, 255, 15, 15, 240, 3, 3, 192)),
             (12, tuple(4095 ^ (15 << i) for i in range(9)))]
    sliding = tuple(15 << i for i in range(9))
    check(resolve_compressed(12, sliding) is None
          and all(split_close(4095, sliding, (a | b,)) is None
                  for a, b in combinations(bits(4095), 2)), "all cherry trials fail")
    for n, z in cases:
        ans = resolve_unrooted(n, z)
        check(ans is not None, ("adversarial instance", n, z))
        tree = make_unrooted(n, z, ans[1])
        check(len(tree[0]) <= 2 * len(z) and valid_raw(len(z), matrix(n, z), *tree),
              ("adversarial tree", n, z))
        ctree = resolve_compressed(n, z)
        check(ctree is not None and len(ctree[0]) <= 2 * len(z)
              and valid_raw(len(z), matrix(n, z), *ctree),
              ("adversarial compressed tree", n, z))
    no = (42, 22, 29)
    yes = (58, 50, 30)
    check(split_close(63, no, (46,)) is None
          and split_close(63, (), (46, 6, 16)) is not None
          and [z for z in no if four(63, 46, z)] == [22], "second-round conflict")
    check(valid_splits(63, no, (), (42, 20, 2, 8), ((42, 0), (2, 20), (8, 21))),
          "displayed six-row witness")
    log = []
    h = split_close(63, yes, (48,), log)
    check(h is not None and set(h) == {48, 16, 14, 10, 2}
          and valid_log(63, yes, (48,), log), "second-round success")
    # Equality guard: D = T with P nonempty must keep column at J without rejection.
    ah_eq = ActiveHierarchy(4, ((3, 4, 0),), "p")
    check(ah_eq.add((3,)) and ah_eq.items[0][0] == 15, "equality guard keeps location")
    check(ah_eq.add((7,)) and ah_eq.items[0][0] == 7, "strict superset containing pin moves")
    for n, cols in [(0, ()), (0, ((0, 0, 0),)), (4, ()),
                    (1, ((0, 1, 0), (1, 0, 0), (0, 0, 0)) * 12),
                    (1, ((0, 0, 1), (1, 0, 0)) * 12),
                    (32, ((5, 8, 0),)), (32, ((5, 0, 8),)),
                    (4, ((0, 5, 0), (0, 0, 0), (7, 8, 0))),
                    (3, ((1, 0, 2), (1, 0, 4)))]:
        check_directed_answer(n, cols, (), True)
    for q in ((9, 11), (11, 9)):
        h_ref = []
        check(directed_close(((7, 8, 0),), q, h_ref) and set(h_ref) == {9, 11, 15, 8},
              "repeated directed crossing")
        check_directed_answer(4, ((7, 8, 0),), q, True)
    check_directed_answer(3, ((1, 6, 0),), (1, 6), True)
    check(len(cases) == 11, ("adversarial count", len(cases)))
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
    reject("equal supports with distinct pins", directed_close(((3, 0, 0), (3, 0, 4)), (6,)))
    reject("binary crossing prescriptions", one_sided_binary(3, (), (3, 5)) is not None)
    reject("binary mixed column", one_sided_binary(3, ((1, 2, 4),)) is not None)
    reject("binary mixed directions", one_sided_binary(3, ((1, 2, 0), (1, 0, 4))) is not None)
    oracle = directed_index(3)
    prescribed = oracle[1][5]
    check(prescribed & cell_index(3, oracle, (0, 1, 4)) & cell_index(3, oracle, (0, 2, 4)),
          "empty-support copies")
    reject("splitting without support", prescribed & cell_index(3, oracle, (0, 3, 4)))
    n, cols = reduction_exact(1, ((1, 1, 1), (-1, -1, -1)))
    check(valid_exact(1, 2, n, cols), "exact control dimensions")
    s, p, f = cols[0]
    reject("missing pre-gain pin", valid_exact(1, 2, n, ((s, p, 0),) + cols[1:]))
    reject("extra post-loss pin", valid_exact(1, 2, n, ((s, p | 4, f),) + cols[1:]))
    reject("contradictory exact reduction", mixed_search(n, cols) is not None)
    # Active closure, d > 2m+1, one-pin promise, and minimal cycle controls.
    reject("active unrooted crossing", ActiveHierarchy(5, (28,), "u").add((6, 12)))
    reject("active strict superset missing pin",
           ActiveHierarchy(4, ((3, 4, 0),), "p").add((3, 11)))
    reject("active forced forbidden loss",
           ActiveHierarchy(4, ((3, 0, 4),), "f").add((6,)))
    cube_z = tuple(sum(1 << r for r in range(8) if not ((r >> j) & 1)) for j in range(3))
    reject("unrooted d exceeds 2m+1", resolve_compressed(8, cube_z) is not None)
    reject("directed d exceeds 2m+1",
           one_sided_compressed(8, tuple((255 ^ z, 0, 0) for z in cube_z)) is not None)
    n1, cols1 = reduction_one_pin(1, ((1, 1, 1), (-1, -1, -1)))
    check(valid_one_pin(1, 2, n1, cols1), "one-pin control dimensions")
    s1, p1, f1 = cols1[0]
    reject("one-pin both types in column",
           valid_one_pin(1, 2, n1, ((s1, p1, 4),) + cols1[1:]))
    reject("one-pin zero pins in column",
           valid_one_pin(1, 2, n1, ((s1, 0, 0),) + cols1[1:]))
    reject("one-pin empty support",
           valid_one_pin(1, 2, n1, ((0, p1, f1),) + cols1[1:]))
    reject("contradictory one-pin reduction", mixed_search(n1, cols1) is not None)
    c4_sup = tuple((1 << i) | (1 << ((i + 1) % 4)) for i in range(4))
    reject("cycle C4 directed infeasible",
           one_sided_compressed(4, tuple((x, 0, 0) for x in c4_sup)) is not None)
    c5_sup = tuple((1 << i) | (1 << ((i + 1) % 5)) for i in range(5))
    reject("cycle C5 unrooted infeasible",
           resolve_compressed(5, tuple(31 ^ x for x in c5_sup)) is not None)
    reject("cycle C5 directed infeasible",
           one_sided_compressed(5, tuple((x, 0, 0) for x in c5_sup)) is not None)
    c6_sup = tuple((1 << i) | (1 << ((i + 1) % 6)) for i in range(6))
    reject("cycle C6 unrooted infeasible",
           resolve_compressed(6, tuple(63 ^ x for x in c6_sup)) is not None)
    # Direct certificate laminarity/pin and empty-matrix external-prescription controls.
    reject("nonlaminar certificate rejected",
           valid_certificate(3, ((0, 3, 0), (0, 5, 0)), ((3, 3), (5, 5))))
    reject("certificate pin violation rejected",
           valid_certificate(3, ((1, 2, 0),), ((1, 0),)))
    reject("empty-matrix crossing splits",
           resolve_unrooted(4, (), (3, 5)) is not None)
    check(len(set(failures)) == len(failures) == 57, ("control count", len(failures)))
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
    check(not any(isinstance(a, ast.Constant) and type(a.value) is float for a in nodes),
          "float literal")
    check(not any(isinstance(a, ast.Call) and
                  (getattr(a.func, "id", "") == "float" or getattr(a.func, "attr", "") == "float")
                  for a in nodes), "float call")
    check(not any(isinstance(a, ast.Div) for a in nodes), "true division")
    return counts


def main():
    unrooted_stats, unrooted_oracles = unrooted_cases()
    result = {"ast": ast_counts(),
              "adversarial_yes": adversarial(),
              "negative_controls": negative_controls(),
              "count_order": ["NO", "YES"],
              "forcing": forcing_cases(),
              "unrooted": unrooted_stats,
              "directed": directed_cases(unrooted_oracles),
              "active_and_compression": active_and_compression_cases(),
              "reduction": reduction_cases(),
              "status": "PASS"}
    print(json.dumps(result))


if __name__ == "__main__":
    main()
