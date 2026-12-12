"""Exact finite checks for mixed directed persistence. Python 3.9+.

The graph verifier, directed index, bound-propagation search, closure,
one-sided solver and AST audit adapt Peng and Wu's supplied companion.
"""
import ast
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path
from random import Random
import resource
import sys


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


def directed_close(cols, q, h=None):
    """Extend a disposable laminar list in place. Rescan it on every trial."""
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
    for d in h:  # Includes every clade appended by a first crossing.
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


def valid_matrix(n, cols):
    return n >= 0 and all(0 <= min(s, p, f) and (s | p | f) < 1 << n
                          and not (s & p or s & f or p & f) for s, p, f in cols)


def valid_pairs(n, cols, pairs):
    return (pairs is not None and len(cols) == len(pairs) and valid_matrix(n, cols)
            and all(a == s | b and 0 <= b < 1 << n and not (p & ~b or b & (s | f))
                    for (a, b), (s, p, f) in zip(pairs, cols))
            and not any(cross(x, y) for x, y in combinations(
                (x for pair in pairs for x in pair), 2)))


def replay(n, cols, pairs):
    check(valid_pairs(n, cols, pairs), ("sets", n, cols, pairs))
    tree = make_directed(n, pairs)
    check(len(tree[0]) <= 2 * len(cols) and valid_directed(n, cols, *tree),
          ("tree", n, cols, pairs))
    return tree


def split_ok(a, b, cols):
    w = a | b
    for s, p, f in cols:
        t = s | p
        if not t & ~w and t & a and t & b:
            if f & w or (s and a & ~s and b & ~s):
                return False
        if cross(w, s) and a & ~s and b & ~s:
            return False
    return True


def row_dp(n, cols):
    """Rooted binary splits. The canonical gain is the LCA of S union P."""
    u = (1 << n) - 1
    table = {0: 0}
    for w in range(1, u + 1):
        z = w & -w
        if z == w:
            table[w] = 0
        else:
            for b in submasks(w ^ z):
                a = w ^ b
                if b and b in table and a in table and split_ok(a, b, cols):
                    table[w] = b
                    break
    if u not in table:
        return None
    ans = []
    for s, p, _ in cols:
        t = s | p
        d = u if t else 0
        while table[d]:
            b = table[d]
            if t & b and t & ~b:
                break
            d = b if t & b else d ^ b
        ans.append((d, d ^ s))
    return tuple(ans)


def groups(mask, edges):
    while mask:
        w = mask & -mask
        old = 0
        while w != old:
            old = w
            for e in edges:
                if e & w:
                    w |= e
        yield w
        mask ^= w


def project(col, kids):
    s, p, f = col
    vals = tuple(sum(1 << i for i, d in enumerate(kids) if x & d)
                 for x in (s, p, f))
    if any(cross(s, d) or (s & d and d & ~s) for d in kids):
        return None
    return vals if valid_matrix(len(kids), (vals,)) else None


def maximal_supports(cols):
    fam = sorted(set(s for s, _, _ in cols if s))
    return [s for s in fam if all(s == z or s & ~z for z in fam)]


def trial(w, data, chosen, cutoff, stream=None):
    """Commit one spanning gain. Only test factors outside the terminal clade."""
    s0 = data[chosen][0]
    d = w ^ s0
    h = [w, *bits(w)]
    if not directed_close(tuple(data.values()), (d,), h):
        return None
    if one_sided(w.bit_length(), tuple((s, 0, 0) for s, _, _ in data.values()), h) is None:
        return None
    # Last crossing-free remainder outside this support component.
    comp = s0
    prev = 0
    while prev != comp:
        prev = comp
        for s, _, _ in data.values():
            if s & comp:
                comp |= s
    tail = w ^ comp
    check(not tail or tail in h, ("missing tail", h, data, tail))
    par = {x: min((z for z in h if z != x and not x & ~z), key=size)
           for x in h if x != w}
    kids = {z: [] for z in h}
    for x, y in par.items():
        kids[y].append(x)
    out = {chosen: (w, d)}
    sub = {}
    pending = []
    for i, (s, p, f) in data.items():
        if i == chosen:
            continue
        q = next((x for x in h if cross(x, s)), 0)
        if q:
            out[i] = (q | s, q & ~s)
            continue
        t = s | p
        a = min((x for x in h if not t & ~x), key=size)
        if not a & ~tail:
            pending.append(i)
        elif a == s:
            out[i] = (a, 0)
        elif not s and not f & a and stream is None:
            out[i] = (a, a)
        elif not s and a == p:
            out[i] = (a, a)
        else:
            col = project((s, p, f), kids[a])
            if col is None:
                return None
            sub.setdefault(a, []).append((i, col))
    for a, entries in sub.items():
        seq = kids[a]
        matrix = tuple(c for _, c in entries)
        if stream is None:
            ans = structured(len(seq), matrix, cutoff)
        else:
            cache, depth = stream
            if a not in cache:
                cache[a] = Incremental(len(seq), depth)
            ans = cache[a].ask(matrix)
        if ans is None:
            return None
        for (i, _), ab in zip(entries, ans):
            out[i] = tuple(sum(x for j, x in enumerate(seq) if z >> j & 1)
                           for z in ab)
    return out, tail, pending


def structured(n, cols, cutoff=1):
    """Common polynomial-slice recursion. Set cutoff=1 to exercise all levels."""
    if n <= cutoff:
        return row_dp(n, cols)
    result = [None] * len(cols)
    stack = [((1 << n) - 1, list(range(len(cols))))]
    while stack:
        w, pending = stack.pop()
        data = {}
        for i in pending:
            s, p, f = cols[i]
            if not p and (s == w or size(s) <= 1):
                result[i] = (s, 0)
            elif not s and (size(p) <= 1 or not w & f):
                result[i] = (p, p) if size(p) <= 1 else (w, w)
            else:
                data[i] = (s, p, f & w)
        if not data:
            continue
        pieces = list(groups(w, tuple(s | p for s, p, _ in data.values())))
        if len(pieces) > 1:
            for a in pieces:
                ids = [i for i, (s, p, _) in data.items() if a & (s | p)]
                if ids:
                    stack.append((a, ids))
            continue
        mx = maximal_supports(data.values())
        cover = next(((x, y) for x, y in combinations(mx, 2)
                      if x & y and x | y == w), None)
        for s in (cover or mx):
            if all(f for z, _, f in data.values() if z == s):
                continue
            i = next(i for i, (z, _, f) in data.items() if z == s and not f)
            take = trial(w, data, i, cutoff)
            if take is not None:
                pairs, tail, remain = take
                for j, ab in pairs.items():
                    result[j] = ab
                if remain:
                    stack.append((tail, remain))
                break
        else:
            return None
    return tuple(result)


def restrict_key(cols, keys, w):
    return {i: (cols[i][0], cols[i][1], cols[i][2] & w) for i in keys}


class Incremental:
    """Resumable support-component schedule for the excluded-biclique proof."""

    def __init__(self, n, depth=0):
        self.n = n
        self.depth = depth
        self.prev = None
        self.terminal = 0
        self.ans = []
        self.stack = []
        self.records = {}
        self.nested = {}
        self.done = False

    def ask(self, cols):
        prior = self.prev
        if prior is not None:
            check(len(prior) == len(cols), "stream width")
            for (s, p, f), (a, b, g) in zip(prior, cols):
                check(s == a and p == b and not g & ~f, "nonmonotone stream")
                self.terminal |= f ^ g
            check(size(self.terminal) <= 1 and
                  not any(s & self.terminal for s, _, _ in cols), "stream terminal")
            if self.done or prior == cols:
                return tuple(self.ans) if self.done else None
        else:
            self.ans = [None] * len(cols)
            self.stack = [((1 << self.n) - 1, tuple(range(len(cols))))]
        self.prev = cols
        if self.n <= max(1, 2 * self.depth):
            a = row_dp(self.n, cols)
            if a is not None:
                self.done = True
                self.ans = a
            return a
        while self.stack:
            w, ids = self.stack.pop()
            rest = []
            restart = False
            if w in self.nested:
                if not self.restart(w, self.nested[w][0], cols):
                    self.stack.append((w, ids))
                    return None
                continue
            for i in ids:
                s, p, f = cols[i]
                if not p and (s == w or size(s) <= 1):
                    self.ans[i] = (s, 0)
                    restart |= s == w and size(s) > 1
                elif not s and (size(p) <= 1 or not f & w):
                    self.ans[i] = (p, p) if size(p) <= 1 else (w, w)
                else:
                    rest.append(i)
            if not rest:
                continue
            if restart:
                # Preserve the restart frame itself if it blocks.
                if not self.restart(w, rest, cols):
                    self.stack.append((w, ids))
                    return None
                continue
            data = restrict_key(cols, rest, w)
            pieces = list(groups(w, tuple(s | p for s, p, _ in data.values())))
            if len(pieces) > 1:
                for a in pieces:
                    self.stack.append((a, tuple(i for i in rest if a & (cols[i][0] | cols[i][1]))))
                continue
            mx = maximal_supports(data.values())
            cover = next(((s, u) for s, u in combinations(mx, 2) if s & u and s | u == w), None)
            for s in cover or mx:
                if not any(a == s and not f for a, _, f in data.values()):
                    continue
                c = next(g for g in groups(w, mx) if g & s)
                outside = w ^ c
                extra = tuple(i for i, (a, p, _) in data.items() if a & outside and p & c)
                if any(data[i][0] != outside for i in extra):
                    continue
                key = c, s, extra
                if key not in self.records:
                    chosen = next(i for i, (a, _, f) in data.items() if a == s and not f)
                    order = tuple(i for i in rest if (cols[i][0] | cols[i][1]) & c)
                    self.records[key] = chosen, order, {}, {}
                chosen, order, cache, old = self.records[key]
                singleton = 1 << self.n
                local = {}
                for i in order:
                    if i not in data:
                        check(not old[i][0], "disappearing nonempty support")
                        local[i] = (0, old[i][1], 0)
                    else:
                        a, b, f = data[i]
                        local[i] = tuple((x & c) | (singleton if x & outside else 0)
                                         for x in (a, b, f))
                old.update(local)
                if not all(valid_matrix(self.n + 1, (col,)) for col in local.values()):
                    continue
                test = trial(c | (singleton if outside else 0), local, chosen, 1,
                             (cache, self.depth + 1))
                if test is None:
                    continue
                pairs, _, pending = test
                check(not pending, "outside projection pending")
                for i, ab in pairs.items():
                    if i in data:
                        self.ans[i] = tuple((x & c) | (outside if x & singleton else 0)
                                            for x in ab)
                left = tuple(i for i in rest if i not in pairs)
                if left:
                    if extra:
                        if not self.restart(outside, left, cols):
                            self.stack.append((w, ids))
                            return None
                    else:
                        self.stack.append((outside, left))
                break
            else:
                self.stack.append((w, tuple(rest)))
                return None
        self.done = True
        return tuple(self.ans)

    def restart(self, w, keys, cols):
        atoms = list(bits(w))
        c = tuple(project(cols[i], atoms) for i in keys)
        # Use the same keys on a retry, retaining vacuous empty columns.
        if w not in self.nested:
            self.nested[w] = (tuple(keys), Incremental(len(atoms), self.depth + 1))
        ans = self.nested[w][1].ask(c)
        if ans is None:
            return False
        for i, ab in zip(keys, ans):
            self.ans[i] = tuple(sum(x for j, x in enumerate(atoms) if z >> j & 1)
                                for z in ab)
        return True


def sparse(n, cols):
    return Incremental(n).ask(tuple(cols))


def signature(n, cols):
    if not valid_matrix(n, cols):
        return None
    deg = tuple(tuple(sum(bool(x & row) for x in col)
                      for col in zip(*cols)) for row in bits((1 << n) - 1))
    degrees = tuple((i, j, k, j + k, i + j + k) for i, j, k in deg) if cols else ()
    stats = tuple((size(s), size(p), size(f)) for s, p, f in cols)
    return (n, len(cols), sum(bool(p and f) for _, p, f in cols),
            tuple(sum(bool(x) for x in group) for group in zip(*stats)),
            tuple(sum(group) for group in zip(*stats)),
            tuple(sum(bool(x) for x in group) for group in zip(*degrees)),
            tuple(max(group) for group in zip(*degrees)), stats, degrees)


def signbit(lit):
    return 1 << (2 * abs(lit) - int(lit > 0))


def encode(v, formula):
    n = 1 + 2 * v + 12 * len(formula)
    cols = []
    for j in range(1, v + 1):
        k = (1 << n) - (1 << (2 * j + 1))
        for a in (j, -j):
            cols.append((k | signbit(a), 1, 0))
    for g, clause in enumerate(formula):
        x = 1 << (1 + 2 * v + 12 * g)
        for j in range(4):
            s, z = x << (4 + 2 * j), x << (5 + 2 * j)
            left = (x if j else 1) << (j - 1 if j else 0)
            right = x << (j if j else 3)
            f = signbit(clause[j - 1]) if j else x
            cols.extend(((s | z, 0, f), (z, left, 0), (z, right, 0)))
    return n, tuple(cols)


def bounded(n, cols):
    """Every old row gets a private core, pin copies and three guard leaves."""
    m = len(cols)
    cores = [1 << i for i in range(n)]
    for j, (_, p, f) in enumerate(cols):
        cores[(p | f).bit_length() - 1] |= 1 << (n + j)
    leaves = [7 << (n + m + 3 * i) for i in range(n)]
    blocks = [x | y for x, y in zip(cores, leaves)]
    out = []
    for j, (s, p, _) in enumerate(cols):
        a = sum(blocks[x.bit_length() - 1] for x in bits(s))
        d = 1 << (n + j)
        out.append((a, d if p else 0, 0 if p else d))
    for i, (x, y) in enumerate(zip(cores, leaves)):
        for k, leaf in enumerate(bits(y)):
            out.append((x | leaf, 0, 1 << (4 * n + m + 3 * i + k)))
    return 7 * n + m, tuple(out), blocks, cores, leaves


def bounded_pairs(base, masks):
    blocks, cores, leaves = masks
    def lift(a):
        return sum(blocks[x.bit_length() - 1] for x in bits(a))
    ans = [(lift(a), lift(b)) for a, b in base]
    for x, y in zip(cores, leaves):
        a, b, c = bits(y)
        ans.extend(((x | y, b | c), (x | b | c, c), (x | b | c, b)))
    return tuple(ans)


def dimensions(v, formula, n, cols, lifted):
    c = len(formula)
    m = 2 * v + 12 * c
    t = m + 1
    # Independent incidence lists by row type.
    col_rows = [[] for _ in range(m)]
    pin = [-1] * m
    post = [True] * m
    for j in range(2 * v):
        pin[j] = 0
        col_rows[j] = [j + 1] + list(range(3 + 2 * (j // 2), t))
    for g, clause in enumerate(formula):
        x = 1 + 2 * v + 12 * g
        for j in range(4):
            i = x - 1 + 3 * j
            a = x + 4 + 2 * j
            col_rows[i:i + 3] = [[a, a + 1], [a + 1], [a + 1]]
            post[i] = False
            if j == 0:
                pin[i:i + 3] = [x, 0, x + 3]
            else:
                lit = clause[j - 1]
                pin[i:i + 3] = [2 * abs(lit) - int(lit > 0), x + j - 1, x + j]
    N = 7 * t + m if lifted else t
    M = m + 3 * t if lifted else m
    if n != N or len(cols) != M or not valid_matrix(n, cols):
        return False
    expected = [[0, 0, 0] for _ in range(N)]
    profile = []
    for j, rows in enumerate(col_rows):
        if lifted:
            rows = (rows + [t + h for h in range(m) if pin[h] in rows]
                    + [t + m + 3 * a + d for a in rows for d in range(3)])
        for i in rows:
            expected[i][0] += 1
        expected[t + j if lifted else pin[j]][1 if post[j] else 2] += 1
        profile.append((len(rows), int(post[j]), int(not post[j])))
    if lifted:
        for i in range(t):
            copies = [i] + [t + h for h in range(m) if pin[h] == i]
            for a in copies:
                expected[a][0] += 3
            for k in range(3):
                expected[t + m + 3 * i + k][0] += 1
                expected[4 * t + m + 3 * i + k][2] += 1
                profile.append((len(copies) + 1, 0, 1))
    degrees = tuple((s, p, f, p + f, s + p + f) for s, p, f in expected)
    return signature(n, cols) == (
        N, M, 0, (M, 2 * v + 8 * c, M - 2 * v - 8 * c),
        tuple(sum(g) for g in zip(*expected)),
        tuple(sum(bool(x) for x in g) for g in zip(*degrees)),
        tuple(max(g) for g in zip(*degrees)), tuple(profile), degrees)


def assignment_pairs(truth, picks):
    """Direct path construction. Collect descendant rows for the event sets."""
    v = len(truth)
    m = 2 * v + 12 * len(picks)
    parent = [-1]
    events = [[] for _ in range(m)]
    where = [-1] * (m + 1)

    def step(a, i):
        b = len(parent)
        parent.append(a)
        events[i].append(b)
        return b

    def gadget(a, x, j):
        i = x - 1 + 3 * j
        a = step(a, i)
        where[x + 4 + 2 * j] = a
        a = step(step(a, i + 1), i + 2)
        where[x + 5 + 2 * j] = a
        return step(step(step(a, i), i + 1), i + 2)

    def branch(a, x, lo, hi):
        for j in range(lo + 1, hi + 1):
            a = gadget(a, x, j)
        for j in range(lo, hi + 1):
            where[x + j] = a

    a = 0
    order = [(2 * i + int(not val), 2 * i + int(val)) for i, val in enumerate(truth)]
    for e, l in order:
        a = step(a, e)
        where[1 + e] = a
        a = step(a, l)
    for g, k in enumerate(picks):
        x = 1 + 2 * v + 12 * g
        a = gadget(a, x, k + 1)
        branch(a, x, 0, k)
        a = gadget(a, x, 0)
        branch(a, x, k + 1, 3)
    for e, l in reversed(order):
        a = step(a, e)
        where[1 + l] = a
        a = step(a, l)
    where[0] = a
    desc = [0] * len(parent)
    for i, x in enumerate(where):
        check(x >= 0, "missing placement")
        desc[x] |= 1 << i
    for x in range(len(parent) - 1, 0, -1):
        desc[parent[x]] |= desc[x]
    return tuple((desc[g], desc[l]) for g, l in events)


def decode(v, tree):
    edges, _, rows = tree
    parent = {b: a for a, b in edges}

    def ancestors(x):
        path = {x}
        while x:
            x = parent[x]
            path.add(x)
        return path

    spine = ancestors(rows[0])
    proj = [len(ancestors(x) & spine) for x in rows[1:1 + 2 * v]]
    check(all(a != b for a, b in zip(proj[::2], proj[1::2])), "tied signs")
    return tuple(a < b for a, b in zip(proj[::2], proj[1::2]))

def order_branches(cols, mode):
    """Relations are strict syntactic directions for weak set inclusion.
    kP uses the losses, kF the gains. D means disjoint."""
    if mode.startswith("r"):
        yield tuple(cols), (), ()
        return
    loss = mode == "kP"
    specials = [i for i, c in enumerate(cols) if c[1 if loss else 2]]
    pairs = tuple(combinations(specials, 2))
    def choices(i, j):
        vals = [('D', i, j)]
        for a, b in ((i, j), (j, i)):
            if loss and cols[a][0] and not cols[b][0]:
                vals.extend([('S', a, b), ('N', a, b)])
            else:
                vals.append(('I', a, b))
        return vals
    for relations in product(*(choices(*ij) for ij in pairs)):
        if not loss and any(form == 'D' and cols[i][0] & cols[j][0]
                            for form, i, j in relations):
            continue
        cs = [list(c) for c in cols]
        while True:
            prev = tuple(map(tuple, cs))
            for form, i, j in relations:
                si, pi, fi = cs[i]
                sj, pj, fj = cs[j]
                if form == 'D':
                    cs[i][2] |= (pj if loss else sj | pj) & ~si
                    cs[j][2] |= (pi if loss else si | pi) & ~sj
                elif loss:
                    cs[j][1] |= pi
                    cs[i][2] |= (sj | fj) & ~si
                    if form == 'S':
                        cs[j][1] |= si
                    elif form == 'N':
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
                    if form == 'D':
                        sep.append((i, j))
                    elif form == 'N' and not cs[j][1] & cs[i][0]:
                        up.append((j, i))
                    else:
                        up.append((i, j))
                yield prev, tuple(up), tuple(sep)
                break


def marks_ok(cols, mode, up, sep):
    """Local tests after contracting children. Input uses original IDs."""
    loss = mode.endswith("P")
    pins = 0
    for _, p, _ in cols.values():
        pins |= p
    for t in bits(pins):
        marked = {i for i, (_, p, _) in cols.items() if p & t}
        active = {i: p for i, (s, p, _) in cols.items() if not s}
        while True:
            old = len(marked), sum(size(x) for x in active.values())
            for a, b in up:
                if a in marked and b in cols and (loss or not t & cols[b][0]):
                    marked.add(b)
            for i in tuple(marked):
                s, _, f = cols[i]
                if f & t or (loss and s & t):
                    return False
                for j, (z, p, _) in cols.items():
                    if z & t:
                        continue
                    r = z | p
                    if s:
                        if r & s and r & ~s:
                            marked.add(j)
                    elif loss:
                        if r & active[i] and r & f:
                            marked.add(j)
                    elif z & active[i]:
                        if z & f:
                            marked.add(j)
                        else:
                            active[i] |= z
            if old == (len(marked), sum(size(x) for x in active.values())):
                break
        if any(i in marked and j in marked for i, j in sep):
            return False
    return True


def factors(cols, h, mode, up, sep, final=False):
    """One projected matrix per hierarchy node, or a binary certificate."""
    kids = {a: [] for a in h}
    for d in h:
        par = min((z for z in h if z != d and not d & ~z), key=size, default=0)
        if par:
            kids[par].append(d)
    projections = {}
    result = []
    for i, (s, p, f) in enumerate(cols):
        t = s | p
        if not t:
            result.append((0, 0))
            continue
        d = next((a for a in h if cross(s, a)), 0)
        if d:
            result.append((d | s, d & ~s))
            continue
        a = min((z for z in h if not t & ~z), key=size)
        if a != s and (s or a & f):
            if not kids[a]:
                return None
            col = project((s, p, f), kids[a])
            if col is None:
                return None
            projections.setdefault(a, {})[i] = col
        result.append((a, a ^ s))
    if any(not marks_ok(c, mode, up, sep) for c in projections.values()):
        return None
    if final and any(f & a for (s, p, f), (a, b) in zip(cols, result)):
        return None
    return kids, tuple(result)


def refine(n, cols, mode, up, sep):
    u = (1 << n) - 1
    h = list(dict.fromkeys([u, *bits(u)])) if n else []
    if not directed_close(cols, (), h):
        return None
    while True:
        state = factors(cols, h, mode, up, sep)
        if state is None:
            return None
        many = next((a for a in state[0].values() if len(a) > 2), None)
        if many is None:
            return state[1] if valid_pairs(n, cols, state[1]) else None
        for a, b in combinations(many, 2):
            trial_h = h[:]
            if (directed_close(cols, (a | b,), trial_h)
                    and factors(cols, trial_h, mode, up, sep) is not None):
                h = trial_h
                break
        else:
            return None


def asym(n, cols, mode):
    for data, up, sep in order_branches(cols, mode):
        ab = refine(n, data, mode, up, sep)
        if ab is not None:
            return ab
    return None

def peak_kib():
    value = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    rss = (value + 1023) // 1024 if sys.platform == "darwin" else value
    check(rss < 150 * 1024, ("RSS", rss))
    return rss


def all_columns(n):
    u = (1 << n) - 1
    return tuple((s, p, f) for s in range(u + 1) for p in submasks(u ^ s)
                 for f in submasks(u ^ s ^ p))


def compare(n, cs, expected, counts):
    pre = post = kf = kp = 0
    for _, p, f in cs:
        pre |= f
        post |= p
        kf += int(bool(f))
        kp += int(bool(p))
    solvers = [("rows", row_dp), ("hierarchy", structured), ("bounds", mixed_search), ("incidence", sparse)]
    if not pre or not post:
        solvers.append(("uniform", one_sided))
    if not any(s for s, _, _ in cs):
        solvers.append(("empty", structured))
    if max((size(s) for s, _, _ in cs), default=0) <= 3:
        solvers.append(("small_support", lambda n, c: structured(n, c, 4)))
    for mode, param, bound in (("kF", kf, 3), ("kP", kp, 3),
                               ("rF", size(pre), 1), ("rP", size(post), 1)):
        if param <= bound:
            solvers.append((mode, lambda n, c, mode=mode: asym(n, c, mode)))
    for name, solve in solvers:
        ans = solve(n, cs)
        check((ans is not None) == expected, (name, n, cs, expected, ans))
        counts.setdefault(name, [0, 0])[int(expected)] += 1
        if ans is not None:
            replay(n, cs, ans)


def oracle_suite():
    counts = {}
    states = []
    pairs = []
    rng = Random(814233)
    compare(0, (), True, counts)
    compare(0, ((0, 0, 0),), True, counts)
    samples = [0, 0]
    streams = [0, 0]
    extra_rng = Random(369902)
    for n in range(1, 8):
        idx = directed_index(n)
        full = idx[1][0]
        check(size(full) == (0, 1, 1, 3, 15, 105, 945, 10395)[n], "topology count")
        cs = all_columns(n)
        masks = {c: cell_index(n, idx, c) for c in cs}
        if n <= 5:
            for c in cs:
                compare(n, (c,), bool(masks[c]), counts)
            tot = 0
            for code in combinations_with_replacement(range(16), n):
                ab = tuple(tuple(sum(1 << i for i, x in enumerate(code)
                                     if x >> shift & 3 == sym) for sym in (1, 2, 3))
                           for shift in (0, 2))
                compare(n, ab, bool(masks[ab[0]] & masks[ab[1]]), counts)
                tot += 1
            pairs.append(tot)
            # Close under every generator. One shortest word per reachable
            # topology set. Keep only integer parents and references to columns.
            rep = {}
            for c in sorted(cs, key=lambda x: (size(x[1] | x[2]), x)):
                rep.setdefault(masks[c], c)
            gen = tuple(rep)
            queue = [full]
            pred = [-1]
            letter = [None]
            seen = {full}
            maxdepth = 0
            for h, q in enumerate(queue):
                word = []
                z = h
                while z:
                    word.append(letter[z])
                    z = pred[z]
                maxdepth = max(maxdepth, len(word))
                compare(n, tuple(reversed(word)), bool(q), counts)
                for b in gen:
                    y = q & b
                    if y not in seen:
                        seen.add(y)
                        queue.append(y)
                        pred.append(h)
                        letter.append(rep[b])
                if h % 2048 == 0:
                    peak_kib()
            states.append((len(gen), len(seen), maxdepth))
            del rep, gen, queue, pred, letter, seen
        for _ in range(1500 if n == 6 else 100):
            family = tuple(rng.choices(cs, k=rng.randrange(1, 8)))
            q = full
            for c in family:
                q &= masks[c]
            compare(n, family, bool(q), counts)
            samples[int(bool(q))] += 1
        if n >= 6:
            for _ in range(250 if n == 6 else 32):
                bit = 1 << rng.randrange(size(full))
                family = tuple(rng.choices([c for c in cs if masks[c] & bit], k=8))
                compare(n, family, True, counts)
                samples[1] += 1
            for family in (((1, 8, 0), (3, 0, 4), (12, 0, 51)),
                           ((3, 0, 0), (5, 0, 0), (10, 0, 0), (12, 0, 0)),
                           ((0, 3, 4), (0, 5, 2)), ((3, 8, 4), (5, 8, 2)),
                           ((8, 0, 51), (8, 0, 37), (32, 1, 16), (16, 2, 32), (4, 1, 32)),
                           ((0, 54, 0), (0, 32, 0), (0, 60, 1), (1, 36, 2))):
                q = full
                for c in family:
                    q &= masks[c]
                compare(n, family, bool(q), counts)
                samples[int(bool(q))] += 1
        marker = 1 << (n - 1)
        possible = [c for c in cs if not c[0] & marker]
        for run in range(240):
            data = extra_rng.choices(possible, k=extra_rng.randrange(1, 8))
            stream = Incremental(n)
            for j in [-1] + [i for i, c in enumerate(data) if c[2] & marker]:
                if j >= 0:
                    a, b, f = data[j]
                    data[j] = (a, b, f ^ marker)
                q = full
                for c in data:
                    q &= masks[c]
                solution = stream.ask(tuple(data))
                check((solution is not None) == bool(q), ("stream", n, data))
                streams[int(bool(q))] += 1
                if solution is not None:
                    replay(n, data, solution)
        peak_kib()
    check([x[1] for x in states] == [1, 1, 8, 470, 83072], "state count")
    return dict(algorithms=counts, classes=states, pair_orbits=pairs, samples=samples, stream_queries=streams)


def reduction_suite():
    tally = [0, 0]
    made = 0
    clauses = tuple(product((1, -1), repeat=3))
    tests = [(1, f) for k in (1, 2) for f in product(clauses, repeat=k)]
    tests.extend((2, (c,)) for c in product((1, -1, 2, -2), repeat=3))
    tests.extend(((2, ((1, 2, -1), (-1, 2, -2))),
                  (2, ((1, 1, 1), (-1, -1, -1))),
                  (3, ((1, -2, 3), (-1, -2, -3)))))
    for v, formula in tests:
        n, cs = encode(v, formula)
        N, big, *masks = bounded(n, cs)
        sat = [b for b in product((False, True), repeat=v) if all(
            any(b[abs(lit) - 1] == (lit > 0) for lit in clause) for clause in formula)]
        tally[int(bool(sat))] += 1
        for rows, data, flag in ((n, cs, False), (N, big, True)):
            check(dimensions(v, formula, rows, data, flag), ("size", v, formula, flag))
            ans = structured(rows, data)
            check((ans is not None) == bool(sat), ("search", v, formula, flag))
            if ans is not None:
                check(decode(v, replay(rows, data, ans)) in sat, ("decode", formula, flag))
                if flag:
                    projected = tuple((a & ((1 << n) - 1), b & ((1 << n) - 1))
                                      for a, b in ans[:len(cs)])
                    check(decode(v, replay(n, cs, projected)) in sat, "restricted decoder")
        for truth in sat:
            good = [[j for j, x in enumerate(clause) if
                     (truth[x - 1] if x > 0 else not truth[-x - 1])] for clause in formula]
            for choices in product(*good):
                ab = assignment_pairs(truth, choices)
                check(decode(v, replay(n, cs, ab)) == truth, "path replay")
                lifted = bounded_pairs(ab, masks)
                check(decode(v, replay(N, big, lifted)) == truth, "lifted replay")
                made += 1
        peak_kib()
    return dict(each_decision=tally, each_construction=made)

def controls():
    log = []

    def reject(name, ok):
        check(not ok, ("negative accepted", name))
        log.append(name)

    reject("overlap support post", valid_matrix(3, ((1, 1, 0),)))
    reject("overlap support pre", valid_matrix(3, ((1, 0, 1),)))
    reject("two pins same cell", valid_matrix(3, ((0, 1, 1),)))
    reject("row out of range", valid_matrix(3, ((1, 8, 0),)))
    reject("negative row mask", valid_matrix(3, ((-1, 0, 0),)))
    reject("missing pair", valid_pairs(2, ((1, 0, 0),), ()))
    reject("wrong difference", valid_pairs(3, ((1, 0, 0),), ((7, 2),)))
    reject("post absent", valid_pairs(3, ((1, 2, 0),), ((1, 0),)))
    reject("pre below gain", valid_pairs(3, ((1, 0, 2),), ((3, 2),)))
    reject("crossing event sets", valid_pairs(3, ((3, 0, 0), (5, 0, 0)),
                                               ((3, 0), (5, 0))))
    reject("no root", valid_directed(0, (), (), (), ()))
    reject("bad root", valid_directed(1, ((1, 0, 0),), (), ((1,),), (0,)))
    reject("bad placement", valid_directed(1, (), (), ((),), (1,)))
    reject("bad parent", valid_directed(1, (), ((0, 2),), ((), ()), (1,)))
    reject("self loop", valid_directed(1, (), ((0, 0),), ((), ()), (1,)))
    reject("post jump", valid_directed(1, ((0, 1, 0),), ((0, 1),),
                                      ((0,), (2,)), (1,)))
    reject("repeated gain", valid_directed(2, ((3, 0, 0),), ((0, 1), (0, 2)),
                                          ((0,), (1,), (1,)), (1, 2)))
    reject("two changes", valid_directed(1, ((1, 0, 0),) * 2, ((0, 1),),
                                        ((0, 0), (1, 1)), (1,)))
    reject("free one", valid_directed(1, ((0, 0, 0),), ((0, 1),), ((0,), (1,)), (1,)))
    reject("raw post", valid_directed(1, ((0, 1, 0),), (), ((0,),), (0,)))
    reject("raw pre", valid_directed(1, ((0, 0, 1),), ((0, 1), (1, 2)),
                                    ((0,), (1,), (2,)), (2,)))
    reject("crossing seeds", directed_close((), (3, 5)))
    reject("strict inclusion", directed_close(((1, 4, 0),), (3,)))
    reject("cross implies pre", directed_close(((3, 0, 4),), (5,)))
    reject("forced loss misses pin", directed_close(((3, 8, 0),), (5,)))
    reject("mixed child", project((1, 0, 0), (3, 4)) is not None)
    reject("collapsed collision", project((1, 2, 4), (1, 6)) is not None)
    reject("bad span with F", split_ok(3, 4, ((1, 4, 2),)))
    reject("two zero pieces", split_ok(3, 12, ((5, 0, 0),)))
    reject("nonlocal two zero pieces", split_ok(3, 4, ((9, 0, 0),)))
    reject("incompatible empty triples", structured(3, ((0, 3, 4), (0, 5, 2))) is not None)
    reject("pre precedence loop", structured(3, ((1, 2, 4), (2, 4, 1))) is not None)
    for mode in ("kF", "kP", "rF", "rP"):
        reject(mode + " mark reaches F", marks_ok({0: (1, 4, 0), 1: (2, 1, 4)},
                                                mode, (), ()))
    reject("post order", marks_ok({0: (1, 4, 0), 1: (2, 0, 4)}, "kP", ((0, 1),), ()))
    reject("disjoint marked gains", marks_ok({0: (1, 4, 0), 1: (2, 4, 0)},
                                             "kF", (), ((0, 1),)))
    reject("empty mark saturation", marks_ok({0: (0, 5, 2), 1: (3, 0, 4)},
                                            "kF", (), ()))
    cycle = ((3, 0, 0), (5, 0, 0), (10, 0, 0), (12, 0, 0))
    for alg in (row_dp, mixed_search, one_sided, structured, sparse):
        reject(alg.__name__ + " square", alg(4, cycle) is not None)
    oracle = directed_index(4)
    a, b = (1, 8, 0), (3, 0, 4)
    base = cell_index(4, oracle, a) & cell_index(4, oracle, b)
    check(base and directed_close((a, b), (12,)), "obstruction premise")
    reject("one pin extension", base & oracle[1][12])
    trio = directed_index(3)
    copies = cell_index(3, trio, (1, 2, 0)) & cell_index(3, trio, (1, 0, 4))
    reject("naive copy equivalence", copies == cell_index(3, trio, (1, 2, 4)))
    guards = ((7, 0, 0), (11, 0, 0), (19, 0, 0))
    reject("guard violation", one_sided(6, guards, (33,)) is not None)
    bad = ((1, 1, 1), (-1, -1, -1))
    n, cs = encode(1, bad)
    N, big, *masks = bounded(n, cs)
    reject("inconsistent formula", structured(n, cs) is not None)
    reject("false selected literal", valid_pairs(n, cs, assignment_pairs((True,), (0, 0))))
    for label, rows, data, lifted in (("simple", n, cs, False), ("guards", N, big, True)):
        reject(label + " missing row", dimensions(1, bad, rows - 1, data, lifted))
        reject(label + " missing column", dimensions(1, bad, rows, data[:-1], lifted))
        s, p, f = data[0]
        for desc, col in (("missing post", (s, 0, f)), ("empty support", (0, p, f)),
                          ("wrong state", (s, f, p))):
            reject(label + " " + desc, dimensions(1, bad, rows, (col,) + data[1:], lifted))
    s, _, f = big[1]
    reject("pin reused", dimensions(1, bad, N, (big[0], (s, big[0][1], f)) + big[2:], True))
    reject("both P anchors cannot be treated as one",
           asym(5, ((8, 2, 4), (20, 1, 8), (0, 2, 24)), "rP") is not None)
    reject("both F anchors cannot be treated as one",
           asym(5, ((1, 12, 2), (0, 20, 1), (0, 12, 0)), "rF") is not None)
    for data in (((8, 2, 4), (20, 1, 8), (0, 2, 24)),
                 ((1, 12, 2), (0, 20, 1), (0, 12, 0))):
        replay(5, data, sparse(5, data))
    check(len(log) == len(set(log)) and len(log) >= 25, "unique controls")
    return log


def main():
    counts = ast_counts()
    negative = controls()
    reduced = reduction_suite()
    oracle = oracle_suite()
    peak_kib()
    print(json.dumps(dict(ast=counts, controls=negative, count_order=["NO", "YES"],
                          oracle=oracle, reductions=reduced, rss_under_150_MiB=True,
                          status="PASS"), sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
