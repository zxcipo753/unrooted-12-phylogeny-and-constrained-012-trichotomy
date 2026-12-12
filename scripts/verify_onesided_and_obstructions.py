"""One-sided closure, comparison solvers and tests of minimal obstructions.
The solver uses word arrays. Wide masks occur only after the oracle boundary.
Columns use FREE, ONE, PRE, POST in that order. Python 3.9+ standard library.
"""
import ast
import json
from itertools import combinations, product
from pathlib import Path
from random import Random


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


FREE, ONE, PRE, POST = range(4)
INIT, LAYOUT, CHOOSE, TREE, LANES, FORCE, WRITE = range(7)


class Meter:
    """One tick per bounded straight-line block. Charge complete scans up front."""
    def __init__(self):
        self.part = INIT
        self.ops = [0] * 7
        self.attempts = self.commits = self.inserts = self.fails = 0
        self.steps = self.batched = self.child_visits = self.forces = 0
        self.branches = [0] * 9

    def tick(self, k=1):
        self.ops[self.part] += k

    def span(self, n):
        self.tick(n + 1)
        return range(n)

    def walk(self, xs):
        self.tick(len(xs) + 1)
        return xs

    def zeros(self, n, value=0):
        self.tick(n + 1)
        return [value] * n

    def copy(self, xs):
        self.tick(len(xs) + 1)
        return xs[:]

    def lists(self, n):
        return [[] for _ in self.span(n)]


def dimensions(n, cols, side, z):
    if n < 0 or side not in (PRE, POST):
        return False
    for col in z.walk(cols):
        if len(col) != n:
            return False
        for x in z.walk(col):
            if type(x) is not int or x not in (FREE, ONE, side):
                return False
    return True


class Board:
    """Immutable input, totals, and two bit planes per row per group of columns."""
    def __init__(self, n, cols, side, z):
        self.n, self.m, self.side, self.cols, self.z = n, len(cols), side, cols, z
        w = n.bit_length()
        self.w = w
        self.g = (self.m + w - 1) // w
        self.mask = (1 << w) - 1
        self.total = z.zeros(self.m)
        self.pins = z.zeros(self.m)
        self.raw = [z.zeros(2 * self.g) for _ in z.span(n)]
        for j in z.span(self.m):
            b, t = 2 * (j // w), 1 << (j % w)
            for i in z.span(n):
                x = cols[j][i]
                if x == ONE:
                    self.total[j] += 1
                    self.raw[i][b] |= t
                if x == side:
                    self.pins[j] += 1
                    self.raw[i][b + 1] |= t


def count_words(a, data, rows, b):
    """Lane-wise popcounts, low plane first. Three words become one plus a carry."""
    z = a.z
    z.tick()
    cur = [data[i][b] for i in z.walk(rows)]
    out = z.zeros(a.w)
    carry = 0
    for r in z.span(a.w):
        top = []
        while len(cur) >= 3:
            z.tick()
            x, y, t = cur.pop(), cur.pop(), cur.pop()
            cur.append(x ^ y ^ t)
            top.append((x & y) | ((x ^ y) & t))
        x = cur.pop() if cur else 0
        y = cur.pop() if cur else 0
        out[r] = x ^ y ^ carry
        carry = (x & y) | ((x ^ y) & carry)
        cur = top
    check(not cur and carry == 0, 'overflow in lane count')
    return out


def subtract_words(a, whole, part):
    z = a.z
    diff = z.zeros(a.w)
    borrow = 0
    for r in z.span(a.w):
        x, y = whole[r], part[r]
        diff[r] = x ^ y ^ borrow
        borrow = ((a.mask ^ x) & (y | borrow)) | (y & borrow)
    check(borrow == 0, 'lane subtraction')
    return diff


def increment_words(a, data, bits):
    out = a.z.zeros(a.w)
    for r in a.z.span(a.w):
        out[r] = data[r] ^ bits
        bits &= data[r]
    check(bits == 0, 'lane increment')
    return out


class State:
    """Indices 0..n-1 are leaves. Index n is the top when n>=2."""
    def __init__(self, a):
        n, z = a.n, a.z
        self.a = a
        self.cap = None
        self.dry = False
        self.par = z.zeros(n, n) + [-1]
        z.tick(n + 1)
        self.count = z.zeros(n + 1, None)
        self.summary = z.copy(a.raw)
        self.summary.append(None)
        self.owner = z.zeros(a.m, n)
        if a.m >= a.w:
            self.count[n] = [count_words(a, self.summary, range(n), b)
                             for b in z.span(2 * a.g)]
        self.answer = z.zeros(a.m, None)
        for j in z.span(a.m):
            if not a.total[j]:
                self.answer[j] = (n, n) if a.side == POST and a.pins[j] else (-1, -1)

    def fork(self):
        z = self.a.z
        z.part = TREE
        z.tick()
        other = object.__new__(State)
        other.a = self.a
        other.cap = None
        other.dry = False
        other.par = z.copy(self.par)
        other.answer = z.copy(self.answer)
        other.owner = z.copy(self.owner)
        other.summary = z.copy(self.summary)
        other.count = z.copy(self.count)  # immutable plane arrays
        return other

    def shape(self):
        z = self.a.z
        z.tick()
        kids = z.lists(len(self.par))
        for i in z.span(len(self.par)):
            if self.par[i] >= 0:
                kids[self.par[i]].append(i)
        order = [self.a.n]
        pos = 0
        while pos < len(order):
            z.tick()
            v = order[pos]
            pos += 1
            for c in z.walk(kids[v]):
                order.append(c)
        z.tick(len(order))
        order.reverse()
        return kids, order

    def spend(self, cost):
        if self.cap is None:
            return True
        if self.cap < cost:
            self.dry = True
            return False
        self.cap -= cost
        self.a.z.credit += cost
        return True

    def insert(self, d, queue):
        """On a new node, immediately dispatch its parent's live columns."""
        a = self.a
        z, n = a.z, a.n
        z.part = TREE
        z.tick()
        if not self.spend(n):
            return -2
        z.inserts += 1
        size = 0
        for bit in z.walk(d):
            size += bit
        if not size:
            return -1
        kids, order = self.shape()
        hit = z.zeros(len(order))
        mass = z.zeros(len(order))
        h = -1
        for v in z.walk(order):
            if v < n:
                hit[v], mass[v] = d[v], 1
            if hit[v] == size and h < 0:
                h = v
            p = self.par[v]
            if p >= 0:
                mass[p] += mass[v]
                hit[p] += hit[v]
        if mass[h] == size:
            return h
        t = len(order)
        for v in z.walk(kids[h]):
            if hit[v] and hit[v] != mass[v]:
                return -2
        for v in z.walk(kids[h]):
            if hit[v]:
                self.par[v] = t
        self.par.append(h)
        z.part = LANES
        chosen = [v for v in z.walk(kids[h]) if hit[v]]
        left = [v for v in z.walk(kids[h]) if not hit[v]]
        stored = a.m >= a.w
        short = stored and len(chosen) > len(left)
        side = left if short else chosen
        z.child_visits += len(side) if stored else len(kids[h])
        if not self.spend(a.m + (a.g * len(side) if stored else 0)):
            return -2
        z.batched += 1
        child, parent, summary, flags = [], [], [], []
        for b in z.span(2 * a.g):
            x = count_words(a, self.summary, side, b)
            if stored:
                y = subtract_words(a, self.count[h][b], x)
                if short:
                    x, y = y, x
            else:
                y = count_words(a, self.summary, left, b)
            inside = outside = missing = 0
            for r in z.span(a.w):
                inside |= x[r]
                outside |= y[r]
                missing |= x[r] ^ (a.mask if (len(chosen) >> r) & 1 else 0)
            flags.append((inside, outside, missing))
            summary.append(inside)
            if stored:
                child.append(x)
                parent.append(increment_words(a, y, inside))
        self.summary.append(summary)
        self.count.append(child if stored else None)
        if stored:
            self.count[h] = parent
        z.part = FORCE
        for j in z.span(a.m):
            if self.answer[j] is not None or self.owner[j] != h:
                continue
            b = 2 * (j // a.w)
            live, out, miss = flags[b]
            pin, away, _ = flags[b + 1]
            bit = 1 << (j % a.w)
            if not live & bit:
                continue
            if not out & bit:
                if a.side == POST and away & bit:
                    if miss & bit:
                        return -2
                else:
                    self.owner[j] = t
                continue
            if not miss & bit:
                continue
            if (pin if a.side == PRE else away) & bit:
                return -2
            z.forces += 1
            self.owner[j] = -1
            queue.append((j, d))
        return t

    def close(self, seed):
        a = self.a
        z = a.z
        queue = []
        if self.insert(seed, queue) == -2:
            return False
        pos = 0
        while pos < len(queue):
            z.part = FORCE
            z.tick()
            j, d = queue[pos]
            pos += 1
            col = a.cols[j]
            gain = [int(d[i] or col[i] == ONE) for i in z.span(a.n)]
            loss = [int(d[i] and col[i] != ONE) for i in z.span(a.n)]
            g = self.insert(gain, queue)
            if g == -2:
                return False
            l = self.insert(loss, queue)
            if l == -2:
                return False
            self.answer[j] = (g, l)
        return True


def layout(st, column_ids=None):
    """Project unresolved columns. Each entry is (number of positive blocks, cells)."""
    a = st.a
    n, z = a.n, a.z
    z.part = LAYOUT
    kids, order = st.shape()
    at = z.lists(len(order))
    for j in z.span(a.m):
        if st.answer[j] is not None:
            continue
        s = z.zeros(len(order))
        p = z.zeros(len(order))
        need = a.total[j] + (a.pins[j] if a.side == POST else 0)
        h = -1
        for v in z.walk(order):
            if v < n:
                s[v] = int(a.cols[j][v] == ONE)
                p[v] = int(a.cols[j][v] == a.side)
            if h < 0 and s[v] + (p[v] if a.side == POST else 0) == need:
                h = v
            u = st.par[v]
            if u >= 0:
                s[u] += s[v]
                p[u] += p[v]
        if h < n:
            st.answer[j] = (h, -1)
            continue
        row = []
        ones = 0
        miss = first = -1
        for c in z.walk(kids[h]):
            if s[c]:
                first = c
                row.append(ONE)
                ones += 1
            else:
                miss = c
                row.append(a.side if p[c] else FREE)
        d = len(row)
        if ones == d:
            st.answer[j] = (h, -1)
        elif ones == 1 and (a.side == PRE or not a.pins[j]):
            st.answer[j] = (first, -1)
        elif ones == d - 1 and (a.side == POST or not p[miss]):
            st.answer[j] = (h, miss)
        else:
            at[h].append((ones, row))
            if column_ids is not None:
                column_ids[h].append(j)
    return kids, order, at


def expand(st, children, mask, order):
    z, n = st.a.z, st.a.n
    z.tick()
    mark = z.zeros(len(order))
    for i in z.span(len(mask)):
        mark[children[i]] = mask[i]
    for v in reversed(z.walk(order)):
        if st.par[v] >= 0 and mark[st.par[v]]:
            mark[v] = 1
    z.tick(n)
    return mark[:n]


def classes(z, d, cols):
    rank = z.zeros(d)
    count = 1
    for _, row in z.walk(cols):
        link = z.zeros(2 * count, -1)
        count = 0
        for i in z.span(d):
            x = 2 * rank[i] + int(row[i] == ONE)
            if link[x] == -1:
                link[x] = count
                count += 1
            rank[i] = link[x]
    groups = z.lists(count)
    for i in z.span(d):
        groups[rank[i]].append(i)
    return groups


def compress(st):
    """One pass before branching. All seeds refer to the original hierarchy."""
    kids, order, at = layout(st)
    z = st.a.z
    seeds = []
    for h in z.walk(order):
        if not at[h]:
            continue
        d = len(kids[h])
        groups = classes(z, d, at[h])
        if len(groups) > 2 * len(at[h]) + 1:
            return False
        for g in z.walk(groups):
            if 1 < len(g) < d:
                mask = z.zeros(d)
                for i in z.walk(g):
                    mask[i] = 1
                seeds.append(expand(st, kids[h], mask, order))
    for seed in z.walk(seeds):
        if not st.close(seed):
            return False
    return True


def cuts(d, cols, z):
    """Up to three seeds in the current quotient. A yielded seed is (reason, vector)."""
    z.part = CHOOSE
    seed = 0
    for j in z.span(len(cols)):
        size, row = cols[j]
        if size == d - 1:  # the only unresolved case has a local pre-gain pin
            yield 0, [int(x == ONE) for x in z.walk(row)]
            return
        if size > cols[seed][0]:
            seed = j
    if cols[seed][0] == 1:
        target = z.zeros(d, -1)
        for _, row in z.walk(cols):
            v = -1
            for i in z.span(d):
                if row[i] == ONE:
                    v = i
            for i in z.span(d):
                if row[i] == POST:
                    if target[v] == -1:
                        target[v] = i
                    elif target[v] != i:
                        target[v] = -2
        free = -1
        for i in z.span(d):
            b = target[i]
            if b == -1:
                b, free = free, i
            if b >= 0 and target[b] in (-1, i):
                pair = z.zeros(d)
                pair[i] = pair[b] = 1
                yield 1, pair
                return
        return
    # Grow the connected proper set, recording its last two overlapping pieces.
    q = len(cols)
    todo = []
    left = [s for s, _ in z.walk(cols)]
    c = z.zeros(d)
    mixed = -1

    def add(i):
        z.tick()
        c[i] = 1
        for j in z.span(q):
            if cols[j][1][i] == ONE:
                if left[j] == cols[j][0]:
                    todo.append(j)
                left[j] -= 1

    for i in z.span(d):
        if cols[seed][1][i] == ONE:
            add(i)
    size = cols[seed][0]
    last = before = None
    while todo:
        z.tick()
        j = todo.pop()
        if not left[j]:
            continue
        if size + left[j] == d:
            mixed = j
            continue
        before = z.copy(c)
        last = cols[j][1]
        size += left[j]
        for i in z.span(d):
            if not c[i] and last[i] == ONE:
                add(i)
    outside = [1 - x for x in z.walk(c)]
    if d - size == 1:
        yield 2, c
    elif mixed >= 0:
        yield 3, outside
        yield 4, [int(x != ONE) for x in z.walk(cols[mixed][1])]
        return
    else:
        # Grow a lower bound on the least clade enclosing the whole component.
        extra = -1
        for s, row in z.walk(cols):
            if s >= size:
                continue
            inside = False
            outpin = -1
            for i in z.span(d):
                if c[i] and row[i] == ONE:
                    inside = True
                if not c[i] and row[i] == POST:
                    outpin = i
            if inside and outpin != -1:
                extra = outpin
                break
        if extra == -1:
            yield 5, c
            return
        used = z.zeros(q)
        bound = z.copy(c)
        bound[extra] = 1
        stack = [i for i in z.span(d) if bound[i]]
        count = len(stack)
        while stack:
            z.tick()
            i = stack.pop()
            for j in z.span(q):
                row = cols[j][1]
                if not used[j] and row[i] == ONE:
                    used[j] = 1
                    for k in z.span(d):
                        if not bound[k] and row[k] in (ONE, POST):
                            bound[k] = 1
                            count += 1
                            stack.append(k)
        if count < d:
            yield 6, bound
            return
        if size == cols[seed][0]:
            yield 7, outside
            return
    check(before is not None and last is not None, 'missing last interval')
    yield 8, [int(not before[i] or last[i] == ONE) for i in z.span(d)]
    yield 8, [int(before[i] or last[i] != ONE) for i in z.span(d)]


def serialize(st):
    a, z = st.a, st.a.z
    z.part = WRITE
    kids, order = st.shape()
    bags = z.lists(len(order))
    for kind in (0, 1):
        for j in z.span(a.m):
            h = st.answer[j][kind]
            if h >= 0:
                bags[h].append((j, kind + 1))
    end = z.zeros(len(order))
    edges = []
    for v in reversed(z.walk(order)):
        p = st.par[v]
        root = 0 if p < 0 else end[p]
        for j, kind in z.walk(bags[v]):
            edges.append((root, j, kind))
            root = len(edges)
        end[v] = root
    z.tick(a.n)
    return edges, end[:a.n]


def solve(n, cols, side, req=(), meter=None):
    """Return None or (events in parent-before-child order, placements)."""
    z = Meter() if meter is None else meter
    check(dimensions(n, cols, side, z), 'bad columns')
    if n < 2:
        for d in req:
            z.tick()
            check(len(d) == n, 'prescription length')
        edges = []
        if n:
            for j in z.span(len(cols)):
                if cols[j][0] in (ONE, POST):
                    edges.append((len(edges), j, 1))
                if cols[j][0] == POST:
                    edges.append((len(edges), j, 2))
        return edges, z.zeros(n, len(edges))
    a = Board(n, cols, side, z)
    st = State(a)
    for d in req:
        z.tick()
        check(len(d) == n and all(b in (0, 1) for b in z.walk(d)), 'bad clade')
        if not st.close(d):
            return None
    if not compress(st):
        return None
    while True:
        z.steps += 1
        kids, order, at = layout(st)
        h = -1
        for v in z.walk(order):
            if at[v]:
                h = v
                break
        if h < 0:
            return serialize(st)
        choice = None
        for reason, mask in cuts(len(kids[h]), at[h], z):
            z.attempts += 1
            z.branches[reason] += 1
            z.part = CHOOSE
            z.tick()
            seed = expand(st, kids[h], mask, order)
            trial = st.fork()
            if trial.close(seed):
                check(len(trial.par) > len(st.par), 'stationary trial')
                choice = trial
                z.commits += 1
                break
            z.fails += 1
            z.part = CHOOSE
        if choice is None:
            return None
        st = choice


def limits(n, m, q):
    return 8192 * (n + 1) * ((m + 1) * (min(n, m) + 1) + q)


def within(z, n, m, q):
    h = min(n, m)
    if len(z.ops) != 7 or any(type(t) is not int or t < 0 for t in z.ops):
        return False
    if min(z.steps, z.inserts, z.attempts, z.commits, z.fails, z.batched,
           z.forces, z.child_visits, *z.branches) < 0:
        return False
    waves = z.attempts + 1
    sides = n * (2 * n.bit_length() if m >= n.bit_length() else 2 * m + 1)
    return (z.attempts == sum(z.branches) == z.commits + z.fails
            and z.commits <= min(n, 3 * h) and z.steps <= z.commits + 1
            and z.attempts <= 3 * z.steps
            and z.forces <= m * waves
            and z.inserts <= q + 3 * h + z.attempts + 2 * z.forces
            and z.batched <= min(z.inserts, n * waves)
            and z.child_visits <= sides * waves + n * (q + 3 * h)
            and 0 < sum(z.ops) < limits(n, m, q))


# Near-linear variant. All data below are still word arrays.
class FastMeter(Meter):
    def __init__(self):
        super().__init__()
        self.frames = self.rounds = self.timeouts = self.relabels = 0
        self.credit = self.layers = self.wins = 0
        self.kcase = [0] * 6


def sorted_children(st, order, ranking):
    n, z = st.a.n, st.a.z
    low = z.zeros(len(order), n)
    bucket = z.lists(n)
    for u in z.walk(order):
        if u < n:
            low[u] = ranking[u]
        p = st.par[u]
        if p >= 0:
            low[p] = min(low[p], low[u])
            bucket[low[u]].append(u)
    kids = z.lists(len(order))
    for tier in z.walk(bucket):
        for u in z.walk(tier):
            kids[st.par[u]].append(u)
    return kids, low


def intervals(a, row_order):
    z = a.z
    runs = z.lists(a.m)
    for j in z.span(a.m):
        start = -1
        for i in z.span(a.n):
            if a.cols[j][row_order[i]] == ONE:
                if start < 0:
                    start = i
            elif start >= 0:
                runs[j].append((start, i))
                start = -1
        if start >= 0:
            runs[j].append((start, a.n))
        check(len(runs[j]) <= 4, 'half-order guarantee')
    return runs


def lower(z, kids, rank, k):
    z.tick()
    l, r = 0, len(kids)
    while l < r:
        z.tick()
        v = (l + r) // 2
        if rank[kids[v]] < k:
            l = v + 1
        else:
            r = v
    return l


def pinbit(st, v, j):
    w = st.a.w
    return st.summary[v][2 * (j // w) + 1] >> (j % w) & 1


def sparse_layout(st, runs, rank):
    z, n = st.a.z, st.a.n
    z.part = LAYOUT
    _, order = st.shape()
    kids, low = sorted_children(st, order, rank)
    live = z.lists(len(order))
    for j in z.span(st.a.m):
        if st.answer[j] is not None:
            continue
        h = st.owner[j]
        row = kids[h]
        d = len(row)
        parts = []
        size = end = 0
        absent = -1
        for x, y in z.walk(runs[j]):
            l = lower(z, row, low, x)
            r = lower(z, row, low, y)
            if l < r:
                if end < l:
                    absent = end
                end = r
                size += r - l
                parts.append((l, r))
        if end < d:
            absent = end
        check(0 < size <= d, 'projected size')
        if size == d:
            st.answer[j] = (h, -1)
        elif size == 1 and (st.a.side == PRE or not st.a.pins[j]):
            st.answer[j] = (row[parts[0][0]], -1)
        elif size == d - 1 and (st.a.side == POST or not pinbit(st, row[absent], j)):
            st.answer[j] = (h, row[absent])
        else:
            live[h].append((j, size, parts))
    return order, kids, live


def components(z, kids, live):
    """Partition all nonroot indices by common parent and support connectivity."""
    n = len(kids)
    adj = z.lists(n)
    block = z.zeros(n, -1)
    groups = []
    local = z.lists(n)
    for h in z.span(n):
        row = kids[h]
        if not row:
            continue
        ends = z.zeros(len(row))
        for _, _, runs in z.walk(live[h]):
            v = row[runs[0][0]]
            for l, r in z.walk(runs):
                ends[l] = max(ends[l], r)
                if v != row[l]:
                    adj[v].append(row[l])
                    adj[row[l]].append(v)
        reach = 0
        for i in z.span(len(row)):
            reach = max(reach, ends[i])
            if i + 1 < reach:
                u, v = row[i], row[i + 1]
                adj[u].append(v)
                adj[v].append(u)
        for v in z.walk(row):
            if block[v] >= 0:
                continue
            g = len(groups)
            local[h].append(g)
            groups.append([])
            block[v] = g
            todo = [v]
            while todo:
                z.tick()
                u = todo.pop()
                groups[g].append(u)
                for w in z.walk(adj[u]):
                    if block[w] < 0:
                        block[w] = g
                        todo.append(w)
    return block, groups, local


def inheritors(z, old, new, size):
    """A new group receives at most one old color. Largest old fragment inherits."""
    source = z.zeros(size, -1)
    dest = z.zeros(len(old) + 1, -1)
    mass = z.zeros(size)
    for v in z.span(len(old)):
        a = old[v]
        if a < 0:
            continue
        b = new[v]
        check(b >= 0 and source[b] in (-1, a), 'merged old colors')
        source[b] = a
        mass[b] += 1
        if dest[a] < 0 or mass[b] > mass[dest[a]]:
            dest[a] = b
    return source, dest


class PinIndex:
    """Count marks and sums of component identifiers, including inactive parents."""
    def __init__(self):
        self.parents = []
        self.labels = []
        self.counts = []
        self.sums = []
        self.totals = []

    def update(self, st, block, groups):
        z, m = st.a.z, st.a.m
        par = st.par
        prev = len(self.parents)
        source, nextpar = inheritors(z, self.parents, par, len(par))
        oldlabel, keeper = inheritors(z, self.labels, block, len(groups))
        lab = z.zeros(len(groups), -1)
        inverse = z.zeros(len(par), -1)
        for g in z.span(len(groups)):
            c = oldlabel[g]
            if c < 0 or keeper[c] != g:
                c = len(self.counts)
                self.counts.append(z.zeros(m))
            lab[g] = c
            inverse[c] = g
        sums = z.zeros(len(par), None)
        totals = z.zeros(len(par), None)
        for h in z.span(len(par)):
            if h < st.a.n:
                continue
            p = source[h]
            if p >= 0 and nextpar[p] == h:
                sums[h], totals[h] = self.sums[p], self.totals[p]
            else:
                sums[h], totals[h] = z.zeros(m), z.zeros(m)
        ids = z.zeros(len(par), -1)
        for v in z.span(len(par)):
            h = par[v]
            if h < 0:
                continue
            new = lab[block[v]]
            ids[v] = new
            old = self.labels[v] if v < prev else -1
            donor = nextpar[self.parents[v]] if v < prev else -1
            if new == old and h == donor:
                continue
            z.relabels += 1
            for j in z.span(m):
                if pinbit(st, v, j):
                    if old >= 0:
                        self.counts[old][j] -= 1
                        sums[donor][j] -= old
                        totals[donor][j] -= 1
                    self.counts[new][j] += 1
                    sums[h][j] += new
                    totals[h][j] += 1
        self.parents, self.labels = z.copy(par), ids
        self.sums, self.totals = sums, totals
        self.inverse, self.lab = inverse, lab

    def external(self, g, h, j, groups):
        c = self.lab[g]
        own = self.counts[c][j]
        k = self.totals[h][j] - own
        if not k:
            return -1
        t = (self.sums[h][j] - c * own) // k
        d = self.inverse[t]
        if (d != g and self.parents[groups[d][0]] == h and
                self.counts[t][j] == k):
            return d
        return -2


class Growth:
    """Segment tree on the local row order. Each column has at most four intervals."""
    def __init__(self, d, live, z):
        self.z, self.live = z, live
        self.d = d
        self.base = 1 << (d - 1).bit_length()
        self.free = z.zeros(2 * self.base)
        self.bags = z.lists(2 * self.base)
        self.stamp = z.zeros(d, -1)
        self.pending = []
        self.used = z.zeros(len(live))
        for i in z.span(d):
            self.free[self.base + i] = 1
        for v in reversed(z.span(self.base)):
            if v:
                self.free[v] = self.free[2 * v] + self.free[2 * v + 1]
        self.cover = z.lists(len(live))
        for j in z.span(len(live)):
            for l, r in z.walk(live[j][2]):
                l += self.base
                r += self.base
                while l < r:
                    z.tick()
                    if l & 1:
                        self.cover[j].append(l)
                        l += 1
                    if r & 1:
                        r -= 1
                        self.cover[j].append(r)
                    l //= 2
                    r //= 2
            for v in z.walk(self.cover[j]):
                self.bags[v].append(j)

    def enter(self, j):
        z = self.z
        for w in z.walk(self.cover[j]):
            while self.free[w]:
                z.tick()
                v = w
                while v < self.base:
                    z.tick()
                    v = 2 * v + int(self.free[2 * v] == 0)
                self.stamp[v - self.base] = j
                while v:
                    z.tick()
                    self.free[v] -= 1
                    for k in z.walk(self.bags[v]):
                        if not self.used[k]:
                            self.used[k] = 1
                            self.pending.append(k)
                    self.bags[v] = []
                    v //= 2

    def grow(self):
        z = self.z
        start = 0
        for j in z.span(len(self.live)):
            if self.live[j][1] > self.live[start][1]:
                start = j
        self.enter(start)
        mixed = last = -1
        while self.pending:
            z.tick()
            j = self.pending.pop()
            delta = 0
            for v in z.walk(self.cover[j]):
                delta += self.free[v]
            if delta == self.free[1]:
                mixed = j
            elif delta:
                self.enter(j)
                last = j
        return mixed, last


def indicator(z, size, runs):
    bits = z.zeros(size)
    for a, b in z.walk(runs):
        for i in z.span(b - a):
            bits[a + i] = 1
    return bits


def fast_candidates(st, h, row, live, block, groups, ids, pins):
    z, d = st.a.z, len(row)
    z.part = CHOOSE
    for j, s, runs in z.walk(live):
        if s == d - 1:
            z.kcase[0] += 1
            return [indicator(z, d, runs)]
    if len(ids) >= 3:
        z.kcase[1] += 1
        targets = z.zeros(len(groups), -1)
        if st.a.side == POST:
            for j, s, runs in z.walk(live):
                g = block[row[runs[0][0]]]
                other = pins.external(g, h, j, groups)
                if other != -1:
                    targets[g] = other if targets[g] in (-1, other) else -2
        sink = -1
        for g in z.walk(ids):
            t = targets[g]
            if t == -1:
                t, sink = sink, g
            if t >= 0 and targets[t] in (-1, g):
                return [[int(block[x] in (g, t)) for x in z.walk(row)]]
        return []
    if len(ids) == 2 and min(len(groups[ids[0]]), len(groups[ids[1]])) >= 2:
        z.kcase[2] += 1
        return [[int(block[x] == g) for x in z.walk(row)] for g in ids]
    search = Growth(d, live, z)
    mixed, last = search.grow()
    c = [int(t >= 0) for t in z.walk(search.stamp)]
    if search.free[1] == 1:
        check(last >= 0, 'sparse last pieces')
        z.kcase[3 if len(ids) == 1 else 4] += 1
        k = indicator(z, d, live[last][2])
        return [c, [int(not c[i] or k[i]) for i in z.span(d)],
                [int(t != last) for t in z.walk(search.stamp)]]
    check(mixed >= 0 and len(ids) == 1, 'proper mixed growth')
    z.kcase[5] += 1
    a = indicator(z, d, live[mixed][2])
    return [[1 - t for t in z.walk(c)], [1 - t for t in z.walk(a)]]


def leaf_order(st):
    z = st.a.z
    z.part = WRITE
    kids, _ = st.shape()
    todo = [st.a.n]
    rows = []
    while todo:
        z.tick()
        u = todo.pop()
        if u < st.a.n:
            rows.append(u)
        for v in z.walk(kids[u]):
            todo.append(v)
    return rows


def schedule(st, seeds):
    """Geometric budgets. Exhaustion is distinct from a proved conflict."""
    a, z = st.a, st.a.z
    n = a.n
    cap = n + a.m
    while seeds:
        z.layers += 1
        z.tick()
        pending = []
        for d in z.walk(seeds):
            trial = st.fork()
            z.attempts += 1
            trial.cap = cap
            if trial.close(d):
                z.wins += 1
                z.commits += 1
                check(len(trial.par) > len(st.par), 'no refinement')
                trial.cap = None
                return trial
            if trial.dry:
                pending.append(d)
                z.timeouts += 1
            else:
                z.fails += 1
        seeds = pending
        cap *= 2
    return None


def fast_rec(n, cols, side, req, z):
    z.part = INIT
    z.frames += 1
    z.tick()
    if n <= 4:
        order = [i for i in z.span(n)]
    else:
        mid = n // 2
        order = []
        for start, end in ((0, mid), (mid, n)):
            z.part = INIT
            z.tick((end - start) * len(cols))
            sub = [c[start:end] for c in z.walk(cols)]
            subtree = fast_rec(end - start, sub, side, (), z)
            if subtree is None:
                return None
            for x in z.walk(leaf_order(subtree)):
                order.append(x + start)
            del subtree, sub
    z.part = INIT
    rank = z.zeros(n)
    for i in z.span(n):
        rank[order[i]] = i
    a = Board(n, cols, side, z)
    runs = intervals(a, order)
    st = State(a)
    for d in req:
        z.tick()
        check(len(d) == n and all(b in (0, 1) for b in z.walk(d)), 'bad requirement')
        if not st.close(d):
            return None
    if not compress(st):
        return None
    pins = PinIndex()
    while True:
        z.rounds += 1
        tree_order, kids, live = sparse_layout(st, runs, rank)
        h = -1
        for u in z.walk(tree_order):
            if live[u]:
                h = u
                break
        if h < 0:
            return st
        block, groups, local = components(z, kids, live)
        if side == POST:
            pins.update(st, block, groups)
        masks = fast_candidates(st, h, kids[h], live[h], block, groups, local[h], pins)
        seeds = [expand(st, kids[h], g, tree_order) for g in z.walk(masks)]
        st = schedule(st, seeds)
        if st is None:
            return None


def near(n, cols, side, req=(), meter=None):
    """Comparison solver with recursive row orders and a segment tree."""
    z = FastMeter() if meter is None else meter
    if n < 2 or not cols:
        return solve(n, cols, side, req, z)
    check(dimensions(n, cols, side, z), 'input')
    st = fast_rec(n, cols, side, req, z)
    return serialize(st) if st is not None else None


def fast_limit(n, m, q):
    return 65536 * (n + 1) * ((m + 1) * (1 + n.bit_length()) ** 2 + q)


def fast_within(z, n, m, q):
    b = n.bit_length() + 1
    return (all(type(x) is int and x >= 0 for x in z.ops)
            and 0 < sum(z.ops) < fast_limit(n, m, q)
            and z.frames <= 2 * n + 1
            and z.rounds <= z.frames + z.wins
            and z.wins <= n * b
            and z.relabels <= 12 * n * b * b
            and z.attempts == z.wins + z.fails + z.timeouts
            and z.attempts <= 3 * z.layers
            and z.credit <= 2048 * (n + 1) * (m + 1) * b)


def merged_supports(n, cols, side, z):
    """Stable refinement by raw support bits. Each group takes the union of pins."""
    rank = z.zeros(len(cols))
    count = 1
    for i in z.span(n):
        link = z.zeros(2 * count, -1)
        count = 0
        for j in z.span(len(cols)):
            code = 2 * rank[j] + int(cols[j][i] == ONE)
            if link[code] < 0:
                link[code] = count
                count += 1
            rank[j] = link[code]
    if count > 4 * n * n:
        return None
    packed = [z.zeros(n) for _ in z.span(count)]
    for j in z.span(len(cols)):
        c = packed[rank[j]]
        for i in z.span(n):
            if cols[j][i] != FREE:
                c[i] = cols[j][i]
    return packed, rank


def compact(n, cols, side, req=(), meter=None):
    """Comparison solver using column compression and local quotients."""
    z = FastMeter() if meter is None else meter
    if n < 2 or not cols:
        return solve(n, cols, side, req, z)
    check(dimensions(n, cols, side, z), 'input')
    data = merged_supports(n, cols, side, z)
    if data is None:
        return None
    packed, rank = data
    st = State(Board(n, packed, side, z))
    for seed in req:
        z.tick()
        check(len(seed) == n and all(b in (0, 1) for b in z.walk(seed)), 'bad query')
        if not st.close(seed):
            return None
    if not compress(st):
        return None
    column_ids = z.lists(len(st.par))
    kids, order, at = layout(st, column_ids)
    for h in z.walk(order):
        if not at[h]:
            continue
        d = len(kids[h])
        local = [row for _, row in z.walk(at[h])]
        sub = fast_rec(d, local, side, (), z)
        if sub is None:
            return None
        z.part = WRITE
        image = z.copy(kids[h])
        image.append(h)
        for _ in z.span(len(sub.par) - d - 1):
            image.append(len(st.par))
            st.par.append(-1)
        for v in z.span(len(sub.par)):
            if v != d:
                st.par[image[v]] = image[sub.par[v]]
        for i in z.span(len(local)):
            g, l = sub.answer[i]
            st.answer[column_ids[h][i]] = (image[g] if g != -1 else -1,
                                          image[l] if l != -1 else -1)
    # The inclusion tree and answers now suffice. Discard all working summaries.
    z.part = WRITE
    st.answer = [st.answer[j] for j in z.walk(rank)]
    st.a.m = len(cols)
    return serialize(st)


def compact_limit(n, m, q):
    h = min(n, m)
    u = min(m, 4 * n * n)
    return 1048576 * ((n + 1) * (m + q + 1) +
                      (h + 1) * (u + 1) * (1 + h.bit_length()) ** 2)


def compact_within(z, n, m, q):
    h = min(n, m)
    b = 1 + (3 * h).bit_length()
    u = min(m, 4 * n * n)
    return (all(type(x) is int and x >= 0 for x in z.ops)
            and 0 < sum(z.ops) < compact_limit(n, m, q)
            and z.frames <= 6 * h + 1 and z.rounds <= z.frames + z.wins
            and z.wins <= 3 * h * b and z.relabels <= 36 * h * b * b
            and z.attempts == z.wins + z.fails + z.timeouts
            and z.attempts <= 3 * z.layers
            and z.credit <= 24576 * (h + 1) * (u + 1) * b)


# Oracle boundary. Bit sets and dictionaries below are used only by tests.
def cross(a, b):
    return bool(a & b and a & ~b and b & ~a)


def ones(x):
    return bin(x).count('1')


def mask(v):
    return sum(int(b) << i for i, b in enumerate(v))


def valid(n, cols, req, ans):
    """Independent replay, including event clades recovered from the raw placements."""
    if ans is None or len(ans) != 2:
        return False
    edges, rows = ans
    m = len(cols)
    if len(edges) > 2 * m or len(rows) != n or any(len(c) != n for c in cols):
        return False
    states = [[0] * m]
    seen = set()
    for edge in edges:
        if len(edge) != 3 or not all(type(x) is int for x in edge):
            return False
        p, j, s = edge
        if not (0 <= p < len(states) and 0 <= j < m and s in (1, 2)):
            return False
        if (j, s) in seen or states[p][j] + 1 != s:
            return False
        seen.add((j, s))
        w = states[p][:]
        w[j] = s
        states.append(w)
    below = [0] * len(states)
    for i, u in enumerate(rows):
        if type(u) is not int or not 0 <= u < len(states):
            return False
        below[u] |= 1 << i
        for j in range(m):
            c = cols[j][i]
            if c not in (FREE, ONE, PRE, POST) or states[u][j] not in (
                    (0, 2), (1,), (0,), (2,))[c]:
                return False
    for i in range(len(edges), 0, -1):
        below[edges[i - 1][0]] |= below[i]
    for d in req:
        if len(d) != n or any(x not in (0, 1) for x in d):
            return False
        b = mask(d)
        if any(cross(b, x) for x in below):
            return False
        below.append(b)
    return True


def rooted(labels):
    """Generate every full rooted binary topology, left side contains first label."""
    if len(labels) == 1:
        yield labels[0]
        return
    tail = labels[1:]
    for k in range(len(tail)):
        for extra in combinations(tail, k):
            right = tuple(t for t in tail if t not in extra)
            for l in rooted(labels[:1] + extra):
                for r in rooted(right):
                    yield l, r


def topology(n, t):
    children = [[] for _ in range(n)]

    def build(node):
        if type(node) is int:
            return node
        a, b = map(build, node)
        children.append([a, b])
        return len(children) - 1

    root = build(t)
    return children, root


def index_directed(n):
    exact = {}
    clades = [0] * (1 << n)
    count = 0
    for t in rooted(tuple(range(n))):
        kids, root = topology(n, t)
        label = 1 << count
        count += 1
        descendants = []
        clades[0] |= label
        for v, child in enumerate(kids):
            d = 1 << v if v < n else sum(descendants[z] for z in child)
            descendants.append(d)
            clades[d] |= label
        # Location v means the edge above v, including the stem.
        for gain in range(-1, root + 1):
            for loss in range(-1, root + 1 if gain >= 0 else 0):
                state = [0] * (root + 1)
                for v in range(root, -1, -1):
                    if v == gain:
                        state[v] += 1
                    if v == loss:
                        if state[v] != 1:
                            break
                        state[v] = 2
                    for x in kids[v]:
                        state[x] = state[v]
                else:
                    key = tuple(state[:n])
                    exact[key] = exact.get(key, 0) | label
    check(count == (0, 1, 1, 3, 15, 105, 945)[n], 'rooted count')
    domains = {}
    for side in (PRE, POST):
        for c in product((FREE, ONE, side), repeat=n):
            if c in domains:
                continue
            allowed = 0
            for pattern in product(*[((0, 2), (1,), (0,), (2,))[v] for v in c]):
                allowed |= exact.get(pattern, 0)
            domains[c] = allowed
    return clades, domains


def expected(idx, cols, req=()):
    h, col = idx
    answer = h[0]
    for x in cols:
        answer &= col[tuple(x)]
    for d in req:
        answer &= h[mask(d)]
    return bool(answer)


def run(n, cols, side, req, want, stats=None):
    z = Meter()
    ans = solve(n, cols, side, req, z)
    check(within(z, n, len(cols), len(req)), ('cost', n, len(cols), vars(z)))
    check((ans is not None) == want, ('decision', n, cols, side, req, want))
    if want:
        check(valid(n, cols, req, ans), ('replay', n, side, cols, req, ans))
    fast = FastMeter()
    out = near(n, cols, side, req, fast)
    check(fast_within(fast, n, len(cols), len(req)), ('fast budget', n, vars(fast)))
    check((out is not None) == want, ('fast decision', n, cols, side, req, want))
    if want:
        check(valid(n, cols, req, out), ('fast replay', n, side, cols, req, out))
    last = FastMeter()
    tree = compact(n, cols, side, req, last)
    check(compact_within(last, n, len(cols), len(req)), ('compact budget', n, vars(last)))
    check((tree is not None) == want, ('compact decision', n, cols, side, req, want))
    if want:
        check(valid(n, cols, req, tree), ('compact replay', n, side, cols, req, tree))
    if stats is not None:
        stats[int(want)] += 1
    return z


def topology_checks(indices):
    result = {}
    for side in (PRE, POST):
        rng = Random(137123 + side)
        stats = {k: [0, 0] for k in ('exhaustive', 'seeded', 'planted', 'boundary')}
        for n in range(1, 7):
            idx = indices[n]
            allcols = tuple(product((FREE, ONE, side), repeat=n))
            reqs = tuple(product((0, 1), repeat=n))
            def test(cols, req=(), key='exhaustive'):
                run(n, cols, side, req, expected(idx, cols, req), stats[key])
            for c in allcols:
                test((c,))
            if n <= 3:
                for cols in product(allcols, repeat=2):
                    for d in reqs:
                        test(cols, (d,))
                for cols in combinations(allcols, 3):
                    test(cols)
                test(allcols)
            if n == 4:
                for cols in product(allcols, repeat=2):
                    test(cols)
            if n >= 4:
                for _ in range(1600):
                    cols = tuple(rng.choice(allcols) for _ in range(rng.randrange(1, 10)))
                    q = tuple(rng.choice(reqs) for _ in range(rng.choice((0, 0, 0, 1, 2, 3))))
                    test(cols, q, 'seeded')
                for _ in range(400):
                    label = 1 << rng.randrange(ones(idx[0][0]))
                    pool = [c for c in allcols if idx[1][c] & label]
                    reqpool = [d for d in reqs if idx[0][mask(d)] & label]
                    cols = tuple(rng.choice(pool) for _ in range(rng.randrange(2, 16)))
                    q = tuple(rng.choice(reqpool) for _ in range(rng.randrange(5)))
                    check(expected(idx, cols, q), 'planting error')
                    test(cols, q, 'planted')
        for n, cols, q, yes in (
                (0, (), (), True), (0, ((), ()), ((),), True),
                (1, ((ONE,), (FREE,), (side,)) * 5, ((1,), (1,), (0,)), True),
                (2, tuple(product((FREE, ONE, side), repeat=2)), (), True),
                (4, (), ((1, 1, 0, 0), (0, 1, 1, 0)), False),
                (4, (), ((1, 0, 0, 0), (0, 0, 0, 0)) * 4, True),
                (4, ((side, FREE, FREE, side),) * 2, (), True),
                (4, ((ONE, ONE, ONE, FREE),) * 4, ((1, 0, 0, 1), (1, 1, 0, 1)), True),
                (5, ((ONE, ONE, FREE, side, side),) * 9, (), True),
                (129, ((side,) * 120 + (ONE,) * 9,), (), True)):
            if n and n <= 6:
                check(expected(indices[n], cols, q) == yes, 'bad boundary expectation')
            run(n, cols, side, q, yes, stats['boundary'])
        result['pre' if side == PRE else 'post'] = stats
    return result


def raw_index(n):
    """Try every vertex labeling, count monochromatic components by vertices minus edges."""
    ans = [0] * (1 << n)
    if n <= 1:
        return [1] * (1 << n)
    count = 0
    for t in rooted(tuple(range(n - 1))):
        kids, root = topology(n - 1, t)
        last = len(kids)
        edge = [(1 << p) | (1 << c) for p in range(last) for c in kids[p]]
        edge.append((1 << root) | (1 << last))
        for x in range(1 << (last + 1)):
            zero = ones(x)
            one = last + 1 - zero
            for e in edge:
                if e & x == e:
                    zero -= 1
                elif not e & x:
                    one -= 1
            if zero <= 2 and one <= 1:
                pattern = (x & ((1 << (n - 1)) - 1)) | ((x >> last) << (n - 1))
                ans[pattern] |= 1 << count
        count += 1
    check(count == (0, 0, 1, 1, 3, 15, 105, 945)[n], 'unrooted count')
    return ans


def raw_ok(idx, zs):
    common = idx[0]
    for a in zs:
        common &= idx[a]
    return bool(common)


def raw_valid(n, zs, edges, labels, rows):
    """Flood fill on an explicit, possibly nonbinary vertex-labeled tree."""
    v = len(labels)
    if not v or len(edges) != v - 1 or len(rows) != n:
        return False
    if any(len(r) != len(zs) or any(x not in (0, 1) for x in r) for r in labels):
        return False
    nbr = [set() for _ in labels]
    for x, y in edges:
        if not 0 <= x < v or not 0 <= y < v or x == y or x in nbr[y]:
            return False
        nbr[x].add(y)
        nbr[y].add(x)
    for i, x in enumerate(rows):
        if not 0 <= x < v or any(labels[x][j] == (z >> i & 1) for j, z in enumerate(zs)):
            return False
    for j in range(-1, len(zs)):
        todo = set(range(v))
        components = [0, 0]
        while todo:
            x = todo.pop()
            state = 1 if j < 0 else labels[x][j]
            components[state] += 1
            if components[0] > 2 or components[1] > 1:
                return False
            work = [x]
            while work:
                for b in nbr[work.pop()] & todo:
                    if j < 0 or labels[b][j] == state:
                        todo.remove(b)
                        work.append(b)
    return True


def hit(zs, pairs):
    used = 0
    for p in pairs:
        if ones(p) != 2 or p & used:
            return False
        used |= p
    return all(ones(z) <= 2 or (ones(z) == 3 and any(z & p == p for p in pairs))
               for z in zs)


def matching(zs, used=0):
    left = [z for z in zs if ones(z) > 2]
    if not left:
        return ()
    z = min(left, key=lambda a: ones(a & ~used))
    bits = [1 << i for i in range(z.bit_length()) if (z & ~used) >> i & 1]
    for a, b in combinations(bits, 2):
        p = a | b
        rest = matching([w for w in left if w & p != p], used | p)
        if rest is not None:
            return (p,) + rest
    return None


def replay_matching(n, zs, pairs):
    if not hit(zs, pairs) or any(p >= 1 << n for p in pairs):
        return False
    labels = [[1] * len(zs)]
    edges = []
    parent = [0] * n
    for p in pairs:
        edges.append((0, len(labels)))
        for i in range(n):
            if p >> i & 1:
                parent[i] = len(labels)
        labels.append([int(p & z != p) for z in zs])
    rows = []
    for i in range(n):
        edges.append((parent[i], len(labels)))
        rows.append(len(labels))
        labels.append([1 - (z >> i & 1) for z in zs])
    return raw_valid(n, zs, edges, labels, rows)


def dropbit(x, i):
    return (x & ((1 << i) - 1)) | ((x >> (i + 1)) << i)


def remove_at(seq, i):
    return seq[:i] + seq[i + 1:]


def edits_raw(n, zs):
    for i in range(n):
        yield n - 1, tuple(dropbit(z, i) for z in zs)
    for i in range(len(zs)):
        yield n, remove_at(zs, i)


def minimal_raw(n, zs, raw):
    return (not raw_ok(raw[n], zs) and
            all(raw_ok(raw[h], cols) for h, cols in edits_raw(n, zs)))


def cube_repair(n, zs):
    m = len(zs)
    data = [sum((1 - (z >> i & 1)) << j for j, z in enumerate(zs)) for i in range(n)]
    if m == 2:
        vertices = [0, 1, 3, 2]
        edges = [(0, 1), (1, 2), (2, 3)]
    else:
        dead = next(t for t in range(7) if t not in data)
        w = ones(dead)
        base = (((1, 3), (2, 6), (3, 7), (4, 5), (5, 7), (6, 7)),
                ((0, 2), (2, 6), (3, 7), (4, 5), (5, 7), (6, 7)),
                ((0, 1), (1, 5), (2, 6), (4, 6), (5, 7), (6, 7)))[w]
        perm = sorted(range(3), key=lambda i: -(dead >> i & 1))
        vertices = [sum(((t >> j) & 1) << perm[j] for j in range(3))
                    for t in range(8) if t != (1 << w) - 1]
        ids = [t for t in range(8) if t != (1 << w) - 1]
        edges = [(ids.index(a), ids.index(b)) for a, b in base]
    labels = [[(t >> j) & 1 for j in range(m)] for t in vertices]
    return raw_valid(n, zs, edges, labels, [vertices.index(t) for t in data])


def unrooted_minima(raw):
    for n in range(5):
        check(raw_ok(raw[n], range(1 << n)), 'all columns through four rows')
    check(raw_ok(raw[4], (3, 5)), 'entire two-coordinate cube')
    for r in range(256):
        profile = [i for i in range(8) if r >> i & 1]
        no = (r & 127) == 127
        zs = tuple(mask([1 - (p >> j & 1) for p in profile]) for j in range(3))
        if len(profile) <= 7:
            check(raw_ok(raw[len(profile)], zs) != no, 'cube subset')
        else:
            check(not raw_ok(raw[7], tuple(z & 127 for z in zs)), 'cube subset inclusion')
        if not no:
            check(cube_repair(len(profile), zs), 'cube tree')
    counts = []
    for n in (5, 6, 7):
        hard = tuple(z for z in range(1 << n) if 3 <= ones(z) <= n - 2)
        check(all((raw[n][z] == raw[n][0]) == (z not in hard)
                  for z in range(1 << n)), 'star range')
        bad = []
        for m in range(5 if n == 5 else 4):
            for zs in combinations(hard, m):
                if not raw_ok(raw[n], zs):
                    bad.append(zs)
        check(len(bad) == {5: 15, 6: 0, 7: 840}[n], ('minima count', n))
        for zs in bad:
            check(minimal_raw(n, zs, raw), 'minimality of labeled minimum')
            if n == 5:
                check(sorted(sum(not (z >> i & 1) for z in zs) for i in range(5))
                      == [0, 2, 2, 2, 2], 'square characterization')
                check(matching(zs) is None, 'square matching')
            else:
                check({sum((1 - (z >> i & 1)) << j for j, z in enumerate(zs))
                       for i in range(n)} == set(range(7)), 'punctured cube')
            for h, w in edits_raw(n, zs):
                if n == 5:
                    p = matching(w)
                    check(p is not None and replay_matching(h, w, p), 'square repair')
                else:
                    check(cube_repair(h, w), 'punctured cube repair')
        counts.append(len(bad))
    five = [z for z in range(32) if ones(z) == 3]
    for r in range(1024):
        zs = tuple(z for i, z in enumerate(five) if r >> i & 1)
        check(raw_ok(raw[5], zs) == (matching(zs) is not None), 'five-row matching')
    return {'by_rows_5_6_7': counts, 'cube_subsets': 256, 'five_row_families': 1024,
            'labeled_repairs': 15 * 9 + 840 * 10}


def edits(n, cols):
    for i in range(n):
        yield n - 1, tuple(remove_at(c, i) for c in cols), 0, i
    for j in range(len(cols)):
        yield n, remove_at(cols, j), 1, j
    for j, c in enumerate(cols):
        for i, x in enumerate(c):
            if x in (PRE, POST):
                yield n, cols[:j] + (c[:i] + (FREE,) + c[i + 1:],) + cols[j + 1:], 2, j


def minimal_directed(n, cols, idx):
    return (not expected(idx[n], cols)
            and all(expected(idx[h], c) for h, c, _, _ in edits(n, cols)))


def column(n, support, pins=(), side=PRE):
    return tuple(ONE if i in support else side if i in pins else FREE for i in range(n))


def directed_minima(indices):
    report = {}
    for side in (PRE, POST):
        for n in (1, 2):
            allcols = tuple(product((FREE, ONE, side), repeat=n))
            check(expected(indices[n], allcols), 'complete two-row family')
        check(expected(indices[3], ((FREE, ONE, side),)), 'one column all profiles')
        universe = tuple(product((FREE, ONE, side), repeat=3))
        bad = [(a, b) for a, b in combinations(universe, 2)
               if minimal_directed(3, (a, b), indices)]
        predicted = set()
        for a, b in product(range(3), repeat=2):
            if a != b:
                if side == PRE:
                    pair = [column(3, set(range(3)) - {x}, (x,)) for x in (a, b)]
                else:
                    pair = [column(3, (a,), set(range(3)) - {a}, POST),
                            column(3, (b,), (a,), POST)]
                predicted.add(tuple(sorted(pair)))
        check(set(bad) == predicted, 'pin-minimal characterization')
        total = 0
        for cols in bad:
            run(3, cols, side, (), False)
            for h, c, _, _ in edits(3, cols):
                run(h, c, side, (), True)
                total += 1
        report['pre' if side == PRE else 'post'] = [len(bad), total]
    return report


def chain_repair(n, cols, order):
    """Use one path. Gains at first 1, losses just after last 1."""
    if sorted(order) != list(range(n)):
        return False
    events = [[] for _ in range(n)]
    for j, col in enumerate(cols):
        hits = [i for i, x in enumerate(order) if col[x] == ONE]
        if hits:
            events[hits[0]].append((j, 1))
            if hits[-1] + 1 < n:
                events[hits[-1] + 1].append((j, 2))
        elif POST in col:
            events[0].extend(((j, 1), (j, 2)))
    edges = []
    rows = [0] * n
    for k, x in enumerate(order):
        for j, v in events[k]:
            edges.append((len(edges), j, v))
        rows[x] = len(edges)
    return valid(n, cols, (), (edges, rows))


def pre_path(n):
    return tuple(column(n, (j, j + 1), (n - 1,) if not j else (0,) if j == n - 2 else ())
                 for j in range(n - 1))


def post_cycle(n):
    return tuple(column(n, (i,), ((i + 1) % n,), POST) for i in range(n))


def rotate(n, first):
    return [(i + first) % n for i in range(n)]


def pre_repair(n, cols, kind, j):
    if kind == 2:
        order = list(range(n))
        if j:
            order.reverse()
        return chain_repair(n, cols, order)
    # Edge deletion makes a forest. A former edge reduced to a singleton
    # uses just its own leaf, including a surviving endpoint pin.
    h = n - int(kind == 0)
    block = [list(range(j + int(kind == 1))), list(range(j + int(kind == 1), h))]
    loc = {}
    for b in block:
        for i, x in enumerate(b):
            loc[x] = b[i:]
    events = {}
    for t, c in enumerate(cols):
        s = tuple(x for x in range(h) if c[x] == ONE)
        if not s:
            continue
        gain = s if len(s) == 1 else tuple(loc[s[0]])
        loss = tuple(x for x in gain if x not in s)
        events.setdefault(gain, []).append((t, 1))
        if loss:
            events.setdefault(loss, []).append((t, 2))
    edges, rows = [], [0] * h
    for cl in sorted(events, key=lambda x: -len(x)):
        p = rows[cl[0]]
        for t, e in events[cl]:
            edges.append((p, t, e))
            p = len(edges)
        for x in cl:
            rows[x] = p
    return valid(h, cols, (), (edges, rows))


def families(indices, raw):
    result = {}
    sizes = (3, 4, 5, 6, 7, 9, 12, 17, 23)
    for side in (PRE, POST):
        checks = [0, 0, 0]
        for n in sizes:
            cols = pre_path(n) if side == PRE else post_cycle(n)
            run(n, cols, side, (), False)
            if n <= 6:
                check(minimal_directed(n, cols, indices), 'indexed family')
            for h, c, kind, j in edits(n, cols):
                run(h, c, side, (), True)
                if side == PRE:
                    check(pre_repair(n, c, kind, j), ('path repair', n, kind, j))
                else:
                    order = rotate(n, j + 1)
                    if kind == 0:
                        order = [x - int(x > j) for x in order if x != j]
                    check(chain_repair(h, c, order), 'cycle repair')
                checks[kind] += 1
        result['pre' if side == PRE else 'post'] = [list(sizes), checks]
    odds = (5, 7, 9, 11, 13, 15, 17, 19)
    count = 0
    for k in odds:
        zs = tuple(sum(1 << ((i + a) % k) for a in range(3)) for i in range(k))
        check(matching(zs) is None, 'odd matching obstruction')
        if k <= 7:
            check(minimal_raw(k, zs, raw), 'indexed odd family')
        for t, (n, w) in enumerate(edits_raw(k, zs)):
            r = t % k
            # Deleted row r, or omitted window starting at r. Leave the
            # omitted window's middle vertex unmatched in the latter case.
            start = r + (1 if t < k else 2)
            order = rotate(k, start)[:-1]
            if t < k:
                order = [x - int(x > r) for x in order]
            p = tuple((1 << a) | (1 << b) for a, b in zip(order[::2], order[1::2]))
            check(replay_matching(n, w, p), ('window repair', k, t))
            count += 1
    result['unrooted'] = [list(odds), count]
    return result


def audit_state(st):
    """Recompute every cached predicate from plain row lists, independently."""
    n, a, par = st.a.n, st.a, st.par
    count = len(par)
    if not n < count < 2 * n or par[n] != -1:
        return False
    leaves, kids = [set() for _ in par], [[] for _ in par]
    for i, parent in enumerate(par):
        if i != n:
            if not n <= parent < count or i == parent:
                return False
            kids[parent].append(i)
    for i in range(n):
        v = i
        while v != -1:
            if i in leaves[v]:
                return False
            leaves[v].add(i)
            v = par[v]
    if any(not leaves[x] or len(kids[x]) < 2 for x in range(n, count)):
        return False
    if len(st.summary) != count or len(st.count) != count:
        return False
    for j, c in enumerate(a.cols):
        s = {i for i, x in enumerate(c) if x == ONE}
        p = {i for i, x in enumerate(c) if x == POST}
        f = {i for i, x in enumerate(c) if x == PRE}
        for i in range(count):
            for plane, group in enumerate((s, p | f)):
                bit = j % a.w
                b = 2 * (j // a.w) + plane
                if i != n and bool(st.summary[i][b] >> bit & 1) != bool(leaves[i] & group):
                    return False
                if i >= n and a.m >= a.w:
                    if st.count[i] is None:
                        return False
                    x = sum(((x >> bit) & 1) << k for k, x in enumerate(st.count[i][b]))
                    if x != sum(bool(leaves[v] & group) for v in kids[i]):
                        return False
        pair = st.answer[j]
        if pair is not None:
            if any(not -1 <= v < count for v in pair):
                return False
            gain, loss = (leaves[x] if x >= 0 else set() for x in pair)
            if gain != s | loss or loss & (s | f) or not p <= loss:
                return False
        else:
            h = st.owner[j]
            if not n <= h < count or not s or not s | p <= leaves[h]:
                return False
            if any(leaves[v] & s and not leaves[v] <= s for v in kids[h]):
                return False
            for d in leaves:
                if (d & s and d - s and s - d) or (s < d and p - d):
                    return False
    return True


def legal_candidates(d, candidates):
    return len(candidates) <= 3 and all(
        len(v) == d and all(b in (0, 1) for b in v) and 2 <= sum(v) < d
        for _, v in candidates)


def covers(idx, cols, candidates):
    return not expected(idx, cols) or any(expected(idx, cols, (v,)) for _, v in candidates)


def local_checks(indices):
    rng = Random(237817)
    branches = [0] * 9
    total = possible = 0
    for side in (PRE, POST):
        for n in range(3, 7):
            idx = indices[n]
            pool = [c for c in product((FREE, ONE, side), repeat=n)
                    if 0 < c.count(ONE) < n
                    and (c.count(ONE) > 1 or POST in c)
                    and (c.count(ONE) < n - 1 or PRE in c)]
            if n <= 4:
                groups = (cols for k in range(1, 4) for cols in combinations(pool, k))
            else:
                groups = (tuple(rng.choice(pool) for _ in range(rng.randint(1, 8)))
                          for _ in range(6000))
            for cols in groups:
                candidates = list(cuts(n, [(c.count(ONE), c) for c in cols], Meter()))
                check(legal_candidates(n, candidates), ('nonproper cut', cols))
                check(covers(idx, cols, candidates), ('cut lemma', cols, candidates))
                for code, _ in candidates:
                    branches[code] += 1
                total += 1
                possible += int(expected(idx, cols))
    check(all(branches), ('untested cases', branches))
    return {'cases': total, 'yes': possible, 'seeds_by_branch': branches}


def lane_checks():
    scenarios = checks = 0
    rng = Random(77304)
    for n in (3, 5, 7, 8, 15, 16, 31, 32, 63, 64, 97):
        w = n.bit_length()
        for m in (1, w - 1, w, w + 1, 2 * w + 3):
            for side in (POST, PRE):
                z = Meter()
                cols = []
                for _ in range(m):
                    a = rng.randrange(n)
                    b = rng.randrange(a, n)
                    # Nested suffixes. Avoid pre-pins inside a required gain.
                    cols.append(tuple(ONE if i >= a else side if side == PRE and i < b
                                      else FREE for i in range(n)))
                trial = State(Board(n, cols, side, z))
                check(audit_state(trial), 'initial cache')
                paths = list(range(1, n - 1))
                rng.shuffle(paths)
                for k in paths:
                    d = [int(i >= k) for i in range(n)]
                    copy = trial.fork()
                    check(copy.close(d) and audit_state(copy) and audit_state(trial),
                          ('lane state or fork', n, m, side, k))
                    checks += 1
                    trial = copy
                scenarios += 1
    # General dense bit patterns, independently decoded per scalar column.
    for n in (5, 7, 8, 15, 16, 33, 127, 257):
        m = 3 * n.bit_length() + 1
        cols = [tuple(rng.choice((ONE, POST, FREE)) for _ in range(n)) for _ in range(m)]
        a = Board(n, cols, POST, Meter())
        for length in (0, 1, n // 2, n - 1, n):
            for b in range(2 * a.g):
                words = count_words(a, a.raw, range(length), b)
                for j in range(m):
                    if j // a.w == b // 2:
                        actual = sum(((x >> (j % a.w)) & 1) << r for r, x in enumerate(words))
                        check(actual == cols[j][:length].count(POST if b & 1 else ONE),
                              'decoded lane count')
                        checks += 1
    return {'scenarios': scenarios, 'checks': checks}


def bench():
    rows = []
    for side in (PRE, POST):
        for n, m in ((32, 32), (64, 64), (128, 128), (512, 16), (16, 1024)):
            # Prefix supports, singleton sink, duplicated rows or columns if rectangular.
            k = min(n - 2, m)
            def prefix(j):
                end = 2 + j % k
                return column(n, range(end), (end,) if side == PRE else (), side)
            cols = tuple(prefix(j) for j in range(m))
            z = run(n, cols, side, (), True)
            check(z.commits >= (k - 2) // 2, ('short nested stress', n, m, z.commits))
            rows.append(['nested', side, n, m, 0, z.steps, z.fails, z.forces,
                         z.ops, sum(z.ops), limits(n, m, 0)])
        for n in (33, 65, 129):
            cols = pre_path(n) if side == PRE else post_cycle(n)
            m = len(cols)
            z = run(n, cols, side, (), False)
            rows.append(['obstruction', side, n, m, 0, z.steps, z.fails, z.forces,
                         z.ops, sum(z.ops), limits(n, m, 0)])
        n = 257
        cols = tuple(column(n, range(i, n)) for i in range(0, n, 13))
        req = tuple(tuple(int(i >= r) for i in range(n)) for r in range(1, n - 1))
        z = run(n, cols, side, req, True)
        rows.append(['requirements', side, n, len(cols), len(req), z.steps, z.fails,
                     z.forces, z.ops, sum(z.ops), limits(n, len(cols), len(req))])
    return rows


def pin_valid(st, index, block, groups):
    """Compare dynamic statistics with scans of the actual leaves."""
    if not audit_state(st):
        return False
    n = st.a.n
    kids, order = st.shape()
    leaves = [set() for _ in order]
    for v in order:
        if v < n:
            leaves[v].add(v)
        if st.par[v] >= 0:
            leaves[st.par[v]].update(leaves[v])
    for j, col in enumerate(st.a.cols):
        marked = {i for i, x in enumerate(col) if x == POST}
        for h in range(n, len(order)):
            hits = [x for x in kids[h] if leaves[x] & marked]
            if len(hits) != index.totals[h][j]:
                return False
            if sum(index.labels[v] for v in hits) != index.sums[h][j]:
                return False
            for g in {block[x] for x in kids[h]}:
                c = index.lab[g]
                if index.counts[c][j] != sum(block[x] == g for x in hits):
                    return False
                other = {block[x] for x in hits if block[x] != g}
                want = -1 if not other else next(iter(other)) if len(other) == 1 else -2
                if index.external(g, h, j, groups) != want:
                    return False
    return True


def simple_groups(st, kids, live, block):
    for h, row in enumerate(kids):
        edges = []
        for j, s, runs in live[h]:
            pos = {u for l, r in runs for u in row[l:r]}
            if len(pos) != s or not pos:
                return False
            observed = set()
            for i in range(st.a.n):
                if st.a.cols[j][i] != ONE:
                    continue
                v = i
                while v >= 0 and st.par[v] != h:
                    v = st.par[v]
                observed.add(v)
            if pos != observed:
                return False
            edges.append(pos)
        for x in row:
            reach = {x}
            for _ in range(len(edges)):
                for e in edges:
                    if reach & e:
                        reach |= e
            if reach != {u for u in row if block[u] == block[x]}:
                return False
    return True


def sparse_checks(indices):
    rng = Random(187701)
    audited = yes = 0
    codes = [0] * 6
    for n in range(3, 7):
        for side in (PRE, POST):
            for _ in range(500):
                m = rng.randrange(1, 10)
                seq = list(range(n))
                rng.shuffle(seq)
                cols = []
                for j in range(m):
                    l = rng.randrange(n)
                    r = rng.randrange(l, n)
                    cols.append(tuple(ONE if l <= t <= r else
                                      side if (t < l) == (side == PRE) and rng.randrange(2)
                                      else FREE for t in seq))
                z = FastMeter()
                a = Board(n, cols, side, z)
                st = State(a)
                check(compress(st), 'rejected planted profiles')
                rank = list(range(n))
                rng.shuffle(rank)
                runs = intervals(a, sorted(range(n), key=lambda i: rank[i]))
                pin = PinIndex()
                while True:
                    order, kids, live = sparse_layout(st, runs, rank)
                    block, groups, local = components(z, kids, live)
                    check(simple_groups(st, kids, live, block), 'sparse components')
                    if side == POST:
                        pin.update(st, block, groups)
                        check(pin_valid(st, pin, block, groups), 'moments')
                    h = next((u for u in order if live[u]), -1)
                    audited += 1
                    if h < 0:
                        break
                    cand = fast_candidates(st, h, kids[h], live[h], block, groups, local[h], pin)
                    seeds = [expand(st, kids[h], g, order) for g in cand]
                    check(legal_candidates(n, list(enumerate(seeds))), 'sparse cut sizes')
                    pres = []
                    for v in range(n + 1, len(order)):
                        d = []
                        for i in range(n):
                            u = i
                            while u != v and u >= 0:
                                u = st.par[u]
                            d.append(int(u == v))
                        pres.append(d)
                    check(any(expected(indices[n], cols, pres + [g]) for g in seeds),
                          'sparse cut coverage')
                    st = schedule(st, seeds)
                    check(st is not None, 'planted race')
                check(valid(n, cols, (), serialize(st)), 'planted replay')
                yes += 1
                codes = [x + y for x, y in zip(codes, z.kcase)]
    return {'planted': yes, 'layouts': audited, 'cases_by_branch': codes}


def fast_bench():
    rng = Random(158737)
    report = []
    for side in (PRE, POST):
        for n, m in ((32, 32), (64, 64), (128, 128), (512, 16), (16, 1024)):
            perm = list(range(n))
            rng.shuffle(perm)
            k = min(n - 2, m)
            nested = [tuple(ONE if v < 2 + i % k else
                            side if v == 2 + i % k and side == PRE else FREE for v in perm)
                      for i in range(m)]
            if side == PRE:
                hard = pre_path(n)
                dense = [tuple(ONE if v in (i % (n - 1), i % (n - 1) + 1) else
                               PRE if v < i % (n - 1) else FREE for v in perm)
                         for i in range(m)]
            else:
                hard = post_cycle(n)
                dense = [tuple(ONE if v == i % n else POST if v > i % n else FREE
                               for v in perm) for i in range(m)]
            tests = [('nested', nested, True), ('dense', dense, True)]
            if m == n:
                tests.append(('no', hard, False))
            for name, cols, want in tests:
                z = FastMeter()
                ans = near(n, cols, side, (), z)
                check((ans is not None) == want and (not want or valid(n, cols, (), ans)),
                      ('fast stress', name, n, side))
                check(fast_within(z, n, len(cols), 0), ('fast counters', vars(z)))
                report.append([name, side, n, len(cols), z.rounds, z.timeouts, z.relabels,
                               z.credit, z.ops, sum(z.ops), fast_limit(n, len(cols), 0)])
    check(any(r[5] for r in report) and any(r[6] for r in report), 'stress coverage')
    return report


def compact_tests():
    results = []
    for side in (PRE, POST):
        for n, m in ((1024, 8), (8, 4096), (96, 96), (64, 128)):
            def gen(j):
                if n == 64:
                    a = (j % 4) * 16
                    b = a + 2 + (j // 4) % 13
                    return column(n, range(a, b), (b,) if side == PRE else (), side)
                right = 1 + (j % (n - 1))
                left = (j // (n - 1)) % right
                return tuple(ONE if left <= i < right else side if
                             (i < left if side == PRE else i >= right) and
                             (i + j) % 3 == 0 else FREE for i in range(n))
            cols = tuple(gen(j) for j in range(m))
            req = () if n != 64 else tuple(tuple(int(k <= i < k + 16)
                                        for i in range(n)) for k in range(0, 64, 16))
            z = FastMeter()
            out = compact(n, cols, side, req, z)
            check(valid(n, cols, req, out) and compact_within(z, n, m, len(req)),
                  ('packed stress', n, m, side, vars(z)))
            results.append([side, n, m, len(req), z.frames, z.ops, sum(z.ops),
                            compact_limit(n, m, len(req))])
    return results


def fast_controls(reject):
    n = 6
    cols = post_cycle(n)[:-1]
    z = FastMeter()
    st = State(Board(n, cols, POST, z))
    order, kids, live = sparse_layout(st, intervals(st.a, range(n)), list(range(n)))
    block, groups, local = components(z, kids, live)
    pin = PinIndex()
    pin.update(st, block, groups)
    check(pin_valid(st, pin, block, groups), 'post control baseline')
    pin.sums[n][1] += 1
    reject('wrong weighted sum', pin_valid(st, pin, block, groups))
    pin.sums[n][1] -= 1
    pin.totals[n][1] += 1
    reject('wrong pin total', pin_valid(st, pin, block, groups))
    pin.totals[n][1] -= 1
    pin.counts[0][1] += 1
    reject('wrong component count', pin_valid(st, pin, block, groups))
    pin.counts[0][1] -= 1
    bad = block[:]
    bad[1] = bad[0]
    reject('merged components', simple_groups(st, kids, live, bad))
    bad_live = [[] for _ in live]
    bad_live[n] = [(0, 1, [(1, 2)])]
    reject('shifted run', simple_groups(st, kids, bad_live, block))
    g = [0] * (n - 2) + [1, 1]
    trial = st.fork()
    trial.cap = n
    reject('overdrawn trial', trial.close(g))
    reject('timeout confused with conflict', not trial.dry)
    check(audit_state(st) and schedule(st, [g]) is not None, 'budget recovery')
    for name in ('frames', 'rounds', 'relabels', 'wins', 'credit', 'timeouts'):
        probe = FastMeter()
        near(n, cols, POST, (), probe)
        setattr(probe, name, 10 ** 9)
        reject('fast budget ' + name, fast_within(probe, n, len(cols), 0))
    probe = FastMeter()
    probe.ops[0] = fast_limit(n, len(cols), 0)
    reject('near-linear cap', fast_within(probe, n, len(cols), 0))
    probe.ops[0] = compact_limit(n, len(cols), 0)
    reject('compact cap', compact_within(probe, n, len(cols), 0))
    cols = tuple(product((0, 1), repeat=9))
    reject('excess support types', merged_supports(9, cols, POST, Meter()) is not None)
    merged, rank = merged_supports(3, [(ONE, POST, FREE), (ONE, FREE, POST)], POST, Meter())
    reject('omitted pin on equal supports', merged != [[ONE, POST, POST]] or rank != [0, 0])
    reject('pin union inconsistent', compact(3, [(ONE, POST, FREE),
           (ONE, FREE, POST), (POST, ONE, FREE)], POST) is not None)


def controls(idx, raw):
    names = []

    def reject(name, value):
        check(not value, ('accepted control', name))
        names.append(name)

    empty = ([], [0])
    path = [(0, 0, 1), (1, 0, 2)]
    reject('loss first', valid(1, [(POST,)], (), ([(0, 0, 2)], [1])))
    reject('loss on sibling', valid(1, [(FREE,)], (), ([(0, 0, 1), (0, 0, 2)], [0])))
    reject('parallel gains', valid(1, [(ONE,)], (), ([(0, 0, 1)] * 2, [1])))
    reject('two losses', valid(1, [(POST,), (FREE,)], (), (path + [(1, 0, 2)], [2])))
    reject('self parent', valid(1, [(ONE,)], (), ([(1, 0, 1)], [1])))
    reject('negative parent', valid(1, [(ONE,)], (), ([(-1, 0, 1)], [1])))
    reject('bad index', valid(1, [(ONE,)], (), ([(0, 1, 1)], [1])))
    reject('illegal event', valid(1, [(FREE,)], (), ([(0, 0, 3)], [1])))
    reject('edge cap', valid(1, [(FREE,)], (), (path + [(2, 0, 1)], [0])))
    reject('missing placement', valid(1, [], (), ([], [])))
    reject('placement past end', valid(1, [], (), ([], [1])))
    reject('state one absent', valid(1, [(ONE,)], (), empty))
    reject('post lost', valid(1, [(POST,)], (), empty))
    reject('pre lost', valid(1, [(PRE,)], (), (path, [2])))
    reject('free cannot be one', valid(1, [(FREE,)], (), (path, [1])))
    d, e = (1, 1, 0), (1, 0, 1)
    reject('crossing query', valid(3, [d], (e,), (path[:1], [1, 1, 0])))
    reject('mutual queries', valid(3, [], (d, e), ([], [0] * 3)))
    reject('mixed directions', dimensions(1, [(PRE,), (POST,)], POST, Meter()))
    reject('bad length', dimensions(2, [(ONE,)], PRE, Meter()))
    reject('bad cell', dimensions(1, [(4,)], POST, Meter()))
    reject('strict post rule', solve(3, [(ONE, FREE, POST)], POST, (d,)) is not None)
    reject('forced loss pre conflict', solve(3, [(ONE, ONE, PRE)], PRE, (e,)) is not None)
    reject('forced loss misses post', solve(4, [(ONE, ONE, FREE, POST)], POST,
                                            ((1, 0, 1, 0),)) is not None)
    reject('support equality treated strictly',
           solve(3, [(ONE, ONE, POST)], POST, (d,)) is None)
    reject('mixed closures', solve(3, [], POST, (d, e)) is not None)
    reject('trivial cut', legal_candidates(3, [(1, (1, 0, 0))]))
    reject('whole cut', legal_candidates(3, [(1, (1, 1, 1))]))
    reject('overlong cut list', legal_candidates(3, [(1, d)] * 4))
    reject('missed forced orientation', covers(idx[3], [(ONE, ONE, PRE)], [(0, e)]))
    reject('false singleton solution', any(cuts(3, [(1, c) for c in post_cycle(3)], Meter())))
    a = Board(4, [(ONE, ONE, FREE, POST), (FREE, FREE, ONE, ONE),
                  (ONE, ONE, FREE, FREE), (FREE, FREE, POST, ONE)], POST, Meter())
    st = State(a)
    check(st.close((1, 1, 0, 0)) and audit_state(st), 'control baseline')
    c = st.fork()
    c.par[0] = 0
    reject('parent cycle', audit_state(c))
    c = st.fork()
    c.par[1] = 4
    reject('unary interior', audit_state(c))
    c = st.fork()
    c.owner[0] = 5
    reject('lost nonlocal post', audit_state(c))
    c = st.fork()
    c.owner[1] = 5
    reject('wrong block', audit_state(c))
    c = st.fork()
    c.summary[5] = c.summary[5][:]
    c.summary[5][0] ^= 1
    reject('bad OR', audit_state(c))
    c = st.fork()
    c.count[4] = [row[:] for row in c.count[4]]
    c.count[4][0][0] ^= 2
    reject('corrupt count', audit_state(c))
    c = st.fork()
    c.answer[0] = (5, -1)
    reject('wrong forced answer', audit_state(c))
    c = st.fork()
    reject('split a child', c.close((1, 0, 1, 0)))
    check(audit_state(st), 'fork alias')
    for attr, value in [('attempts', 8), ('commits', 9), ('fails', 99),
                        ('steps', 999), ('batched', 200), ('child_visits', 10000),
                        ('forces', 999), ('inserts', 124), ('ops', [-1] * 7),
                        ('ops', [limits(3, 2, 0)] + [0] * 6)]:
        z = run(3, pre_path(3), PRE, (), False)
        setattr(z, attr, value)
        reject('budget ' + attr + ' ' + str(value), within(z, 3, 2, 0))
    reject('uncaptured triple', hit((7,), (9,)))
    reject('pairs intersect', hit((7, 11), (3, 5)))
    reject('bogus pair size', hit((7,), (7,)))
    reject('wrong pair range', replay_matching(5, (7,), (3, 48)))
    reject('split ones', raw_valid(2, (0,), [(0, 1), (1, 2)], [(1,), (0,), (1,)], [0, 2]))
    reject('three zeros', raw_valid(3, (7,), [(0, i) for i in (1, 2, 3)],
                                    [(1,), (0,), (0,), (0,)], [1, 2, 3]))
    reject('wrong leaf', raw_valid(1, (0,), [], [(0,)], [0]))
    reject('open odd ring', minimal_raw(5, (7, 14, 28, 25), raw))
    reject('repeated square edge', minimal_raw(5, (7, 11, 21, 25, 25), raw))
    reject('redundant raw row', minimal_raw(6, (7, 11, 21, 25), raw))
    reject('repeated pre column', minimal_directed(3, pre_path(3) + pre_path(3)[:1], idx))
    reject('relaxable post pin', minimal_directed(3, ((ONE, POST, POST),
                                                     (POST, ONE, POST)), idx))
    reject('spurious row', minimal_directed(4, tuple(c + (FREE,) for c in pre_path(3)), idx))
    reject('open post cycle', minimal_directed(4, post_cycle(4)[1:], idx))
    reject('bad relaxed order', chain_repair(4, post_cycle(4)[1:], [0, 1, 2, 3]))
    reject('repeated order label', chain_repair(3, (), [0, 0, 1]))
    fast_controls(reject)
    check(len(names) == len(set(names)) and len(names) >= 25, 'negative control coverage')
    return names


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
    ast_result = ast_counts()
    indices = [None] + [index_directed(n) for n in range(1, 7)]
    raw = [raw_index(n) for n in range(8)]
    negative = controls(indices, raw)
    result = {'ast': ast_result, 'negative_controls': negative,
              'negative_count': len(negative), 'count_order': ['NO', 'YES'],
              'rooted_topologies': [ones(x[0][0]) for x in indices[1:]],
              'directed': topology_checks(indices), 'cut_tests': local_checks(indices),
              'lane_tests': lane_checks(), 'directed_minima_and_repairs': directed_minima(indices),
              'unrooted_minima': unrooted_minima(raw), 'families': families(indices, raw),
              'ops_order': ['init', 'layout', 'choose', 'tree', 'lanes', 'force', 'write'],
              'stress_fields': ['type', 'side', 'n', 'm', 'q', 'rounds', 'failed',
                                'forced', 'ops', 'ticks', 'strict_limit'],
              'stress': bench(), 'fast_checks': sparse_checks(indices),
              'fast_fields': ['type', 'side', 'n', 'm', 'rounds', 'timeouts', 'relabels',
                              'credit', 'ops', 'ticks', 'strict_limit'],
              'fast_stress': fast_bench(), 'compact_stress': compact_tests(),
              'compact_fields': ['side', 'n', 'm', 'q', 'frames', 'ops', 'ticks', 'strict_limit'],
              'status': 'PASS'}
    print(json.dumps(result, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()
