"""One-sided recognition by an outgroup order, labelled graph traversal and pin counts.
Uses the shared closure, grouping, scheduling and output routines.
Validation and counters are separate from the RAM cost bound.
"""

from pathlib import Path
from collections import Counter
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_unrooted_linear as u
import verify_onesided_and_obstructions as o
from verify_onesided_and_obstructions import check

log = Counter()


def zero_order(n, cols):
    # Put the extra zero FIRST. This makes it the root in the compact encoding.
    u.ops = 0
    out = u.solve(
        n + 1, tuple((0,) + tuple(int(x == 1) for x in c) for c in cols), (), [0] * 13
    )
    if out is None:
        return None
    parent, _, _, pos = out[0]
    kids = [[] for _ in parent]
    here = [[] for _ in parent]
    for i in range(1, len(parent)):
        kids[parent[i]].append(i)
    for i, v in enumerate(pos[1:]):
        here[v].append(i)
    stack = [pos[0]]
    ans = []
    while stack:
        v = stack.pop()
        ans.extend(here[v])
        stack.extend(kids[v])
    check(len(ans) == n, "DFS row count")
    return ans


def layout(st, runs, rank):
    a = st.a
    _, order = st.shape()
    kids, low = o.sorted_children(st, order, rank)
    # Endpoint events precede equal-rank child arrivals.
    bucket = [[] for _ in range(a.n + 1)]
    children = [[] for _ in range(a.n)]
    for v in order:
        if st.par[v] >= 0:
            children[low[v]].append(st.par[v])
    for j in range(a.m):
        if st.answer[j] is None:
            for l, r in runs[j]:
                bucket[l].append(j)
                bucket[r].append(j)
    cnt = [0] * len(kids)
    ends = [[] for _ in runs]
    for k, q in enumerate(bucket):
        for j in q:
            ends[j].append(cnt[st.owner[j]])
        if k < a.n:
            for h in children[k]:
                cnt[h] += 1
    live = [[] for _ in order]
    for j, b in enumerate(ends):
        if not b:
            continue
        h = st.owner[j]
        row = kids[h]
        d = len(row)
        s = end = 0
        missing = -1
        parts = []
        for i in range(0, len(b), 2):
            l, r = b[i : i + 2]
            if l == r:
                continue
            if l > end:
                missing = end
            s += r - l
            end = r
            parts.append((l, r))
        if end < d:
            missing = end
        check(0 < s <= d, "support projection")
        if s == d:
            st.answer[j] = (h, -1)
        elif s == 1 and (a.side == o.PRE or not a.pins[j]):
            st.answer[j] = (row[parts[0][0]], -1)
        elif s == d - 1 and (a.side == o.POST or not o.pinbit(st, row[missing], j)):
            st.answer[j] = (h, row[missing])
        else:
            live[h].append((j, s, parts))
    return order, kids, live


def first_hits(d, spans):
    # All range writes are first-writer-wins. A union-find skips spent words.
    w = d.bit_length()
    k = (d + w - 1) // w
    par = list(range(k + 1))
    mass = [1] * (k + 1)
    last = par[:]

    def find(j):
        a = j
        while par[a] != a:
            a = par[a]
        while j != a:
            t = par[j]
            par[j] = a
            j = t
        return a

    def erase(j):
        x, y = find(j), find(j + 1)
        if mass[x] < mass[y]:
            x, y = y, x
        par[y] = x
        mass[x] += mass[y]
        last[x] = max(last[x], last[y])

    alive = [(1 << min(w, d - i * w)) - 1 for i in range(k)]
    where = [0] * (1 << w)
    for i in range(w):
        where[1 << i] = i
    stamp = [-1] * d
    for t, runs in enumerate(spans):
        for l, r in runs:
            j = last[find(l // w)]
            while j * w < r:
                x = max(0, l - j * w)
                y = min(w, r - j * w)
                a = alive[j] & ((1 << y) - (1 << x))
                alive[j] ^= a
                while a:
                    z = a & -a
                    a -= z
                    stamp[j * w + where[z]] = t
                if not alive[j]:
                    erase(j)
                j = last[find(j + 1)]
    return stamp


def grow(d, live, connected):
    # Spanning tree labels in discovery order, starting with a largest support.
    reach = [(0, -1)] * d
    adj = [[] for _ in range(d)]

    def edge(a, b, j):
        adj[a].append((b, j))
        adj[b].append((a, j))

    for j, (_, _, parts) in enumerate(live):
        a = parts[0][0]
        for l, r in parts:
            if a != l:
                edge(a, l, j)
            if r > reach[l][0]:
                reach[l] = (r, j)
    end = 0
    for i, (r, j) in enumerate(reach):
        if r > end:
            end = r
            key = j
        if i + 1 < end:
            edge(i, i + 1, key)
    b = max(range(len(live)), key=lambda i: live[i][1])
    seq = [b]
    todo = [live[b][2][0][0]]
    seen = [False] * d
    seen[todo[0]] = True
    while todo:
        v = todo.pop()
        for y, j in adj[v]:
            if not seen[y]:
                seen[y] = True
                todo.append(y)
                seq.append(j)
    mark = first_hits(d, [live[j][2] for j in seq])
    if connected:
        check(min(mark) >= 0, "spanning")
        t = max(mark)
        C = [int(x < t) for x in mark]
        if sum(C) < d - 1:
            log["last covers several"] += 1
            return [
                [1 - i for i in C],
                [1 - x for x in o.indicator(o.Meter(), d, live[seq[t]][2])],
            ]
    else:
        t = len(seq)
        C = [int(x >= 0) for x in mark]
    check(sum(C) == d - 1, "singleton complement")
    j = max(x for x in mark if x < t)
    check(j > 0, "enlargement")
    K = o.indicator(o.Meter(), d, live[seq[j]][2])
    log["last singleton"] += 1
    return [C, [int(not x or k) for x, k in zip(C, K)], [int(x != j) for x in mark]]


def plus(a, x, y):
    c = 0
    z = []
    for i, j in zip(x, y):
        z.append(i ^ j ^ c)
        c = (i & j) | ((i ^ j) & c)
    check(not c, "sum overflow")
    return z


class Index:
    def __init__(self):
        self.old = []
        self.label = []
        self.nxt = 1
        self.count = []
        self.some = []
        self.parent = []
        self.num = []
        self.total = []

    def update(self, st, block, groups):
        a = st.a
        m = a.m
        wide = m >= a.w
        while len(self.num) < len(st.par):
            self.num.append([0] * m)
            self.total.append([0] * m)
        src, dst = o.inheritors(a.z, self.old, block, len(groups))
        parent = [st.par[g[0]] for g in groups]
        lab = [-1] * len(groups)
        moved = [[] for _ in self.label]
        born = [[] for _ in groups]
        for v, c in enumerate(block):
            if c < 0:
                continue
            if v >= len(self.old):
                born[c].append(v)
            elif c != dst[self.old[v]]:
                moved[self.old[v]].append(v)

        def contribute(h, k, anypin, sign):
            for j in range(m):
                if (anypin[j // a.w] >> (j % a.w)) & 1:
                    self.num[h][j] += sign
                    self.total[h][j] += sign * k

        count = [None] * len(groups)
        some = [None] * len(groups)
        touched = 0
        shifted = 0
        for b, k in enumerate(self.label):
            c = dst[b]
            check(c >= 0, "missing successor")
            lab[c] = k
            if moved[b] or born[c] or parent[c] != self.parent[b]:
                touched += 1
                shifted += int(parent[c] != self.parent[b])
                contribute(self.parent[b], k, self.some[b], -1)
            else:
                count[c] = self.count[b]
                some[c] = self.some[b]
        check(shifted <= 2, ("moved parents", shifted, self.old, block, a.cols))
        log["max touched"] = max(log["max touched"], touched)
        log["old groups touched"] += touched
        for c, items in enumerate(groups):
            if some[c] is not None:
                continue
            b = src[c]
            if lab[c] < 0:
                lab[c] = self.nxt
                self.nxt += 1
                new = True
            else:
                new = False
            if wide:
                rows = items if new else born[c]
                count[c] = []
                some[c] = []
                for q in range(a.g):
                    p = o.count_words(a, st.summary, rows, 2 * q + 1)
                    if not new:
                        r = o.count_words(a, st.summary, moved[b], 2 * q + 1)
                        p = plus(a, o.subtract_words(a, self.count[b][q], r), p)
                    count[c].append(p)
                    x = 0
                    for w in p:
                        x |= w
                    some[c].append(x)
                if not new:
                    log["packed removals"] += len(moved[b])
            else:
                v = 0
                for x in items:
                    v |= st.summary[x][1]
                some[c] = [v]
                log["narrow"] += 1
            contribute(parent[c], lab[c], some[c], 1)
        self.parent = parent
        self.some = some
        self.count = count
        self.old = block
        self.label = lab
        self.w = a.w
        self.inv = [-1] * self.nxt
        for c, k in enumerate(lab):
            self.inv[k] = c

    def external(self, c, h, j, groups):
        own = self.some[c][j // self.w] >> (j % self.w) & 1
        a = self.num[h][j] - own
        if a == 0:
            return -1
        if a >= 2:
            return -2
        check(a == 1, "bad component count")
        return self.inv[self.total[h][j] - own * self.label[c]]


def solve(n, cols, side, req=()):
    if n < 2 or not cols:
        return o.solve(n, cols, side, req)
    order = zero_order(n, cols)
    if order is None:
        return None
    rank = [0] * n
    for t, x in enumerate(order):
        rank[x] = t
    z = o.FastMeter()
    a = o.Board(n, cols, side, z)
    runs = o.intervals(a, order)
    check(max(map(len, runs)) <= 2, "two intervals")
    st = o.State(a)
    for q in req:
        if not st.close(q):
            return None
    if not o.compress(st):
        return None
    pins = Index()
    while True:
        log["layouts"] += 1
        order, kids, live = layout(st, runs, rank)
        h = next((x for x in order if live[x]), -1)
        if h < 0:
            return o.serialize(st)
        block, groups, local = o.components(z, kids, live)
        if side == o.POST:
            pins.update(st, block, groups)
        ids = local[h]
        d = len(kids[h])
        if (
            any(s == d - 1 for _, s, _ in live[h])
            or len(ids) >= 3
            or (len(ids) == 2 and min(len(groups[i]) for i in ids) > 1)
        ):
            log["closed pair" if len(ids) >= 3 else "short"] += 1
            masks = o.fast_candidates(st, h, kids[h], live[h], block, groups, ids, pins)
        else:
            masks = grow(d, live[h], len(ids) == 1)
        st = o.schedule(st, [o.expand(st, kids[h], v, order) for v in masks])
        if st is None:
            return None


if __name__ == "__main__":

    def run(n, cols, side, req, want, stats=None):
        ans = solve(n, cols, side, req)
        check((ans is not None) == want, ("decision", n, cols, side, req, want))
        if want:
            check(o.valid(n, cols, req, ans), ("replay", n, cols, side, req, ans))
        stats[int(want)] += 1

    o.run = run
    print(o.topology_checks({i: o.index_directed(i) for i in range(1, 7)}))
    print(dict(log))
