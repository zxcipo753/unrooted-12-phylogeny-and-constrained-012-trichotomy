"""Deterministic branch refinement and independent finite tests. Python 3.9+.

Dense input for solve is column-major, with ordinary 0/1 observations.
The only masks and associative containers occur outside the metered algorithm.
Counters follow the port-array model in Section 3. Every static charge is
also reconstructed from this file's AST on each full verification run.
"""
import ast
import itertools
import json
from pathlib import Path
from random import Random


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


ops = 0


def array(n):
    global ops
    ops += 6 + 4*n
    return [0]*n


def install(B, m, V, c, z, hard, events):
    global ops
    # A vertex V consists of its ports, task list, task count and next required cut.
    ops += 24
    P, C, p, pivot = V
    d = len(P)
    if (z == 0) | (z == d):
        ops += 7
        return V, events
    ops += 18
    if (d-z == 1) | (z == 1) | ((z == 2) & (hard == 0)):
        ops += 4
        if c < m:
            # A hard singleton is one edge even if its opposite has two zeros.
            ops += 20
            color = int(d-z == 1)
            events = (c, -1, P, color, events)
        ops += 7
        return V, events
    ops += 2
    if hard:
        ops += 2
        pivot = c
    ops += 25
    return (P, (c, z, hard, C), p+1, pivot), events


def close_trial(B, m, V, choice, end, events, fuel, stats):
    global ops
    # Only writes fresh ports. Status 0, 1, 2 means conflict, success, budget stop.
    ops += 18
    stack = (V, None)
    ready = None
    stats[0] = stats[0]+1
    while stack is not None:
        ops += 36
        node, stack = stack
        P, C, p, forced = node
        d = len(P)
        if (forced < 0) & (choice is None):
            ops += 6
            ready = (node, ready)
        else:
            ops += 8
            if fuel < d+p+1:
                ops += 11
                return 2, None, 0, None
            ops += 12
            fuel = fuel-d-p-1
            if choice is None:
                ops += 17
                pair, a, b = 0, forced, -1
            else:
                ops += 12
                pair, a, b = choice
                choice = None
            ops += 14
            flags = array(d)
            count = 0
            for i in range(d):
                ops += 13
                x = P[i]
                if pair:
                    ops += 8
                    take = (x == a) | (x == b)
                else:
                    ops += 14
                    take = (B[a][x] == 0) & (x != b)
                ops += 9
                flags[i] = take
                count = count+take
            ops += 15
            t = min(count, d-count)
            if fuel < t*p:
                ops += 11
                return 2, None, 0, None
            ops += 42
            fuel = fuel-t*p
            stats[1] = stats[1]+1
            stats[2] = stats[2]+t*p
            if (t < 2) | (end+1 >= len(B[0])):
                ops += 11
                return 0, None, 0, None
            ops += 27
            small = array(t+1)
            large = array(d-t+1)
            i1 = 0
            i2 = 0
            for i in range(d):
                ops += 15
                if flags[i] == (count == t):
                    ops += 12
                    small[i1] = P[i]
                    i1 = i1+1
                else:
                    ops += 12
                    large[i2] = P[i]
                    i2 = i2+1
            ops += 38
            small[t] = end
            large[d-t] = end+1
            left = (small, None, 0, -1)
            right = (large, None, 0, -1)
            while C is not None:
                ops += 32
                c, z, hard, C = C
                row = B[c]
                u = 0
                for i in range(t):
                    ops += 18
                    u = u+(row[small[i]] == 0)
                ops += 28
                v = z-u
                lm = (u > 0) & (u < t)
                rm = (v > 0) & (v < d-t)
                if lm & rm:
                    ops += 2
                    if hard:
                        ops += 11
                        return 0, None, 0, None
                    ops += 66
                    stats[3] = stats[3]+1
                    row[end] = 1
                    row[end+1] = 1
                    left, events = install(B, m, left, c, u, 1, events)
                    right, events = install(B, m, right, c, v, 1, events)
                else:
                    ops += 2
                    if lm:
                        ops += 34
                        row[end] = int(v == 0)
                        left, events = install(B, m, left, c, u+(v > 0), hard, events)
                    else:
                        ops += 2
                        if rm:
                            ops += 36
                            row[end+1] = int(u == 0)
                            right, events = install(B, m, right, c, v+(u > 0), hard, events)
                        else:
                            ops += 4
                            if c < m:
                                ops += 12
                                events = (c, end, None, 0, events)
            ops += 18
            end = end+2
            stack = (left, (right, stack))
    ops += 15
    return 1, ready, end, events


def seed_system(n, data, req):
    global ops
    # Input columns use the observed bits. Each prescription is a 0/1 side vector.
    ops += 35
    m = len(data)
    cap = min(n, len(req))
    B = array(m+cap+min(n, 2*m+1)+1)
    for i in range(len(B)):
        ops += 16
        B[i] = array(3*n)
    ops += 14
    P = array(n)
    for j in range(n):
        ops += 11
        P[j] = j
    ops += 22
    V = (P, None, 0, -1)
    events = None
    for c in range(m):
        ops += 15
        z = 0
        for x in range(n):
            ops += 32
            B[c][x] = data[c][x]
            z = z+(data[c][x] == 0)
        ops += 24
        V, events = install(B, m, V, c, z, 0, events)
    ops += 13
    trie = array(3)
    distinct = 0
    for Q in req:
        ops += 15
        z = 0
        for x in range(n):
            ops += 13
            z = z+Q[x]
        ops += 11
        if min(z, n-z) >= 2:
            ops += 9
            branch = trie
            for x in range(n):
                ops += 24
                bit = int(Q[x] != Q[0])
                if branch[bit] == 0:
                    ops += 8
                    branch[bit] = array(3)
                ops += 5
                branch = branch[bit]
            ops += 9
            if branch[2] == 0:
                ops += 10
                distinct = distinct+1
                if distinct > n-3:
                    ops += 3
                    return None
                ops += 18
                branch[2] = 1
                c = m+distinct-1
                for x in range(n):
                    ops += 19
                    B[c][x] = 1-Q[x]
                ops += 24
                V, events = install(B, m, V, c, z, 1, events)
    ops += 15
    return B, V, events, m+cap


def compress(B, m, V, end, final, events):
    global ops
    # Stable binary radix passes over ports by their live column profiles.
    ops += 20
    P, C, p, unused = V
    d = len(P)
    if p == 0:
        ops += 15
        return (None, end, (P, final), events)
    ops += 2
    T = C
    while T is not None:
        ops += 31
        c, z, hard, T = T
        nxt = array(d)
        j = 0
        k = z
        for x in P:
            ops += 16
            if B[c][x] == 0:
                ops += 9
                nxt[j] = x
                j = j+1
            else:
                ops += 9
                nxt[k] = x
                k = k+1
        ops += 4
        P = nxt
    ops += 21
    cut = array(d+1)
    groups = 1
    for i in range(1, d):
        ops += 10
        same = True
        T = C
        while T is not None:
            ops += 44
            c, z, hard, T = T
            same = same & (B[c][P[i]] == B[c][P[i-1]])
        ops += 7
        if not same:
            ops += 9
            cut[groups] = i
            groups = groups+1
    ops += 15
    cut[groups] = d
    if groups > 2*p+1:
        ops += 3
        return None
    ops += 4
    if groups == 2:
        ops += 14
        q = cut[1]
        if min(q, d-q) == 1:
            ops += 9
            a = P[0]
            if q > 1:
                ops += 7
                a = P[d-1]
            ops += 6
            final = (P, final)
        else:
            ops += 25
            a = end
            left = array(q+1)
            right = array(d-q+1)
            for i in range(q):
                ops += 14
                left[i] = P[i]
            ops += 10
            for i in range(q, d):
                ops += 16
                right[i-q] = P[i]
            ops += 30
            left[q] = end
            right[d-q] = end+1
            end = end+2
            final = (left, (right, final))
        while C is not None:
            ops += 30
            c, z, hard, C = C
            events = (c, a, None, 0, events)
        ops += 15
        return None, end, final, events
    ops += 12
    center = array(groups)
    for i in range(groups):
        ops += 24
        lo = cut[i]
        size = cut[i+1]-lo
        if size == 1:
            ops += 8
            center[i] = P[lo]
        else:
            ops += 14
            side = array(size+1)
            for j in range(size):
                ops += 16
                side[j] = P[lo+j]
            ops += 22
            side[size] = end
            final = (side, final)
            center[i] = end+1
            T = C
            while T is not None:
                ops += 37
                c, z, hard, T = T
                B[c][end+1] = B[c][P[lo]]
            ops += 8
            end = end+2
    ops += 13
    U = (center, None, 0, -1)
    while C is not None:
        ops += 24
        c, z, hard, C = C
        u = 0
        for x in center:
            ops += 18
            u = u+(B[c][x] == 0)
        ops += 24
        U, events = install(B, m, U, c, u, 0, events)
    ops += 15
    return U, end, final, events


def prepare(B, V, base, stats):
    global ops
    # The scratch arrays below use node-local task indices, including for a large m.
    ops += 50
    P, C, p, unused = V
    d = len(P)
    ids = array(p)
    num = array(p)
    hit = array(p)
    link = array(d)
    T = C
    a = d
    first = -1
    for i in range(p):
        ops += 33
        c, z, hard, T = T
        ids[i] = c
        num[i] = z
        if z < a:
            ops += 4
            first = c
            a = z
    ops += 6
    for x in P:
        ops += 22
        if (B[first][x] == 0) == (a <= d-a):
            ops += 7
            for i in range(p):
                ops += 27
                hit[i] = hit[i]+(B[ids[i]][x] == 0)
            ops += 4
            done = 0
    ops += 8
    if a > d-a:
        ops += 7
        for i in range(p):
            ops += 19
            hit[i] = num[i]-hit[i]
        ops += 4
        done = 0
    ops += 16
    cur = first
    k = 0
    L = 0
    stats[4] = stats[4]+1
    while True:
        ops += 24
        L = max(L, min(a-2, d-a-1))
        j = -1
        if a > 3:
            ops += 7
            for i in range(p):
                ops += 36
                f = hit[i]
                g = num[i]-f
                if (0 < f) & (f < a) & (0 < g) & (g < d-a):
                    ops += 2
                    j = i
            ops += 4
            done = 0
        ops += 10
        link[k] = -1
        if j < 0:
            ops += 22
            return (P, C, p+k, -1), first, link, L
        ops += 15
        link[k] = ids[j]
        if hit[j] < 3:
            ops += 22
            return (P, C, p+k, -1), first, link, L
        ops += 18
        w = ids[j]
        new = base+k
        size = hit[j]
        for x in P:
            ops += 49
            B[new][x] = max(B[cur][x], B[w][x])
            if (B[cur][x] == 0) & (B[w][x] == 1):
                ops += 7
                for i in range(p):
                    ops += 27
                    hit[i] = hit[i]-(B[ids[i]][x] == 0)
                ops += 4
                done = 0
        ops += 30
        cur = new
        a = size
        k = k+1
        C = (cur, size, 0, C)
        stats[5] = stats[5]+1


def candidates(B, V, first, base, link, stats):
    global ops
    ops += 22
    P, C, p, unused = V
    h = -1
    a = -1
    cur = -1
    while C is not None:
        ops += 26
        c, z, hard, C = C
        if (c >= base) | (c == first):
            ops += 13
            i = max(0, c-base+1)
            if i > h:
                ops += 6
                cur = c
                a = z
                h = i
    ops += 8
    if h < 0:
        ops += 3
        return None
    ops += 9
    common = array(3)
    if a == 3:
        ops += 6
        i = 0
        for x in P:
            ops += 16
            if B[cur][x] == 0:
                ops += 9
                common[i] = x
                i = i+1
        ops += 49
        x, y, z = common
        stats[6] = stats[6]+1
        return ((1, x, y), (1, x, z), (1, y, z))
    ops += 9
    w = link[h]
    if w < 0:
        ops += 22
        stats[7] = stats[7]+1
        return ((0, cur, -1),)
    ops += 6
    i = 0
    for x in P:
        ops += 26
        if (B[cur][x] == 0) & (B[w][x] == 0):
            ops += 9
            common[i] = x
            i = i+1
    ops += 16
    x, y, z = common
    if i == 1:
        ops += 29
        stats[8] = stats[8]+1
        return ((0, cur, x), (0, w, x))
    ops += 4
    if i == 2:
        ops += 37
        stats[9] = stats[9]+1
        return ((1, x, y), (0, cur, x), (0, cur, y))
    ops += 3
    return None


def race(B, m, V, choices, end, events, stats):
    global ops
    # Geometric budgets, no state copied between attempts.
    ops += 4
    if choices is None:
        ops += 3
        return None
    ops += 13
    fuel = len(V[0])+V[2]+1
    while True:
        ops += 9
        exhausted = True
        for choice in choices:
            ops += 40
            ok, leaves, newend, ev = close_trial(B, m, V, choice, end, events, fuel, stats)
            if ok == 1:
                ops += 9
                return leaves, newend, ev
            ops += 4
            if ok == 2:
                ops += 12
                exhausted = False
                stats[10] = stats[10]+1
            else:
                ops += 10
                stats[11] = stats[11]+1
        ops += 4
        if exhausted:
            ops += 3
            return None
        ops += 4
        fuel = 2*fuel


def originals(V, base):
    global ops
    ops += 17
    P, C, p, unused = V
    T = None
    r = 0
    while C is not None:
        ops += 22
        c, z, hard, C = C
        if c < base:
            ops += 14
            T = (c, z, hard, T)
            r = r+1
    ops += 16
    return P, T, r, -1


def refine(B, m, root, base, end, final, events, stats):
    global ops
    ops += 6
    todo = (root, None)
    while todo is not None:
        ops += 19
        V, todo = todo
        if V[2] == 0:
            ops += 9
            final = (V[0], final)
        else:
            ops += 28
            d = len(V[0])
            V, first, link, L = prepare(B, V, base, stats)
            while V is not None:
                ops += 41
                guesses = candidates(B, V, first, base, link, stats)
                result = race(B, m, V, guesses, end, events, stats)
                if result is None:
                    ops += 3
                    return None
                ops += 12
                children, end, events = result
                V = None
                while children is not None:
                    ops += 22
                    child, children = children
                    if d-len(child[0]) < L:
                        ops += 12
                        V = child
                        stats[12] = stats[12]+1
                    else:
                        ops += 11
                        todo = (originals(child, base), todo)
                ops += 6
                done = 0
            ops += 6
            done = 0
    ops += 13
    return end, final, events


def edge_of(n, x):
    global ops
    ops += 4
    if x < n:
        ops += 3
        return x
    ops += 9
    return n+(x-n)//2


def emit(n, m, data, left, right, events):
    global ops
    # Build the full edge flip lists and then contract every unused edge.
    ops += 8
    e = len(left)
    changes = array(e)
    while events is not None:
        ops += 25
        c, port, P, color, events = events
        if port >= 0:
            ops += 19
            a = edge_of(n, port)
            changes[a] = (c, changes[a])
        else:
            ops += 4
            for x in P:
                ops += 16
                if data[c][x] == color:
                    ops += 19
                    a = edge_of(n, x)
                    changes[a] = (c, changes[a])
            ops += 4
            done = 0
    ops += 20
    k = 1
    adj = array(e+1)
    for i in range(e):
        ops += 51
        u = left[i]
        v = right[i]
        adj[u] = (v, i, adj[u])
        adj[v] = (u, i, adj[v])
        if changes[i] != 0:
            ops += 4
            k = k+1
    ops += 32
    parent = array(k)
    flips = array(k)
    parent[0] = -1
    positions = array(n)
    root = array(m)
    if n > 0:
        ops += 7
        for i in range(m):
            ops += 17
            root[i] = data[i][0]
        ops += 4
        done = 0
    ops += 13
    stack = (0, -1, 0, None)
    used = 1
    while stack is not None:
        ops += 22
        a, prev, rep, stack = stack
        if a < n:
            ops += 5
            positions[a] = rep
        ops += 5
        T = adj[a]
        while T != 0:
            ops += 19
            b, i, T = T
            if b != prev:
                ops += 9
                pos = rep
                if changes[i] != 0:
                    ops += 19
                    parent[used] = rep
                    flips[used] = changes[i]
                    pos = used
                    used = used+1
                ops += 10
                stack = (b, a, pos, stack)
        ops += 6
        done = 0
    ops += 25
    return (parent, flips, root, positions), (left, right, changes)


def solve(n, data, req, stats):
    global ops
    ops += 7
    m = len(data)
    if n < 2:
        ops += 16
        return emit(n, m, data, (), (), None)
    ops += 4
    if n == 2:
        ops += 9
        events = None
        for c in range(m):
            ops += 22
            if data[c][0] != data[c][1]:
                ops += 12
                events = (c, 0, None, 0, events)
        ops += 22
        return emit(n, m, data, (0,), (1,), events)
    ops += 13
    start = seed_system(n, data, req)
    if start is None:
        ops += 3
        return None
    ops += 55
    B, root, events, base = start
    ok, regions, end, events = close_trial(B, m, root, None, n, events, 100*(n+1)*(base+1), stats)
    if ok != 1:
        ops += 3
        return None
    ops += 2
    final = None
    while regions is not None:
        ops += 31
        region, regions = regions
        result = compress(B, m, region, end, final, events)
        if result is None:
            ops += 3
            return None
        ops += 17
        V, end, final, events = result
        if V is not None:
            ops += 23
            outcome = refine(B, m, V, base, end, final, events, stats)
            if outcome is None:
                ops += 3
                return None
            ops += 10
            end, final, events = outcome
    ops += 29
    e = n+(end-n)//2
    left = array(e)
    right = array(e)
    for i in range(n):
        ops += 11
        left[i] = i
    ops += 4
    v = n
    while final is not None:
        ops += 16
        P, final = final
        for x in P:
            ops += 25
            a = edge_of(n, x)
            if (x < n) | ((x-n) % 2 == 1):
                ops += 5
                right[a] = v
            else:
                ops += 5
                left[a] = v
        ops += 6
        v = v+1
    ops += 20
    return emit(n, m, B, left, right, events)


def materialize(compact):
    global ops
    ops += 37
    parent, flips, root, positions = compact
    k = len(parent)
    m = len(root)
    labels = array(k)
    labels[0] = root
    for i in range(1, k):
        ops += 26
        row = array(m)
        prev = labels[parent[i]]
        for j in range(m):
            ops += 14
            row[j] = prev[j]
        ops += 7
        T = flips[i]
        while T != 0:
            ops += 22
            c, T = T
            row[c] = 1-row[c]
        ops += 9
        labels[i] = row
    ops += 5
    return labels


def radix(items, n, index):
    global ops
    ops += 15
    pos = array(n)
    out = array(len(items))
    for a in items:
        ops += 21
        i = a[index]
        pos[i] = pos[i]+1
    ops += 11
    s = 0
    for i in range(n):
        ops += 20
        temp = pos[i]
        pos[i] = s
        s = s+temp
    ops += 6
    for a in items:
        ops += 29
        i = a[index]
        out[pos[i]] = a
        pos[i] = pos[i]+1
    ops += 5
    return out


def triple_graph(n, triples):
    global ops
    ops += 15
    r = len(triples)
    canon = array(r)
    for i in range(r):
        ops += 23
        a, b, c = triples[i]
        if a > b:
            ops += 11
            a, b = b, a
        ops += 4
        if b > c:
            ops += 11
            b, c = c, b
        ops += 4
        if a > b:
            ops += 11
            a, b = b, a
        ops += 11
        canon[i] = (a, b, c)
    ops += 9
    for f in range(3):
        ops += 15
        canon = radix(canon, n, f)
    ops += 30
    k = 0
    u, v, w = -1, -1, -1
    for i in range(r):
        ops += 31
        a, b, c = canon[i]
        if (a != u) | (b != v) | (c != w):
            ops += 31
            canon[k] = (a, b, c)
            k = k+1
            u, v, w = a, b, c
    ops += 21
    adj = array(k)
    pairs = array(3*k)
    for i in range(k):
        ops += 68
        a, b, c = canon[i]
        pairs[3*i] = (a, b, i, c)
        pairs[3*i+1] = (a, c, i, b)
        pairs[3*i+2] = (b, c, i, a)
    ops += 47
    pairs = radix(radix(pairs, n, 1), n, 0)
    u, v, src, other = -1, -1, -1, -1
    for record in pairs:
        ops += 27
        a, b, i, c = record
        if (a == u) & (b == v):
            ops += 36
            adj[i] = (src, a, b, other, adj[i])
            adj[src] = (i, a, b, c, adj[src])
        else:
            ops += 13
            u, v, src, other = record
    ops += 9
    return canon, adj


def orient_graph(graph, blocked):
    global ops
    # parent[v] is the tail of the edge assigned to v, or -1 if none.
    ops += 15
    N = len(graph)
    parent = array(N)
    for i in range(N):
        ops += 12
        parent[i] = -2
    ops += 9
    for i in range(N):
        ops += 14
        if parent[i] == -2:
            ops += 19
            parent[i] = -1
            stack = (i, 0)
            r = i
            tail = -1
            surplus = 0
            while stack != 0:
                ops += 17
                a, stack = stack
                if blocked[a]:
                    ops += 6
                    surplus = surplus+1
                    r = a
                ops += 5
                L = graph[a]
                while L != 0:
                    ops += 20
                    b, L = L
                    if parent[b] == -2:
                        ops += 11
                        parent[b] = a
                        stack = (b, stack)
                    else:
                        ops += 18
                        if (a < b) & (parent[b] != a) & (parent[a] != b):
                            ops += 8
                            surplus = surplus+1
                            r = a
                            tail = b
                ops += 6
                done = 0
            ops += 8
            if surplus > 1:
                ops += 3
                return None
            while r >= 0:
                ops += 19
                old = parent[r]
                parent[r] = tail
                tail = r
                r = old
            ops += 6
            done = 0
    ops += 5
    return parent


def sparse_pairing(n, triples):
    global ops
    # Output zero for unmatched, partner index plus one otherwise.
    ops += 66
    canon, G = triple_graph(n, triples)
    k = len(G)
    touched = array(n)
    seen = array(k)
    skip = array(k)
    mate = array(n)
    free = array(n)
    graph = array(n+k)
    blocked = array(n+k)
    choices = array(k)
    for start in range(k):
        ops += 13
        if seen[start] == 0:
            ops += 15
            seen[start] = 1
            stack = (start, 0)
            order = 0
            verts = 0
            while stack != 0:
                ops += 25
                i, stack = stack
                order = (i, order)
                for x in canon[i]:
                    ops += 15
                    if touched[x] != start+1:
                        ops += 18
                        touched[x] = start+1
                        verts = (x, verts)
                        free[x] = 0
                ops += 7
                L = G[i]
                while L != 0:
                    ops += 28
                    j, a, b, other, L = L
                    if seen[j] == 0:
                        ops += 11
                        seen[j] = 1
                        stack = (j, stack)
                ops += 6
                done = 0
            ops += 15
            options = 0
            fixed = 0
            for initial in canon[start]:
                ops += 8
                T = order
                while T != 0:
                    ops += 18
                    i, T = T
                    skip[i] = -1
                ops += 19
                skip[start] = initial
                stack = (start, 0)
                pairs = 0
                legal = True
                while stack != 0:
                    ops += 34
                    i, stack = stack
                    s = skip[i]
                    a, b, c = canon[i]
                    if s == a:
                        ops += 2
                        a = c
                    ops += 4
                    if s == b:
                        ops += 2
                        b = c
                    ops += 32
                    if ((mate[a] != 0) & (mate[a] != b+1)) | ((mate[b] != 0) & (mate[b] != a+1)):
                        ops += 2
                        legal = False
                    ops += 27
                    mate[a] = b+1
                    mate[b] = a+1
                    pairs = (a, b, pairs)
                    L = G[i]
                    while L != 0:
                        ops += 29
                        j, a, b, other, L = L
                        if skip[j] == -1:
                            ops += 6
                            dest = other
                            if s == a:
                                ops += 2
                                dest = b
                            ops += 4
                            if s == b:
                                ops += 2
                                dest = a
                            ops += 11
                            skip[j] = dest
                            stack = (j, stack)
                    ops += 6
                    done = 0
                ops += 11
                unused = 0
                last = -1
                R = verts
                while R != 0:
                    ops += 19
                    x, R = R
                    if mate[x] == 0:
                        ops += 8
                        last = x
                        unused = unused+1
                        if legal:
                            ops += 5
                            free[x] = 1
                    ops += 5
                    mate[x] = 0
                ops += 6
                if legal:
                    ops += 12
                    options = (last, pairs, options)
                    if unused >= 2:
                        ops += 2
                        fixed = pairs
            ops += 6
            if options == 0:
                ops += 3
                return None
            ops += 8
            group = n+start
            if fixed != 0:
                ops += 14
                choices[start] = (-1, fixed, 0)
                R = verts
                while R != 0:
                    ops += 17
                    x, R = R
                    free[x] = 1
                ops += 6
                T = fixed
                while T != 0:
                    ops += 25
                    a, b, T = T
                    free[a] = 0
                    free[b] = 0
                ops += 6
                done = 0
            else:
                ops += 5
                choices[start] = options
            ops += 2
            R = verts
            while R != 0:
                ops += 19
                x, R = R
                if free[x] == 0:
                    ops += 5
                    if blocked[x]:
                        ops += 3
                        return None
                    ops += 5
                    blocked[x] = 1
                else:
                    ops += 4
                    if fixed == 0:
                        ops += 24
                        graph[x] = (group, graph[x])
                        graph[group] = (x, graph[group])
            ops += 6
            done = 0
    ops += 13
    orient = orient_graph(graph, blocked)
    if orient is None:
        ops += 3
        return None
    ops += 7
    for i in range(k):
        ops += 15
        options = choices[i]
        if options != 0:
            ops += 12
            target = orient[n+i]
            pairs = options[1]
            while options != 0:
                ops += 19
                x, T, options = options
                if x == target:
                    ops += 2
                    pairs = T
            ops += 4
            while pairs != 0:
                ops += 29
                a, b, pairs = pairs
                mate[a] = b+1
                mate[b] = a+1
            ops += 6
            done = 0
    ops += 5
    return mate


def paired_tree(n, triples, mate):
    global ops
    # Dense labels are optional. Supply emit only the bits of row zero.
    ops += 7
    m = len(triples)
    if n < 2:
        ops += 16
        return emit(n, m, (), (), (), None)
    ops += 4
    if n == 2:
        ops += 20
        return emit(n, m, (), (0,), (1,), None)
    ops += 19
    tops = array(n)
    stems = array(n)
    k = 0
    for i in range(n):
        ops += 11
        tops[i] = n
    ops += 9
    for i in range(n):
        ops += 21
        j = mate[i]-1
        if (i < j) & (n > 3):
            ops += 8
            if (n == 4) & (k == 1):
                ops += 10
                stems[i] = n
                stems[j] = n
            else:
                ops += 40
                tops[i] = n+1+k
                tops[j] = n+1+k
                stems[i] = n+2*k
                stems[j] = n+2*k
                k = k+1
    ops += 23
    L = array(n+k)
    R = array(n+k)
    for i in range(n):
        ops += 19
        L[i] = i
        R[i] = tops[i]
    ops += 9
    for i in range(k):
        ops += 24
        L[n+i] = n
        R[n+i] = n+1+i
    ops += 16
    events = None
    rootbits = array(m)
    for c in range(m):
        ops += 41
        a, b, x = triples[c]
        rootbits[c] = (int((a != 0) & (b != 0) & (x != 0)),)
        if n > 3:
            ops += 9
            if mate[a] == x+1:
                ops += 2
                x = b
            else:
                ops += 9
                if mate[b] == x+1:
                    ops += 4
                    x = a
                    a = b
            ops += 25
            events = (c, x, None, 0, (c, stems[a], None, 0, events))
    ops += 18
    return emit(n, m, rootbits, L, R, events)


# The meter itself is outside the algorithm. No Python bytecode assumptions.
def expression_cost(t):
    if isinstance(t, (ast.Constant, ast.Name)):
        return 1
    if isinstance(t, ast.UnaryOp):
        return 1 + expression_cost(t.operand)
    if isinstance(t, ast.BinOp):
        check(isinstance(t.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod,
                               ast.BitAnd, ast.BitOr)), "RAM operator")
        return 1 + expression_cost(t.left) + expression_cost(t.right)
    if isinstance(t, ast.Compare):
        check(len(t.ops) == 1, "no short circuit")
        return 1 + expression_cost(t.left) + expression_cost(t.comparators[0])
    if isinstance(t, ast.Tuple):
        return 1 + len(t.elts) + sum(map(expression_cost, t.elts))
    if isinstance(t, ast.Subscript):
        k = t.slice
        if isinstance(k, ast.Index):
            k = k.value
        return 2 + expression_cost(t.value) + expression_cost(k)
    if isinstance(t, ast.Call):
        check(isinstance(t.func, ast.Name) and not t.keywords, "RAM calls")
        name = t.func.id
        if name in ("min", "max"):
            extra = 2
        elif name in ("len", "int"):
            extra = 1
        elif name == "range":
            extra = 3
        else:
            check(name in CORE or name == "array", ("RAM call", name))
            extra = 2 + len(t.args)
        return extra + sum(map(expression_cost, t.args))
    raise RuntimeError(("RAM expression", ast.dump(t)))


def target_cost(t):
    if isinstance(t, ast.Tuple):
        return 2*len(t.elts) + sum(map(target_cost, t.elts))
    check(isinstance(t, (ast.Name, ast.Subscript)), "RAM write")
    return expression_cost(t)


def charge(node):
    # Cost before a statement, per entry to its body, and on normal exhaustion.
    if isinstance(node, ast.Assign):
        check(len(node.targets) == 1, "one target")
        return expression_cost(node.value) + target_cost(node.targets[0]), 0, 0
    if isinstance(node, ast.Return):
        return 2 + expression_cost(node.value), 0, 0
    if isinstance(node, ast.If):
        return 1 + expression_cost(node.test), 0, 0
    if isinstance(node, ast.For):
        return 3 + expression_cost(node.iter), 5 + target_cost(node.target), 2
    if isinstance(node, ast.While):
        cost = 1 + expression_cost(node.test)
        return 0, cost+1, (0 if isinstance(node.test, ast.Constant) else cost)
    raise RuntimeError(("RAM statement", ast.dump(node)))


def meter_plan(block, first, plan):
    # One addition per straight-line block. Charge a final failed test only
    # on normal fall-through. There is no break or continue in the solver.
    running = first
    line = 0
    for s in block:
        if isinstance(s, (ast.Global, ast.AugAssign)):
            continue
        if not line:
            line = s.lineno
        before, body, after = charge(s)
        running += before
        if isinstance(s, (ast.While, ast.For, ast.If, ast.Return)):
            if running:
                plan[line] = running
            line = 0
            running = after
            if not isinstance(s, ast.Return):
                meter_plan(s.body, body, plan)
                meter_plan(s.orelse, 0, plan)
    if running and line:
        plan[line] = running
    check(not running or line, "unterminated metered block")


CORE = ("install", "close_trial", "seed_system", "compress", "prepare", "candidates",
        "race", "originals", "refine", "edge_of", "emit", "solve", "materialize",
        "radix", "triple_graph", "orient_graph", "sparse_pairing", "paired_tree")


def audit_meter(tree):
    expected = {}
    actual = {}
    functions = {s.name: s for s in tree.body if isinstance(s, ast.FunctionDef)}
    for name in CORE:
        fun = functions[name]
        meter_plan(fun.body, 0, expected)
        for a in ast.walk(fun):
            if isinstance(a, ast.AugAssign):
                check(isinstance(a.target, ast.Name) and a.target.id == "ops"
                      and isinstance(a.op, ast.Add) and isinstance(a.value, ast.Constant)
                      and type(a.value.value) is int, "charge syntax")
                actual[a.lineno+1] = a.value.value
    check(expected == actual, ("charge mismatch", set(expected.items()) ^ set(actual.items())))
    allocator = functions["array"]
    canonical = ast.parse("def array(n):\n global ops\n ops += 6+4*n\n return [0]*n").body[0]
    check(ast.dump(allocator) == ast.dump(canonical), "allocator syntax")
    return len(expected)


# Independent finite oracles below may use masks, sets and dictionaries.
def size(a):
    return bin(a).count("1")


def ast_report():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    nodes = list(ast.walk(tree))
    banned = {"eval", "exec", "compile", "__import__"}
    counts = [sum(isinstance(t, ast.Call) and
                  (getattr(t.func, "id", "") in banned or getattr(t.func, "attr", "") in banned)
                  for t in nodes)]
    counts += [sum(isinstance(t, cls) for t in nodes)
               for cls in (ast.Pass, ast.Assert, ast.ExceptHandler)]
    numerical = [sum(isinstance(t, ast.Constant) and type(t.value) is float for t in nodes),
                 sum(isinstance(t, ast.Call) and
                     (getattr(t.func, "id", "") == "float" or getattr(t.func, "attr", "") == "float")
                     for t in nodes), sum(isinstance(t, ast.Div) for t in nodes)]
    check(counts == [0]*4 and numerical == [0]*3, "AST restrictions")
    return counts, numerical, audit_meter(tree)


def topologies(n):
    if n <= 1:
        yield ()
    elif n == 2:
        yield ((0, 1),)
    else:
        w = 2*n-3
        for smaller in topologies(n-1):
            fixed = tuple((a+(a >= n-1), b+(b >= n-1)) for a, b in smaller)
            for k, (a, b) in enumerate(fixed):
                yield fixed[:k] + fixed[k+1:] + ((a, w), (b, w), (n-1, w))


def graph(v, edges):
    if v < 1 or len(edges) != v-1:
        return None
    adj = [set() for _ in range(v)]
    for a, b in edges:
        if (type(a) is not int or type(b) is not int or min(a, b) < 0 or
                max(a, b) >= v or a == b or a in adj[b]):
            return None
        adj[a].add(b)
        adj[b].add(a)
    seen = {0}
    stack = [0]
    while stack:
        a = stack.pop()
        for b in adj[a] - seen:
            stack.append(b)
            seen.add(b)
    if len(seen) != v:
        return None
    return adj


def cuts(n, adj):
    # Postorder, independent of the solver's port numbering.
    u = (1 << n)-1
    sets = {0, u}
    sub = [(1 << i) if i < n else 0 for i in range(len(adj))]
    order = [(0, -1)]
    for a, b in order:
        order.extend((x, a) for x in adj[a] if x != b)
    for a, b in reversed(order[1:]):
        sets.update((sub[a], u ^ sub[a]))
        sub[b] |= sub[a]
    return sets


def raw_patterns(n, edges):
    # Forest component counts, enumerating all internal and leaf states.
    v = len(edges)+1
    ok = set()
    masks = [(1 << x) | (1 << y) for x, y in edges]
    for z in range(1 << v):
        c0 = size(z)
        c1 = v-c0
        for edge in masks:
            s = edge & z
            if s == 0:
                c1 -= 1
            if s == edge:
                c0 -= 1
        if c0 <= 2 and c1 <= 1:
            ok.add(z & ((1 << n)-1))
    return ok


def crosses(u, a, b):
    return bool((a & b) and (a & ~b) and (b & ~a) and (u & ~(a | b)))


def topology_index(n):
    u = (1 << n)-1
    valid = [0]*(u+1)
    side = [0]*(u+1)
    count = 0
    for edges in topologies(n):
        accepted = raw_patterns(n, edges)
        sides = cuts(n, graph(len(edges)+1, edges))
        unions = {x | y for x in sides for y in sides if (x & y) == 0}
        check(accepted == unions, ("union characterization", n, edges))
        for a in sides:
            side[a] |= 1 << count
        for a in accepted:
            valid[a] |= 1 << count
        count += 1
    check(count == (1, 1, 1, 1, 3, 15, 105, 945)[n], ("topologies", n))
    cases = [0, 0, 0]
    for a in range(u+1):
        if size(a) == 3 and n >= 5:
            allow = 0
            for x in range(n):
                if a & (1 << x):
                    allow |= side[a ^ (1 << x)]
            check((valid[a] & ~allow) == 0, ("triple alternatives", n, a))
        for b in range(u+1):
            if size(a) < 3 or size(b) < 3 or not crosses(u, a, b):
                continue
            t = valid[a] & valid[b]
            e = a & b
            check((t & ~valid[e]) == 0, ("derived column", n, a, b))
            choices = valid[0]
            if size(e) == 1:
                choices = side[a ^ e] | side[b ^ e]
            if size(e) == 2:
                x = e & -e
                choices = side[e] | side[a ^ x] | side[a ^ e ^ x]
            check((t & ~choices) == 0, ("alternatives", n, a, b))
            cases[min(3, size(e))-1] += size(t)
    return valid, side, cases


def intersect(index, seq):
    mask = index[0]
    for x in seq:
        mask &= index[x]
    return mask


def forced_system(u, zeros, req):
    here = []
    todo = list(req)
    while todo:
        a = todo.pop()
        if a == 0 or a == u or a in here or u ^ a in here:
            continue
        if any(crosses(u, a, b) for b in here):
            return None
        here.append(a)
        for z in zeros:
            if crosses(u, a, z):
                todo.extend((a & z, z & ~a))
    return here


def saturated(u, zeros, req, H):
    both = {0, u} | set(H) | {u ^ a for a in H}
    return (all(0 <= a <= u for a in H) and set(req) <= both and
            not any(crosses(u, a, b) for a, b in itertools.combinations(H, 2)) and
            all((z & a) in both and (z & ~a) in both
                for z in zeros for a in H if crosses(u, a, z)))


def flood(n, data, edges, rows, labels):
    adj = graph(len(labels), edges)
    if adj is None or len(rows) != n or any(
            len(v) != len(data) or any(b not in (0, 1) for b in v) for v in labels):
        return False
    for x, pos in enumerate(rows):
        if type(pos) is not int or not 0 <= pos < len(labels):
            return False
        if any(col[x] != labels[pos][c] for c, col in enumerate(data)):
            return False
    for c in range(len(data)):
        left = set(range(len(labels)))
        count = [0, 0]
        while left:
            start = left.pop()
            val = labels[start][c]
            count[val] += 1
            if count[0] > 2 or count[1] > 1:
                return False
            stack = [start]
            while stack:
                v = stack.pop()
                for x in adj[v]:
                    if x in left and labels[x][c] == val:
                        left.remove(x)
                        stack.append(x)
    return True


def flip_list(t, m):
    a = []
    while t != 0:
        if type(t) is not tuple or len(t) != 2:
            return None
        j, t = t
        if type(j) is not int or not 0 <= j < m or j in a:
            return None
        a.append(j)
    return a


def validate(n, data, q, ans, labels):
    (parent, flips, root, rows), (L, R, W) = ans
    m = len(data)
    edge_cap = max(0, 2*n-3)
    k = len(parent)
    if (k == 0 or len(flips) != k or parent[0] != -1 or flips[0] != 0
            or len(labels) != k or list(root) != list(labels[0])
            or k-1 > min(edge_cap, 2*m)):
        return False
    edges = []
    for i in range(1, k):
        p = parent[i]
        a = flip_list(flips[i], m)
        if not 0 <= p < i or not a:
            return False
        if sorted(a) != [j for j in range(m) if labels[i][j] != labels[p][j]]:
            return False
        edges.append((p, i))
    if not flood(n, data, edges, rows, labels):
        return False
    if len(L) != len(R) or len(W) != len(L) or len(L) > edge_cap:
        return False
    raw = list(zip(L, R))
    adj = graph(len(L)+1, raw)
    if adj is None or len(adj) < n or not set(q) <= cuts(n, adj):
        return False
    if n >= 2 and (any(len(a) != 1 for a in adj[:n]) or
                   any(len(a) < 3 for a in adj[n:])):
        return False
    edge_id = {frozenset(e): i for i, e in enumerate(raw)}
    replay = [None]*len(adj)
    replay[0] = list(root)
    total = [0]*m
    stack = [0]
    used = 0
    while stack:
        a = stack.pop()
        for b in adj[a]:
            if replay[b] is None:
                vec = replay[a][:]
                delta = flip_list(W[edge_id[frozenset((a, b))]], m)
                if delta is None:
                    return False
                used += bool(delta)
                for c in delta:
                    total[c] += 1
                    vec[c] ^= 1
                replay[b] = vec
                stack.append(b)
    return (used == k-1 and max(total, default=0) <= 2 and
            flood(n, data, raw, list(range(n)), replay))


def columns(n, masks):
    return tuple(tuple(1-((z >> x) & 1) for x in range(n)) for z in masks)


def prescriptions(n, masks):
    return tuple(tuple((z >> x) & 1 for x in range(n)) for z in masks)


DENSE_FACTOR = 2000000
SPARSE_FACTOR = 20000


def measured(n, data, req):
    global ops
    stats = [0]*13
    ops = 0
    ans = solve(n, data, req, stats)
    compact_ops = ops
    labels = None
    if ans is not None:
        labels = materialize(ans[0])
    cost = ops
    check(0 < compact_ops <= cost <= DENSE_FACTOR*(n+1)*(1+len(data)+len(req)),
          ("dense accounting", n, len(data), len(req), cost))
    return ans, labels, compact_ops, cost, stats


def pair_valid(n, triples, mate):
    return (len(mate) == n and all(type(a) is int and 0 <= a <= n and
            (not a or (a != i+1 and mate[a-1] == i+1)) for i, a in enumerate(mate))
            and all(any(mate[i]-1 in t for i in t) for t in triples))


def sparse_test(n, triples, expected):
    global ops
    ops = 0
    mate = sparse_pairing(n, triples)
    if mate is not None:
        tree = paired_tree(n, triples, mate)
    cost = ops
    check(0 < cost <= SPARSE_FACTOR*(n+len(triples)+1), ("sparse cost", n, cost))
    check((mate is not None) == expected and (mate is None or pair_valid(n, triples, mate)),
          ("pairing", n, triples, mate, expected))
    if mate is not None:
        data = tuple(tuple(int(x not in t) for x in range(n)) for t in triples)
        check(validate(n, data, (), tree, materialize(tree[0])), ("sparse witness", n, triples))
    return cost


def compare(n, zs, q, index, count, local_data, local_q):
    valid, side, unused = index
    feasible = intersect(valid, zs)
    possible = feasible & intersect(side, q)
    u = (1 << n)-1
    H = forced_system(u, zs, q)
    check(bool(possible) == (bool(feasible) and H is not None), ("extension", n, zs, q))
    if H is not None:
        check(saturated(u, zs, q, H) and feasible & intersect(side, H) == possible,
              ("saturation", n, zs, q, H))
    data = tuple(local_data[z] for z in zs)
    req = tuple(local_q[x] for x in q)
    ans, labels, c, cost, stats = measured(n, data, req)
    check((ans is not None) == bool(possible), ("decision", n, zs, q, ans))
    if ans is not None:
        check(validate(n, data, q, ans, labels), ("witness", n, zs, q, ans))
    count[int(bool(possible))] += 1


def subsets(v, k):
    for i in range(k+1):
        yield from itertools.combinations(v, i)


def family_suite(n, index):
    valid, side, unused = index
    u = (1 << n)-1
    hard = [z for z in range(u+1) if size(z) >= 3 and size(u ^ z) >= 2]
    cuts0 = [a for a in range(2, u, 2) if min(size(a), n-size(a)) >= 2]
    data = columns(n, range(u+1))
    req = prescriptions(n, range(u+1))
    results = {}
    if n <= 5:
        c = [0, 0]
        all_q = list(subsets(cuts0, len(cuts0)))
        for z in subsets(hard, len(hard)):
            for q in all_q:
                compare(n, z, q, index, c, data, req)
        results["all_reduced_all_subsets_Q"] = c
    if n <= 4:
        c = [0, 0]
        for width in range(4):
            for z in itertools.product(range(u+1), repeat=width):
                compare(n, z, (), index, c, data, req)
        results["ordered_w3"] = c
    if n >= 6:
        c = [0, 0]
        for z in subsets(hard, 3):
            compare(n, z, (), index, c, data, req)
        results["exhaustive_w3"] = c
        rng = Random(51001+n)
        c = [0, 0]
        for _ in range(15000):
            z = tuple(rng.sample(hard, rng.randint(1, 10)))
            q = tuple(rng.sample(cuts0, rng.randint(0, 4)))
            compare(n, z, q, index, c, data, req)
        results["seeded"] = c
        c = [0, 0]
        for _ in range(1500):
            target = 1 << rng.randrange(size(valid[0]))
            allowed = [z for z in hard if valid[z] & target]
            displayed = [q for q in cuts0 if side[q] & target]
            z = tuple(rng.choice(allowed) for _ in range(15))
            q = tuple(rng.sample(displayed, rng.randrange(len(displayed)+1)))
            compare(n, z, q, index, c, data, req)
        check(c == [0, 1500], "planted")
        results["planted"] = c
    return results


def matchings(V):
    if len(V) < 2:
        yield ()
    else:
        yield from matchings(V[1:])
        for i in range(1, len(V)):
            for rest in matchings(V[1:i]+V[i+1:]):
                yield ((V[0], V[i]),) + rest


def mate_masks(n, pairings):
    uses = [[0]*n for _ in range(n)]
    for k, M in enumerate(pairings):
        for a, b in M:
            uses[a][b] |= 1 << k
            uses[b][a] |= 1 << k
    for i in range(n):
        uses[i][i] = ((1 << len(pairings))-1) ^ sum(uses[i])
    return uses


def partner_maximum(uses, matches):
    highest = 0
    for i, row in enumerate(uses):
        if not (row[i] & matches):
            highest = max(highest, sum(bool(mask & matches) for mask in row))
    return highest


def triple_suite(n, index):
    T = tuple(itertools.combinations(range(n), 3))
    masks = [sum(1 << v for v in t) for t in T]
    pairings = list(matchings(tuple(range(n))))
    uses = mate_masks(n, pairings)
    histogram = [0]*4
    cover = [sum(1 << k for k, M in enumerate(pairings) if
                 any(x in t and y in t for x, y in M)) for t in T]
    valid = index[0]
    count = [0, 0]

    def visit(i, trees, matches, triples):
        if i == len(T):
            check(bool(trees) == bool(matches), "independent matching oracle")
            if matches:
                high = partner_maximum(uses, matches)
                check(high <= 3, ("mandatory partner theorem", n, triples, high))
                histogram[high] += 1
            sparse_test(n, triples, bool(matches))
            count[int(bool(trees))] += 1
        else:
            visit(i+1, trees, matches, triples)
            visit(i+1, trees & valid[masks[i]], matches & cover[i], triples+(T[i],))

    visit(0, valid[0], (1 << len(pairings))-1, ())
    check(sum(histogram) == count[1] and histogram[3] > 0, "tightness through K4")
    return count, histogram


def forcing_checks():
    cases = 0
    hits = 0
    for n in range(1, 8):
        u = (1 << n)-1
        for lab in itertools.product(range(3), repeat=n):
            a, b = (sum(1 << i for i in range(n) if lab[i] == t) for t in range(2))
            z = a | b
            for d in range(1 << n):
                cases += 1
                if crosses(u, z, d):
                    hits += 1
                    fit = not crosses(u, d, a) and not crosses(u, d, b)
                    check(fit == ({a, b} == {z & d, z & ~d}), "forcing")
    return cases, hits


def single_case(n, zs, q, want):
    data = columns(n, zs)
    req = prescriptions(n, q)
    ans, lab, compact, cost, stats = measured(n, data, req)
    check((ans is not None) == want, ("specified instance", n, zs, q, want))
    if ans is not None:
        check(validate(n, data, q, ans, lab), ("specified witness", n, zs, q))
    return compact, cost, stats


def examples():
    tests = [
        (0, (), (), True), (0, (0, 0, 0), (0,), True),
        (1, (0, 1, 0), (1, 0), True), (2, (0, 1, 2, 3), (1, 2), True),
        (3, tuple(range(8)), (0, 3, 5, 7), True),
        (4, (12, 10, 5, 3), (), True), (4, (), (3, 5), False),
        (5, (7, 11, 21, 25), (), False), (6, (42, 22, 29), (46,), False),
        (6, (42, 22, 29), (), True), (6, (58, 50, 30), (48,), True),
        (6, (0, 63, 7, 7, 56, 56), (7, 56, 0, 63)*10, True),
        (8, (15,), (), True), (9, (), (7, 3, 24), True),
        (12, tuple(15 << i for i in range(9)), (), False),
        (12, tuple(4095 ^ (15 << i) for i in range(9)), (), True),
        (20, (7,)*20, (7,)*40, True), (25, (0, (1 << 25)-1), (), True),
        (9, (15, 31, 63, 127), (15, 31, 63), True),
        (9, (15, 31), (3, 5, 6), False)]
    for t in tests:
        single_case(*t)
    for n in range(5):
        sparse_test(n, [], True)
    sparse_test(3, [(2, 1, 0)]*3, True)
    sparse_test(4, list(itertools.combinations(range(4), 3)), True)
    sparse_test(8, [(2, 0, 1), (2, 1, 0), (3, 4, 5), (5, 4, 3)], True)
    return len(tests)


def lower_checks():
    # Force {0,2} and {1,3}, then test every sensitive cell separately.
    tested = 0
    for n in (7, 8, 12):
        fixed = [(a, b, x) for a, b in ((0, 2), (1, 3)) for x in (4, 5, 6)]
        zs = [sum(1 << x for x in t) for t in fixed]
        sparse_test(n, fixed, True)
        for m in (7, 12, 21):
            block = zs + [3]*(m-6)
            single_case(n, block, (), True)
            for col in range(6, m):
                for row in range(4, n):
                    bad = block[:]
                    bad[col] |= 1 << row
                    single_case(n, bad, (), False)
                    sparse_test(n, fixed+[(0, 1, row)], False)
                    tested += 1
    return tested


def extra_plants():
    rng = Random(47271)
    total = 0
    for n, cases in ((8, 400), (11, 400), (18, 300), (32, 180), (64, 50), (120, 12)):
        u = (1 << n)-1
        for i in range(cases):
            tree = [1 << x for x in range(n)]
            clades = tree[:]
            while len(tree) > 2:
                a = tree.pop(rng.randrange(len(tree)))
                b = tree.pop(rng.randrange(len(tree)))
                tree.append(a | b)
                clades.append(a | b)
            choices = clades + [u ^ x for x in clades]
            z = []
            for _ in range(rng.randint(1, 2*n)):
                x = rng.choice(choices)
                y = rng.choice(choices)
                if x & y:
                    y = 0
                z.append(x | y)
            q = rng.sample(choices, rng.randint(0, (i % 4)*2))
            single_case(n, z, q, True)
            total += 1
    return total


def overlap_path(n):
    mid = n//2
    u = (1 << n)-1
    a = (1 << mid)-1
    b = ((u >> 1) ^ a) | 7
    return [a, b]+[u ^ (3 << i) for x, y in ((0, 3), (3, mid), (mid, n-1))
                   for i in range(x, y-1)]


def benchmarks():
    table = []

    def add(name, n, z, q, ok, sparse=None):
        comp, val, s = single_case(n, z, q, ok)
        if name == "cascade":
            check(s[3] == len(z) and s[1] == n//2, "cascade depth")
        if name == "overlap":
            check(s[12] > 0 and s[8] > 0 and s[7] > 0, "chain retention")
        if name == "path":
            check(s[5] >= n-6 and s[10] and s[11], "long descent and retries")
        row = dict(family=name, n=n, m=len(z), q=len(q), feasible=ok,
                   compact_ops=comp, ops=val, stats=s)
        if sparse is not None:
            row["sparse_ops"] = sparse_test(n, sparse, ok)
        table.append(row)

    for n in (40, 80, 120):
        u = (1 << n)-1
        add("path", n, [u ^ (3 << i) for i in range(n-1)], (), True)
        add("overlap", n, overlap_path(n), (), True)
        add("cascade", n, [13 << i for i in range(0, n-3, 2)], (3,), True)
        add("sliding", n, [15 << i for i in range(n-3)], (), False)
        fan = [(i, i+1, (i+2) % n) for i in range(0, n, 2)]
        add("fan", n, [sum(1 << x for x in t) for t in fan], (), True, fan)
    for n in (20, 40, 64):
        dense = [(i, i+1, j) for i in range(0, n, 2) for j in range(n) if j//2 != i//2]
        add("dense_triples", n, [sum(1 << x for x in t) for t in dense], (), True, dense)
    add("wide", 40, [((1 << (i % 35+3))-1) for i in range(120)], (), True)
    add("tall", 120, [(1 << (i*13+5))-1 for i in range(8)], (), True)
    add("prescribed", 80, (), tuple((1 << i)-1 for i in range(2, 79))*2, True)
    return table


def negative_controls():
    names = []

    def reject(name, ok):
        check(not ok, ("negative control", name))
        names.append(name)

    for name, v, edges in [
        ("loop", 2, [(0, 0)]), ("two-edge cycle", 3, [(0, 1), (1, 0)]),
        ("negative end", 2, [(0, -1)]), ("bad vertex", 2, [(0, 2)]),
        ("empty tree", 0, []), ("cycle plus isolated", 4, [(0, 1), (1, 2), (2, 0)]),
        ("too few edges", 3, [(1, 2)])]:
        reject(name, graph(v, edges) is not None)
    reject("two one islands", flood(2, [[1, 1]], [(0, 1), (1, 2)], [0, 2], [[1], [0], [1]]))
    reject("three zero islands", flood(3, [[0, 0, 0]], [(0, 1), (0, 2), (0, 3)],
                                       [1, 2, 3], [[1], [0], [0], [0]]))
    reject("bad ancestral bit", flood(0, [[]], [], [], [[3]]))
    reject("wrong width", flood(0, [[]], [], [], [[]]))
    reject("bad placement", flood(1, [[0]], [], [-1], [[0]]))
    reject("missing row", flood(1, [[0]], [], [], [[0]]))
    reject("observation mismatch", flood(1, [[1]], [], [0], [[0]]))
    reject("skipped second-round crossing", saturated(63, (58, 50, 30), (48,), (48, 16, 14)))
    reject("incompatible cuts", saturated(63, (), (), (3, 6)))
    reject("missing prescribed cut", saturated(63, (), (7,), (3, 4)))
    reject("wrong forced remainder", saturated(63, (30,), (48,), (48, 16, 12)))
    reject("silent distant conflict", forced_system(63, (42, 22, 29), (46,)) is not None)
    reject("empty fourth cell", crosses(63, 15, 60))
    reject("nested side crossing", crosses(63, 3, 7))
    reject("hard pair treated as star", measured(6, (), prescriptions(6, [3, 5]))[0] is not None)
    reject("infeasible with no prescriptions", measured(5, columns(5, [7, 11, 21, 25]), ())[0] is not None)
    reject("too many profiles", measured(8, columns(8, [170, 204, 240]), ())[0] is not None)
    reject("opposite orientation duplicate changes answer",
           measured(6, columns(6, [42, 22, 29]), prescriptions(6, [17, 46]))[0] is not None)
    n = 6
    data = columns(n, [58, 50, 30])
    Q = prescriptions(n, [48])
    ans, labels, co, cost, stats = measured(n, data, Q)
    check(validate(n, data, [48], ans, labels), "control base")
    (pa, fl, root, rows), raw = ans
    L, R, W = raw
    reject("lost outside prescription", validate(n, data, [17, 33], ans, labels))
    reject("unreachable contracted vertex", validate(n, data, [48],
           (([-1, 1]+pa[2:], fl, root, rows), raw), labels))
    reject("root flip", validate(n, data, [48], ((pa, [(0, 0)]+fl[1:], root, rows), raw), labels))
    reject("spurious contraction", validate(n, data, [48], ((pa, [0, 0]+fl[2:], root, rows), raw), labels))
    reject("full tree corruption", validate(n, data, [48], (ans[0], (L, L, W)), labels))
    reject("erased event", validate(n, data, [48], (ans[0], (L, R, [0]*len(W))), labels))
    reject("duplicate event", flip_list((0, (0, 0)), 1) is not None)
    reject("out of range event", flip_list((3, 0), 3) is not None)
    reject("extra edge above character cap", validate(3, [], [], (([-1, 0], [0, 0], [], [0]*3),
           ([], [], [])), [[], []]))
    # A settled cut in one vertex must never be reused as an arbitrary side elsewhere.
    reject("nested mandatory remainder unsplit", saturated(63, (58, 50, 30), (48,), (48, 14)))
    reject("one branch block omitted", validate(n, data, [48], (ans[0], (L[:-1], R[:-1], W[:-1])), labels))
    reject("wrong compact starting bit", validate(n, data, [48],
           ((pa, fl, [1-root[0]]+root[1:], rows), raw), labels))
    reject("reset count ignored", cost <= co)
    tiny = measured(0, (), ())
    reject("missing allocator or dense writes", tiny[3] >= cost)
    B, V, events, base = seed_system(6, data, Q)
    before = [r[:6] for r in B]
    reject("unpaid split", close_trial(B, 3, V, None, 6, events, 1, [0]*13)[0] != 2)
    reject("committed ports changed by timeout", before != [r[:6] for r in B])
    reject("required crossing accepted", close_trial(B, 3, V, (1, 4, 1), 6,
                                                        events, 10000, [0]*13)[0] != 0)
    replay = close_trial(B, 3, V, None, 6, events, 10000, [0]*13)
    reject("stale trial bits changed closure", replay[0] != 1 or replay[2] != 12)
    z = overlap_path(20)
    one = measured(20, columns(20, z), ())
    two = measured(20, columns(20, z), ())
    reject("nonrepeatable counts", one[2:] != two[2:])
    base_z = overlap_path(20)
    Cbits, region0, ev0, vbase = seed_system(20, columns(20, base_z), ())
    ready0, seed, pivots, progress = prepare(Cbits, region0, vbase, [0]*13)
    reject("nonminimum chain seed", seed != 0)
    reject("stale size threshold", progress != 8)
    reject("missing triple intersection", ready0[2] <= region0[2])
    reject("wrong derived membership", any(Cbits[vbase][i] != int(i >= 3) for i in range(20)))
    opts = candidates(Cbits, ready0, seed, vbase, pivots, [0]*13)
    reject("lost terminal alternative", len(opts) != 3 or any(a == b for typ, a, b in opts))
    reject("zeroed nested search", one[4][5] == 0 or one[4][12] == 0)
    reject("rollback untested", not (one[4][10] and one[4][11]))
    reject("skipped prescribed cascade", stats[3] != 2 or stats[1] != 3)
    reject("self-pair", pair_valid(3, [(0, 1, 2)], [1, 0, 0]))
    reject("asymmetric pairing", pair_valid(3, [(0, 1, 2)], [2, 0, 0]))
    reject("unhit triple", pair_valid(4, [(0, 1, 2)], [4, 0, 0, 1]))
    reject("two forced partners", sparse_pairing(8, [(0, j, x) for j in (1, 2)
                                                     for x in (3, 4, 5)]) is not None)
    def test_orientation(A, blocked):
        adj = [0]*len(A)
        for i, line in enumerate(A):
            for x in line:
                adj[i] = (x, adj[i])
        return orient_graph(adj, blocked)

    reject("two blocked vertices", test_orientation([[1], [0]], [1, 1]) is not None)
    reject("bicyclic graph", test_orientation([[1, 2, 3], [0, 2, 3], [0, 1], [0, 1]], [0]*4) is not None)
    reject("cycle with no spare capacity", test_orientation([[1, 2], [0, 2], [0, 1]], [0, 1, 0]) is not None)
    reject("fake single shared dummy encodes size two matching",
           sparse_pairing(5, [(0, 1, 4), (0, 2, 4), (0, 3, 4)]) is None)
    reject("shared dummy loses perfect matching on four-cycle",
           sparse_pairing(5, [(0, 1, 4), (1, 2, 4), (2, 3, 4), (3, 0, 4)]) is not None)
    reject("reordered repeated triple", sparse_pairing(5, [(0, 2, 1), (0, 1, 2)]*5) is None)
    prior = ops
    zero = array(0)
    reject("overcharging zero allocation", ops-prior != 6 or zero != [])
    prior = ops
    block = array(47)
    reject("free zero initialization", ops-prior != 194 or block != [0]*47)
    one_size = measured(1, ((1,),), ())
    reject("folded dense copy ignored", one_size[3] <= one_size[2])
    four_spokes = [((0, i),) for i in range(1, 5)]
    reject("all-spokes projection", partner_maximum(mate_masks(5, four_spokes), 15) <= 3)
    reject("dropping unmatched choices", partner_maximum(mate_masks(5, four_spokes+[()]), 31) != 0)
    reject("maximum matching only oracle", len(list(matchings(tuple(range(6))))) != 76)
    changed = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    f = next(t for t in changed.body if isinstance(t, ast.FunctionDef) and t.name == "prepare")
    plan = {}
    meter_plan(f.body, 0, plan)
    adds = {t.lineno+1: t.value.value for t in ast.walk(f) if isinstance(t, ast.AugAssign)}
    pos = min(adds)
    adds[pos] -= 1
    reject("one uncharged operation", plan == adds)
    del adds[pos]
    reject("absent charge block", plan == adds)
    check(len(set(names)) == len(names) and len(names) >= 25, "control count")
    return names


def main():
    ast_counts, numerical, blocks = ast_report()
    cases = {}
    local = {}
    sparse = {}
    partners = {}
    for n in range(8):
        idx = topology_index(n)
        local[str(n)] = idx[2]
        cases[str(n)] = family_suite(n, idx)
        if n in (5, 6):
            sparse[str(n)], partners[str(n)] = triple_suite(n, idx)
    counts = [sum(c[i] for t in cases.values() for c in t.values()) for i in (0, 1)]
    check(sparse == {"5": [548, 476], "6": [996300, 52276]}, "triple count")
    result = dict(status="PASS", ast=ast_counts, numeric_ast=numerical, meter_blocks=blocks,
                  order=["NO", "YES"], topology_totals=counts, exhaustive_and_seeded=cases,
                  maximum_mates_of_mandatory_vertex_histogram=partners,
                  crossing_counts_1_2_larger=local, triple_solver_vs_topology_and_matching=sparse,
                  forcing=forcing_checks(), examples=examples(), extra_planted=extra_plants(),
                  sensitive_flips=lower_checks(), negative_controls=negative_controls(),
                  benchmark_stats=["trial_calls", "split_work", "smaller_side_visits", "forced",
                                   "epochs", "derived", "triple", "compatible", "one", "two",
                                   "timeouts", "conflicts", "retained"],
                  dense_constant=DENSE_FACTOR, sparse_constant=SPARSE_FACTOR, scaling=benchmarks())
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
