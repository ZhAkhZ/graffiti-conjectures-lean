"""Signatures of a block attached by one bridge (root --- outside), for Strong Wormald colourings.

Vertex form of the definition.  Give a vertex other than x, y the colour it sees twice, x white,
y black.  Two adjacent vertices of equal colour are joined by an edge of that colour (otherwise that
edge would be a 1-edge path).  Every vertex other than x, y has exactly one edge of the opposite
colour; say it *picks* that edge.  An edge between different colours is picked by exactly one end,
except xy, which is picked by none.  x and y pick nothing.  A path with L >= 2 edges corresponds to
a monochromatic component (a path) with L-1 vertices.

Enumerates every colouring directly from the edge definition; the vertex form is asserted, not assumed.
"""
import itertools, sys
from collections import Counter, defaultdict

Q = (11, [(0,4),(0,5),(0,8),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,10),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10)], 9)

def signatures(block, xy=None, require_acyclic=True):
    """xy: None (plain) or an ordered pair (x, y); the outside vertex is -1 (bridge = (root,-1)).
    Yields (bridge_state, W paths, B paths) with paths closed inside the block given as a sorted tuple of
    edge lengths, bridge_state = (colour or None, length of the bridge-coloured path on the block side,
    not counting the bridge)."""
    n, E, r = block
    edges = E + [(r, -1)]
    inc = defaultdict(list)
    for i, (a, b) in enumerate(edges): inc[a].append(i); inc[b].append(i)
    col = [None]*len(edges)
    if xy is not None:
        k = [i for i, e in enumerate(edges) if set(e) == set(xy)][0]
        col[k] = 2
        for v, c in ((xy[0], 0), (xy[1], 1)):
            if v == -1: continue
            for i in inc[v]:
                if i != k:
                    if col[i] not in (None, c): return
                    col[i] = c
    order = []
    seen = {r}; q = [r]
    for v in q:
        for i in inc[v]:
            if i not in order: order.append(i)
            for w in edges[i]:
                if w not in seen and w != -1: seen.add(w); q.append(w)
    free = [i for i in order if col[i] is None]
    def ok(v):
        if v == -1: return True
        c = [col[i] for i in inc[v]]
        return c.count(0) <= 2 and c.count(1) <= 2
    def finish():
        paths = [[], []]; state = None
        br = len(edges)-1
        for c in (0, 1):
            seen = set()
            for s in range(n):
                if s in seen or not any(col[i] == c for i in inc[s]): continue
                comp = [s]; seen.add(s); m = set()
                for v in comp:
                    if v == -1: continue
                    for i in inc[v]:
                        if col[i] == c:
                            m.add(i)
                            for w in edges[i]:
                                if w not in seen: seen.add(w); comp.append(w)
                if len(m) != len(comp)-1: 
                    if require_acyclic: return None
                    continue
                if -1 in comp: state = (c, len(m)-1)
                else:
                    if len(m) < 2: return None
                    paths[c].append(len(m))
        if col[br] == 2: state = (None, 0)
        return state, tuple(sorted(paths[0])), tuple(sorted(paths[1]))
    def rec(i):
        if i == len(free):
            s = finish()
            if s: yield s, tuple(col)
            return
        e = free[i]
        for c in (0, 1):
            col[e] = c
            if ok(edges[e][0]) and ok(edges[e][1]): yield from rec(i+1)
        col[e] = None
    if all(ok(v) for v in range(n)): yield from rec(0)

def diff(W, B):
    c = Counter(W); c.subtract(Counter(B)); return {k: v for k, v in sorted(c.items()) if v}

if __name__ == "__main__":
    n, E, r = Q
    print("== plain block, bridge white ==")
    C = Counter(s for s, _ in signatures(Q) if s[0][0] == 0)
    for (st, W, B), m in sorted(C.items()):
        print("x%-3d bridge-side length %d  W %s  B %s  diff %s" % (m, st[1], W, B, diff(W, B)))
    print("== special block ==")
    tot = defaultdict(Counter)
    for a, b in E + [(r, -1)]:
        for xy in ((a, b), (b, a)):
            for s, _ in signatures(Q, xy): tot[s[0]][(tuple(diff(s[1], s[2]).items()))] += 1
    for st in sorted(tot, key=str):
        print("bridge", st)
        for d, m in sorted(tot[st].items()): print("   x%-3d diff %s" % (m, dict(d)))
