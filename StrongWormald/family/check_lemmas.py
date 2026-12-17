"""Brute-force check of every lemma in PROOF.md for the block Q, and an independent decision for the graphs G_T by
composing exact block signatures along the tree (full path-length multisets, edge form of the definition)."""
from collections import Counter, defaultdict
from signature import Q, signatures, diff
from trees import TREES, classes
n, E, r = Q
adj = defaultdict(set)
for a, b in E: adj[a].add(b); adj[b].add(a)
INC = defaultdict(list)
for i, (a, b) in enumerate(E+[(r, -1)]): INC[a].append(i); INC[b].append(i)
def vcol(col, v, xy):
    if xy and v == xy[0]: return 0
    if xy and v == xy[1]: return 1
    return 0 if [col[i] for i in INC[v]].count(0) == 2 else 1
def comps(vs, c):
    out = []; left = set(vs)
    while left:
        s = [left.pop()]
        for v in s:
            for u in list(left):
                if u in adj[v] and c[u] == c[v]: left.discard(u); s.append(u)
        out.append((c[s[0]], len(s)))
    return sorted(out)
def caseL(c):
    k = comps(range(6), c); a = c[0]; d = 1-a
    if c[0] == c[3] and k == sorted([(a,1),(a,2),(d,3)]): return "a"
    if c[0] != c[3] and k == [(0,3),(1,3)]: return "b"
    if c[0] == c[3] and k == sorted([(a,4),(d,2)]): return "c"
def caseM(c):
    k = comps(range(6, 11), c)
    if c[6] != c[7] and k in ([(0,2),(1,3)], [(0,3),(1,2)]): return "I"
    if c[6] == c[7] and k == sorted([(c[6],3),(1-c[6],1),(1-c[6],1)]): return "II"
seen = Counter(); plain = Counter(); lem3 = Counter()
for xy in [None] + [p for a, b in E+[(r, -1)] for p in ((a, b), (b, a))]:
    for (st, W, B), col in signatures(Q, xy):
        c = {v: vcol(col, v, xy) for v in range(n)}
        l, m = caseL(c), caseM(c); assert l and m; seen[(l, m)] += 1
        br = col[-1]; far_len = st[1]
        if xy is None:
            assert br == 1-c[r] and far_len == 0                       # root picks the bridge
            k = comps(range(n), c); d = sum((1 if q == br else -1) for q, s in k if s % 2)
            assert d == 1; plain[(l, m)] += 1
        # bridge joins different colours: xy itself, or picked by root, or picked by the outside vertex (colour = root's)
        for outside in (0, 1):
            if br == 2: bich = outside == 0
            else: bich = (outside != c[r])
            if not bich: continue
            k = comps(range(n), c); lem3[sum((1 if q == 0 else -1) for q, s in k if s % 2)] += 1
print("Lemma 1/2 cases seen:", dict(seen)); print("Lemma 4 cases:", dict(plain)); print("Lemma 3 white-black odd:", dict(lem3))
assert set(lem3) <= {1, -1}

# composition along the tree. piece = set of (kind, len, used, diff): kind 0/1 colour of the edge to the parent and the length of
# its path below (edge itself not counted); kind "x"/"y": that edge is xy and the lower end is x / y.
def leaf():
    S = set()
    for xy in [None] + [p for a, b in E+[(r, -1)] for p in ((a, b), (b, a))]:
        for (st, W, B), _ in signatures(Q, xy):
            kind = st[0] if st[0] is not None else ("x" if xy[0] == r else "y")
            S.add((kind, st[1], int(xy is not None), tuple(diff(W, B).items())))
    return S
def add(*ds):
    c = Counter()
    for d in ds: c.update(dict(d))
    return tuple(sorted((k, v) for k, v in c.items() if v))
def node(parts, root):
    """join pieces at a new vertex; parts = list of sets (2 if it has a parent edge, 3 if it is the last vertex)"""
    cur = {((), 0, ())}
    for P in parts: cur = {(s+((k, l),), u+v, add(d, e)) for s, u, d in cur for k, l, v, e in P if u+v <= 1}
    out = set()
    for s, u, d in cur:
        for up in ([None] if root else [0, 1, "x", "y"]):
            es = list(s); uu = u
            if up is not None: es.append((up, None)); uu += up in ("x", "y")
            if uu > 1: continue
            # role of this vertex: if a child edge is xy with lower end x, this vertex is y, and conversely; upward "x" means this is x
            role = None
            for i, (k, l) in enumerate(es):
                if k in ("x", "y"): role = k if (up is not None and i == len(es)-1) else {"x": "y", "y": "x"}[k]
            cc = [[l for k, l in es if k == c] for c in (0, 1)]
            if role == "x" and len(cc[0]) != 2 or role == "y" and len(cc[1]) != 2: continue
            if max(map(len, cc)) > 2: continue
            e = Counter(); ok = True; state = (up, 0) if up in ("x", "y") else None
            for c in (0, 1):
                ls = cc[c]; closed = [l+1 for l in ls if l is not None]
                if None in ls: state = (c, sum(closed))
                elif ls:
                    if sum(closed) < 2: ok = False
                    e[sum(closed)] += 1 if c == 0 else -1
            if ok: out.add((state, uu, add(d, tuple(e.items()))))
    return out if root else {(s[0], s[1], u, d) for s, u, d in out}
LEAF = leaf()
def decide(t, edges):
    nb = defaultdict(list)
    for a, b in edges: nb[a].append(b); nb[b].append(a)
    def rec(v, parent):
        parts = [rec(u, v) for u in nb[v] if u != parent]
        parts += [LEAF]*((3 if parent is None else 2)-len(parts))
        return node(parts, parent is None)
    F = rec(0, None)
    bal = [1 for _, u, d in F if u == 1 and d == ()]
    odd = sorted({sum(v for k, v in d if k % 2 == 0) for _, u, d in F if u == 1})
    return bool(bal), odd
for name, (t, e) in TREES.items():
    s, odd = decide(t, e); w, b = classes(t, e)
    print("%-7s order %d classes %d,%d  SWC: %s  even-path surplus values %s" % (name, 12*t+22, w, b, s, odd), flush=True)
    assert all(abs(abs(o) - 4*abs(w-b)) <= 2 for o in odd)
