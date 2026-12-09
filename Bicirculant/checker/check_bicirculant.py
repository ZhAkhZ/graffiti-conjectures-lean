#!/usr/bin/env python3
"""Independent checker for a Hamilton cycle in the bicirculant

    B(15015; 2310, {0, 455, 3575, 1001}, 1155)

The graph is built directly from the definition in Bonvicini, Pisanski, Zitnik,
"Hamilton cycles in bicirculants with non-coprime connection sets",
arXiv:2611.05531v1, Section 1:

    V = {u_0, ..., u_{m-1}, v_0, ..., v_{m-1}}
    E = {u_i u_{i+j} : i in Z_m, j in R}  (outer edges)
      + {v_i v_{i+j} : i in Z_m, j in T}  (inner edges)
      + {u_i v_{i+j} : i in Z_m, j in S}  (spokes)

with R = -R, T = -T, 0 not in R or T, 0 in S, and
B(m; a, S, b) := B(m; {a, -a}, S, {b, -b})  (end of Section 2 of the paper).

This file does not import or reuse any code from the certificate under audit.
It can check
  (1) an explicit list of vertices given in a text file (one "u i" / "v i" per line), and
  (2) the cycle regenerated from the 26-step pattern (data only).

Usage:
    python check_bicirculant.py                 # check the pattern-generated cycle
    python check_bicirculant.py cycle.txt       # also check an explicit vertex list

Pure standard library.  Exit status 0 iff every check passes.
"""
import sys
from math import gcd
from collections import Counter, deque

# ----------------------------------------------------------------------------
# Parameters of the target graph, as printed in arXiv:2611.05531v1, Section 5.
# ----------------------------------------------------------------------------
M = 15015
A = 2310                      # outer rim: R = {a, -a}
B_ = 1155                     # inner rim: T = {b, -b}
S = (0, 455, 3575, 1001)      # spokes u_i v_{i+c}, c in S

R = {A % M, (-A) % M}
T = {B_ % M, (-B_) % M}

# ----------------------------------------------------------------------------
# The witness under audit (data only): layer of the i-th vertex of the pattern
# (0 = outer u, 1 = inner v) and the index increment of the edge leaving it.
# ----------------------------------------------------------------------------
LAYERS = (0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1)
STEPS = (-2310, 455, 1155, -3575, 2310, 2310, 3575, 1155, 1155, 0, 2310, 2310, 455,
         1155, 0, -2310, 3575, -1155, -1155, -1001, -2310, -2310, 3575, -1155, -1155, -455)


def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)
    print("ok  :", msg)


def build_graph():
    """Vertex set and edge set, literally from the definition."""
    vertices = [("u", i) for i in range(M)] + [("v", i) for i in range(M)]
    edges = set()
    kinds = {}
    for i in range(M):
        for j in R:
            e = frozenset((("u", i), ("u", (i + j) % M)))
            edges.add(e)
            kinds[e] = ("outer", min(j, M - j))
        for j in T:
            e = frozenset((("v", i), ("v", (i + j) % M)))
            edges.add(e)
            kinds[e] = ("inner", min(j, M - j))
        for j in S:
            e = frozenset((("u", i), ("v", (i + j) % M)))
            edges.add(e)
            kinds[e] = ("spoke", j)
    return vertices, edges, kinds


def check_graph(vertices, edges):
    print("== graph B(%d; %d, %s, %d) ==" % (M, A, set(S), B_))
    check(all((-x) % M in R for x in R) and all((-x) % M in T for x in T), "R = -R and T = -T")
    check(0 not in R and 0 not in T and 0 in S, "0 not in R, 0 not in T, 0 in S")
    check(len(set(S)) == 4 and len(R) == 2 and len(T) == 2, "|S| = 4, |R| = |T| = 2")
    check(not (R & T), "R and T are disjoint")
    check(all(len(e) == 2 for e in edges), "no loops")
    check(len(vertices) == 2 * M == 30030, "30030 vertices")
    check(len(edges) == M * (1 + 1 + 4) == 90090, "90090 edges (no coincident edges)")
    deg = Counter()
    adj = {v: [] for v in vertices}
    for e in edges:
        x, y = tuple(e)
        deg[x] += 1
        deg[y] += 1
        adj[x].append(y)
        adj[y].append(x)
    check(set(deg.values()) == {6} and len(deg) == 2 * M, "6-regular")
    seen = {vertices[0]}
    queue = deque([vertices[0]])
    while queue:
        x = queue.popleft()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    check(len(seen) == 2 * M, "connected (BFS)")
    g = gcd(M, *S)
    check(g == 13, "gcd(m, S) = 13, so the spokes induce 13 components H(1155; S/13)")
    check(gcd(A, g) == 1 and gcd(B_, g) == 1, "a and b are coprime to gcd(m, S)")
    check(gcd(M, A, B_, *S) == 1, "gcd(m, R, S, T) = 1 (connectivity criterion, Prop. 2.9)")
    # every sub-bicirculant with at most three spokes is disconnected
    for c in S:
        rest = [(x - min(set(S) - {c})) % M for x in S if x != c]
        check(gcd(M, A, B_, *rest) > 1,
              "B(m; a, S minus {%d}, b) is disconnected (gcd = %d)" % (c, gcd(M, A, B_, *rest)))


def check_cycle(name, cyc, vertices, edges, kinds):
    print("== cycle: %s ==" % name)
    n = len(cyc)
    check(n == 2 * M, "length is 30030")
    check(len(set(cyc)) == n, "no vertex repeated")
    check(set(cyc) == set(vertices), "every vertex of the graph is visited")
    used = Counter()
    for t in range(n):
        e = frozenset((cyc[t], cyc[(t + 1) % n]))
        if len(e) != 2 or e not in edges:
            check(False, "step %d: %s -- %s is an edge" % (t, cyc[t], cyc[(t + 1) % n]))
        used[kinds[e]] += 1
    check(True, "all 30030 consecutive pairs (including the closing pair) are edges")
    check(sum(used.values()) == n, "30030 edges used")
    print("      edge types used:", dict(sorted(used.items())))


def pattern_cycle():
    """Regenerate the cycle from the 26-step pattern, in this file's own words."""
    total = sum(STEPS)
    copies = M // gcd(M, total)
    out = []
    x = 0
    for _ in range(copies):
        for lay, st in zip(LAYERS, STEPS):
            out.append(("u" if lay == 0 else "v", x % M))
            x += st
    return out, total, copies, x


def check_lifting_data():
    """The finite facts used by the lifting proof (and by the Lean formalization)."""
    print("== lifting data ==")
    k = len(STEPS)
    check(k == len(LAYERS) == 26, "pattern has 26 steps")
    D = sum(STEPS)
    check(D == 6604, "total displacement D = 6604")
    g = gcd(M, D)
    check(g == 13, "gcd(15015, 6604) = 13")
    check(k * (M // g) == 2 * M, "26 * 1155 = 30030")
    pos = [sum(STEPS[:i]) for i in range(k)]
    proj = [(LAYERS[i], pos[i] % g) for i in range(k)]
    check(len(set(proj)) == k, "the 26 pattern vertices are pairwise distinct modulo 13")
    check(set(proj) == {(l, r) for l in (0, 1) for r in range(13)},
          "they cover each of the 26 classes (layer, residue mod 13) exactly once")
    for i in range(k):
        l0, l1, d = LAYERS[i], LAYERS[(i + 1) % k], STEPS[i] % M
        if (l0, l1) == (0, 0):
            ok = d in R
        elif (l0, l1) == (1, 1):
            ok = d in T
        elif (l0, l1) == (0, 1):
            ok = d in S
        else:
            ok = (-d) % M in S
        if not ok:
            check(False, "pattern step %d is an edge type" % i)
    check(True, "each of the 26 steps is an outer edge, an inner edge or a spoke")
    print("      projected pattern (layer, index mod 13):", proj)


def read_cycle(path):
    out = []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            lay, idx = line.split()
            assert lay in ("u", "v")
            out.append((lay, int(idx)))
    return out


def main():
    vertices, edges, kinds = build_graph()
    check_graph(vertices, edges)
    check_lifting_data()
    cyc, total, copies, end = pattern_cycle()
    check(copies == 1155 and end % M == 0, "1155 copies; the walk returns to u_0")
    check_cycle("regenerated from the 26-step pattern", cyc, vertices, edges, kinds)
    for path in sys.argv[1:]:
        check_cycle("explicit vertex list " + path, read_cycle(path), vertices, edges, kinds)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
