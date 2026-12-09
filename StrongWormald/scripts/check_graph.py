"""Build the 34-vertex counterexample to Problem 3.12 of Abreu-Goedgebeur-Labbate-Mazzuoccolo
(arXiv:1705.06928) from its description, check its basic properties, check that it is exactly
the graph `G34` in StrongWormald/StrongWormald.lean, and write its edge list for the
search programs in StrongWormald/scripts/.

Pure Python, no dependencies.

    python StrongWormald/scripts/check_graph.py [out.txt]
"""
import os
import re
import sys

# The leaf block Q (11 vertices, root 9 has degree 2 inside Q):
# K3,3 minus a vertex on {6,7} x {8,9,10}, joined by the edges 8-0 and 10-3
# to K3,3 minus the edge 0-3 on {0,1,2} x {3,4,5}.
Q = [(0, 4), (0, 5), (0, 8), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 10),
     (6, 8), (6, 9), (6, 10), (7, 8), (7, 9), (7, 10)]
ROOT = 9

# G34: a centre (vertex 0) joined by bridges to the roots of three copies of Q.
edges = set()
for c in range(3):
    off = 1 + 11 * c
    edges |= {frozenset((a + off, b + off)) for a, b in Q}
    edges.add(frozenset((0, ROOT + off)))
n = 34

adj = {v: set() for v in range(n)}
for e in edges:
    a, b = tuple(e)
    adj[a].add(b)
    adj[b].add(a)

def connected(adj, skip=None):
    seen, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for u in adj[v]:
            if skip is not None and frozenset((u, v)) == skip:
                continue
            if u not in seen:
                seen.add(u)
                stack.append(u)
    return len(seen) == len(adj)

bridges = [tuple(sorted(e)) for e in edges if not connected(adj, skip=e)]
print("vertices", n, "edges", len(edges))
print("cubic", all(len(adj[v]) == 3 for v in range(n)))
print("connected", connected(adj))
print("order mod 4 =", n % 4)
print("bridges", sorted(bridges))

# Compare with the neighbour table `nb` in the Lean file.
here = os.path.dirname(os.path.abspath(__file__))
lean = os.path.join(here, "..", "StrongWormald.lean")
src = open(lean, encoding="utf-8").read()
block = src[src.index("def nb :"):src.index("def ie :")]
rows = re.findall(r"!\[(\d+), (\d+), (\d+)\]", block)
assert len(rows) == n
lean_edges = {frozenset((v, int(u))) for v, r in enumerate(rows) for u in r}
print("Lean table G34 equals this graph (same labels)", lean_edges == edges)

out = sys.argv[1] if len(sys.argv) > 1 else "g34.txt"
with open(out, "w") as f:
    f.write(f"{n} {len(edges)}\n")
    for a, b in sorted(tuple(sorted(e)) for e in edges):
        f.write(f"{a} {b}\n")
print("edge list written to", out)
