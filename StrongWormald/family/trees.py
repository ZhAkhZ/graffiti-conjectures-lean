"""Graphs G_T: T a tree whose internal nodes have degree 3; every leaf is replaced by a copy of the block Q
(attached at its root).  Writes "n m" + edge list."""
import sys
QE = [(0,4),(0,5),(0,8),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,10),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10)]
def build(t, tree_edges):
    """t internal nodes 0..t-1 with tree edges between them; free half-edges get a copy of Q."""
    deg = [0]*t; E = list(tree_edges)
    for a, b in tree_edges: deg[a] += 1; deg[b] += 1
    n = t
    for v in range(t):
        for _ in range(3-deg[v]):
            E += [(a+n, b+n) for a, b in QE] + [(v, 9+n)]; n += 11
    d = [0]*n
    for a, b in E: d[a] += 1; d[b] += 1
    assert all(x == 3 for x in d) and n == 12*t+22
    return n, E
TREES = {  # name: (t, edges, sizes of the two classes)
 "t1": (1, []), "t2": (2, [(0,1)]), "t3": (3, [(0,1),(1,2)]),
 "t4path": (4, [(0,1),(1,2),(2,3)]), "t4star": (4, [(0,1),(0,2),(0,3)]),
 "t5path": (5, [(0,1),(1,2),(2,3),(3,4)]), "t5fork": (5, [(0,1),(0,2),(0,3),(3,4)]),
}
def classes(t, edges):
    c = {0: 0}; todo = True
    while todo:
        todo = False
        for a, b in edges:
            for p, q in ((a,b),(b,a)):
                if p in c and q not in c: c[q] = 1-c[p]; todo = True
    s = sum(c.values()); return t-s, s
if __name__ == "__main__":
    for name, (t, e) in TREES.items():
        n, E = build(t, e)
        open(sys.argv[1]+"/"+name+".txt", "w", newline="\n").write("%d %d\n" % (n, len(E)) + "".join("%d %d\n" % x for x in E))
        print(name, "order", n, "mod 4 =", n % 4, "classes", classes(t, e))
