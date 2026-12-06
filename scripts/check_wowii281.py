"""Independent referee check of WOWII 281 counterexample (written from scratch)."""
from itertools import combinations
import sys


def build(m):
    n = 7 + 3 * m
    E = set()
    def add(a, b):
        E.add(frozenset((a, b)))
    for t in (1, 4):
        for a, b in combinations(range(t, t + 3), 2):
            add(a, b)
    for v in range(1, 7):
        add(0, v)
    for i in range(m):
        s, a, b = 7 + i, 7 + m + i, 7 + 2 * m + i
        add(0, s); add(s, a); add(a, b)
    adj = {v: set() for v in range(n)}
    for e in E:
        x, y = tuple(e)
        adj[x].add(y); adj[y].add(x)
    return n, adj, E


def connected(n, adj):
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for w in adj[u]:
            if w not in seen:
                seen.add(w); st.append(w)
    return len(seen) == n


def gamma_t(n, adj):
    for k in range(1, n + 1):
        for D in combinations(range(n), k):
            Ds = set(D)
            if all(adj[v] & Ds for v in range(n)):
                return k


def mu(n, adj, E):
    edges = [tuple(e) for e in E]
    best = 0
    def rec(i, used, c):
        nonlocal best
        if c + (len(edges) - i) <= best:
            return
        if i == len(edges):
            best = max(best, c); return
        x, y = edges[i]
        if x not in used and y not in used:
            rec(i + 1, used | {x, y}, c + 1)
        rec(i + 1, used, c)
    rec(0, frozenset(), 0)
    return best


def alpha(vs, adjH):
    vs = list(vs)
    best = 0
    for k in range(len(vs) + 1):
        found = False
        for S in combinations(vs, k):
            if all(b not in adjH[a] for a, b in combinations(S, 2)):
                found = True; break
        if found:
            best = k
        else:
            break
    return best


def main():
    for m in range(1, 6):
        n, adj, E = build(m)
        comp = {v: set(range(n)) - adj[v] - {v} for v in range(n)}
        lam = [alpha(comp[v], comp) for v in range(n)]
        lmin = min(lam)
        f = lam.count(lmin)
        g = gamma_t(n, adj)
        M = mu(n, adj, E)
        degs = [len(adj[v]) for v in range(n)]
        alt_degG = degs.count(lmin)            # alt reading: #vertices of G with degree lmin
        alt_degGbar = [n - 1 - d for d in degs].count(lmin)
        print(f"m={m} n={n} conn={connected(n, adj)} lam={lam} lmin={lmin} f={f} gamma_t={g} mu={M} "
              f"bound={f+M} violated={g > f+M} | alt(deg_G==lmin)={alt_degG} viol={g>alt_degG+M} "
              f"alt(deg_Gbar==lmin)={alt_degGbar} viol={g>alt_degGbar+M}")
        sys.stdout.flush()


if __name__ == "__main__":
    main()
