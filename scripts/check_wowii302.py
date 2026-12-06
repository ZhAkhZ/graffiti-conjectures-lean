# Independent referee check for WOWII 302 counterexample
import itertools
from collections import deque
n=18
E=set()
def add(a,b): E.add((min(a,b),max(a,b)))
v0,y0,a=0,1,5
ys=[2,3,4]; ws=[6,7,8]; bs=[9,10,11]; bps=[12,13,14]; zs=[15,16,17]
for y in ys: add(v0,y); add(y,a)
add(y0,a)
for i in range(3):
    add(ys[i],ws[i]); add(ws[i],bs[i]); add(ws[i],zs[i]); add(zs[i],bps[i])
K=[5,9,10,11,12,13,14]
for x,y in itertools.combinations(K,2): add(x,y)
print("edges",len(E))
adj=[set() for _ in range(n)]
for x,y in E: adj[x].add(y); adj[y].add(x)
# compare with Lean masks
masks=[28, 32, 97, 161, 289, 32286, 33284, 66568, 133136, 31840, 31392, 30496, 60960, 89632,146976, 4160, 8320, 16640]
lean_adj=[{j for j in range(n) if masks[i]>>j&1} for i in range(n)]
print("masks match described graph:", lean_adj==adj)
def bfs(s):
    d=[-1]*n; d[s]=0; q=deque([s])
    while q:
        u=q.popleft()
        for w in adj[u]:
            if d[w]<0: d[w]=d[u]+1; q.append(w)
    return d
D=[bfs(s) for s in range(n)]
print("connected:", all(x>=0 for x in D[0]))
de=[sum(1 for x in D[s] if x%2==0) for s in range(n)]
print("dist_even incl v:", de, "min", min(de), "argmin", [i for i in range(n) if de[i]==min(de)])
# gamma_t brute force
def tds(S):
    S=set(S); return all(adj[v]&S for v in range(n))
g=None
for k in range(1,n+1):
    if any(tds(S) for S in itertools.combinations(range(n),k)): g=k; break
print("gamma_t", g)
# lambda in complement: literal complement
cadj=[{j for j in range(n) if j!=i and j not in adj[i]} for i in range(n)]
def alpha(H, verts):
    verts=list(verts); best=0
    # brute force via recursion
    def rec(cand, size):
        nonlocal best
        best=max(best,size)
        for idx,x in enumerate(cand):
            rec([y for y in cand[idx+1:] if y not in H[x]], size+1)
    rec(verts,0); return best
lam=[alpha(cadj, cadj[v]) for v in range(n)]
M=max(lam); f=lam.count(M)
print("lambda_Gbar", lam, "max", M, "freq", f)
print("bound d+f =", min(de)+f, " gamma_t =", g, " violated:", g>min(de)+f)
print("excluding v: bound", min(de)-1+f)
# also: what if lambda computed in G (not complement)?
lamG=[alpha(adj, adj[v]) for v in range(n)]
MG=max(lamG); print("lambda_G", lamG, "freq", lamG.count(MG))
