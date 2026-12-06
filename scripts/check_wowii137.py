import itertools, sys
from functools import lru_cache
def run(n):
    pairs=list(itertools.combinations(range(n),2))
    best=None
    for mask in range(1<<len(pairs)):
        adj=[[False]*n for _ in range(n)]
        for k,(a,b) in enumerate(pairs):
            if mask>>k&1: adj[a][b]=adj[b][a]=True
        # connected
        seen={0};st=[0]
        while st:
            x=st.pop()
            for y in range(n):
                if adj[x][y] and y not in seen: seen.add(y);st.append(y)
        if len(seen)<n: continue
        # path: max induced path vertices
        P=1
        for r in range(n,1,-1):
            found=False
            for perm in itertools.permutations(range(n),r):
                if perm[0]>perm[-1]: continue
                ok=all(adj[perm[i]][perm[j]]==(abs(i-j)==1) for i in range(r) for j in range(i+1,r))
                if ok: found=True;break
            if found: P=r;break
        # path cover number of complement: min #paths partition, via DP on subsets: which subsets are traceable in complement
        cadj=[[ (not adj[i][j]) and i!=j for j in range(n)] for i in range(n)]
        trace=[False]*(1<<n)
        # ham path dp
        dp=[[False]*n for _ in range(1<<n)]
        for v in range(n): dp[1<<v][v]=True
        for S in range(1,1<<n):
            for v in range(n):
                if dp[S][v]:
                    trace[S]=True
                    for w in range(n):
                        if not S>>w&1 and cadj[v][w]: dp[S|1<<w][w]=True
        INF=99; f=[INF]*(1<<n); f[0]=0
        for S in range(1,1<<n):
            low=S&-S; T=S
            while T:
                if T&low and trace[T]: f[S]=min(f[S],f[S^T]+1)
                T=(T-1)&S
        p=f[(1<<n)-1]
        val=P*p
        if best is None or val<best[0]: best=(val,P,p,mask)
    return best
for n in range(1,int(sys.argv[1])+1): print(n,run(n))
