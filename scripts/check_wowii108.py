import itertools, collections
g6='R?A??ABAoW@_B?_Bn@ro[]B`o_B`??'
data=[ord(c)-63 for c in g6]
n=data[0]; bits=[]
for d in data[1:]:
    for k in range(5,-1,-1): bits.append((d>>k)&1)
adj=[set() for _ in range(n)]; idx=0
for j in range(1,n):
    for i in range(j):
        if bits[idx]: adj[i].add(j); adj[j].add(i)
        idx+=1
# compare to Lean masks
masks=[8480, 507904, 507904, 507904, 122368, 7169, 768, 768, 393409, 208, 122928, 122928, 122928, 7169, 7198, 7198, 7198, 270, 270]
ladj=[{j for j in range(19) if (masks[i]>>j)&1} for i in range(19)]
print("n",n,"g6 matches lean masks:",ladj==adj)
A=ladj
# all independent sets brute force via enumeration of all subsets (2^19=524k)
best=0; maxsets=[]
nb=[sum(1<<j for j in A[i]) for i in range(n)]
for m in range(1<<n):
    ok=True; x=m
    while x:
        i=(x&-x).bit_length()-1
        if nb[i]&m: ok=False;break
        x&=x-1
    if not ok: continue
    c=bin(m).count('1')
    if c>best: best=c; maxsets=[m]
    elif c==best: maxsets.append(m)
core=(1<<n)-1
for m in maxsets: core&=m
print("alpha",best,"#maxIS",len(maxsets),"core",bin(core).count('1'))
# BFS
def bfs(s):
    d={s:0};q=collections.deque([s])
    while q:
        u=q.popleft()
        for w in A[u]:
            if w not in d: d[w]=d[u]+1;q.append(w)
    return d
ev=[]
for v in range(n):
    d=bfs(v); assert len(d)==n
    ev.append(sum(1 for u in d if d[u]%2==0))
print("connected True, evens",ev,"max",max(ev))
print("RHS",max(ev)+2*(bin(core).count('1')//3))
