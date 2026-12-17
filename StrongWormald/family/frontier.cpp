// Exact decision of "has a Strong Wormald colouring" (order 2 mod 4, Definition 3.8) for ANY cubic graph,
// by dynamic programming over a vertex order (frontier method). Knows nothing about blocks or bridges.
// Vertices are processed one at a time; when v is processed all its still undecided edges are coloured.
// State: for each edge leaving the processed set: its colour, the length of the monochromatic path that contains
// it on the processed side, and which other cut edge (if any) is the other end of that path;
// plus the difference (white - black) of the numbers of finished paths of each length; plus whether xy is used.
// Usage: frontier graphfile     prints "SW 0" or "SW 1" and the largest number of states.
#include <bits/stdc++.h>
using namespace std;
struct Half { int e, c, len, mate; };   // c: 0 white, 1 black, 2 = xy seen from x (other end is y), 3 = xy seen from y
typedef vector<short> Key;
int n, m; vector<array<int,2>> E; vector<vector<int>> inc;
int main(int argc, char** argv) {
  ifstream f(argv[1]); f >> n >> m; E.resize(m); inc.resize(n);
  for (int i = 0; i < m; i++) { f >> E[i][0] >> E[i][1]; for (int j : {0,1}) inc[E[i][j]].push_back(i); }
  for (auto& x : inc) if (x.size() != 3) { puts("not cubic"); return 1; }
  if (n % 4 != 2) { puts("order not 2 mod 4"); return 1; }
  // greedy vertex order: smallest cut next (several starts, keep best)
  vector<int> best; long bestCost = LONG_MAX;
  for (int s = 0; s < n; s++) {
    vector<int> o; vector<char> in(n, 0); int v = s; long cost = 0; int cut = 0;
    for (int k = 0; k < n; k++) {
      in[v] = 1; o.push_back(v);
      for (int e : inc[v]) { int w = E[e][0]^E[e][1]^v; cut += in[w] ? -1 : 1; }
      cost += 1L << (2*min(cut, 25));
      int bv = -1, bs = 99;
      for (int w = 0; w < n; w++) if (!in[w]) { int a = 0; for (int e : inc[w]) a += in[E[e][0]^E[e][1]^w];
        if (a == 0 && cut > 0) continue; int sc = 3-2*a; if (sc < bs) { bs = sc; bv = w; } }
      v = bv;
    }
    if (cost < bestCost) { bestCost = cost; best = o; }
  }
  const int D = 64;
  // key layout: used, then 4 shorts per cut edge (sorted by edge id), then sparse diff (len, value)
  set<Key> cur; cur.insert(Key{0}); vector<int> cutE; vector<char> in(n, 0); size_t mx = 1;
  for (int v : best) {
    vector<int> oldE, newE; for (int e : inc[v]) { int w = E[e][0]^E[e][1]^v; (in[w] ? oldE : newE).push_back(e); }
    vector<int> nextCut; for (int e : cutE) if (!count(oldE.begin(), oldE.end(), e)) nextCut.push_back(e);
    for (int e : newE) nextCut.push_back(e); sort(nextCut.begin(), nextCut.end());
    set<Key> nxt;
    for (const Key& K : cur) {
      int used = K[0]; map<int, Half> H; size_t p = 1;
      for (int e : cutE) { H[e] = Half{e, K[p], K[p+1], K[p+2]}; p += 3; }
      map<int,int> diff; for (; p < K.size(); p += 2) diff[K[p]] = K[p+1];
      int k = newE.size(); int tot = 1; for (int i = 0; i < k; i++) tot *= 4;
      for (int z = 0; z < tot; z++) {
        vector<int> nc(k); int t = z; for (int i = 0; i < k; i++) { nc[i] = t % 4; t /= 4; }
        int cnt[2] = {0,0}, role = -1, xyc = 0, nu = used; bool ok = true;
        for (int e : oldE) { int c = H[e].c; if (c < 2) cnt[c]++; else { xyc++; role = c == 2 ? 1 : 0; } } // seen from x => v is y
        for (int c : nc) { if (c < 2) cnt[c]++; else { xyc++; role = c-2; nu++; } }                        // 2: v is x, 3: v is y
        if (xyc > 1 || nu > 1) continue;
        if (xyc == 1) { if (role == 0 ? cnt[0] != 2 : cnt[1] != 2) ok = false; }
        else if (cnt[0] > 2 || cnt[1] > 2) ok = false;
        if (!ok) continue;
        map<int, Half> G = H; map<int,int> d = diff;
        for (int i = 0; i < k; i++) G[newE[i]] = Half{newE[i], nc[i], nc[i] < 2 ? 1 : 0, -1};
        for (int c = 0; c < 2 && ok; c++) {
          vector<int> me; for (int e : inc[v]) if (G[e].c == c) me.push_back(e);
          auto isOld = [&](int e) { return count(oldE.begin(), oldE.end(), e) > 0; };
          // ends of the pieces meeting at v: old edge -> the mate cut edge or -1 (finished end); new edge -> itself
          if (me.size() == 1) { int e = me[0];
            if (isOld(e)) { int L = G[e].len, mt = G[e].mate;
              if (mt == -1) { if (L < 2) ok = false; else d[L] += c ? -1 : 1; } else { G[mt].mate = -1; G[mt].len = L; } }
          } else if (me.size() == 2) { int a = me[0], b = me[1];
            if (isOld(a) && isOld(b) && G[a].mate == b) { ok = false; break; }     // monochromatic cycle
            int L = G[a].len + G[b].len, A = isOld(a) ? G[a].mate : a, B = isOld(b) ? G[b].mate : b;
            if (A == -1 && B == -1) d[L] += c ? -1 : 1;
            else { if (A != -1) { G[A].len = L; G[A].mate = B; } if (B != -1) { G[B].len = L; G[B].mate = A; } }
          }
        }
        if (!ok) continue;
        Key R; R.push_back(nu);
        for (int e : nextCut) { R.push_back(G[e].c); R.push_back(G[e].len); R.push_back(G[e].mate); }
        for (auto& q : d) if (q.second) { R.push_back(q.first); R.push_back(q.second); }
        nxt.insert(R);
      }
    }
    in[v] = 1; cutE = nextCut; cur.swap(nxt); mx = max(mx, cur.size());
    if (cur.size() > 12000000) { printf("too many states\n"); return 2; }
  }
  printf("n=%d SW %d max_states=%zu final=%zu\n", n, (int)cur.count(Key{1}), mx, cur.size());
}
