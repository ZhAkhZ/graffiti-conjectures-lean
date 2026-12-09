/* Independent exhaustive Strong Wormald (2 mod 4) checker, written separately from the Lean proof.
   Input: "n m" then m edges "u v". Tries every ordered pair (x,y) with xy an edge
   (no symmetry reduction), colours all other edges W(0)/B(1) by backtracking.
   Constraints checked: x has two W edges, y has two B edges, each colour max degree 2,
   acyclic per colour, no monochromatic component that is a single edge, equal multisets
   of path lengths (= isomorphism of linear forests, edge-induced).
   Usage: refsw file [stop_at_first] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 128
#define MAXM 256
int n, m, ea[MAXM], eb[MAXM], nbv[MAXN][3], nbe[MAXN][3], dg[MAXN];
int col[MAXM], degc[MAXN][2], cnt[MAXN];
int order[MAXM], no;
int X, Y, XY;
long long nodes = 0, found = 0;
int stopfirst = 1;
/* DSU per colour with undo */
int par[2][MAXN], sz[2][MAXN];
int ust[MAXM * 2][3], usp = 0;
int fnd(int c, int v) { while (par[c][v] != v) v = par[c][v]; return v; }
int sol[MAXM];

int other(int e, int v) { return ea[e] == v ? eb[e] : ea[e]; }

int short_at(int v) { /* v just complete: check single-edge components touching v */
  if (cnt[v] != dg[v]) return 0;
  for (int c = 0; c < 2; c++) {
    if (degc[v][c] != 1) continue;
    for (int j = 0; j < 3; j++) {
      int e = nbe[v][j];
      if (col[e] == c) {
        int u = nbv[v][j];
        if (cnt[u] == dg[u] && degc[u][c] == 1) return 1;
      }
    }
  }
  return 0;
}

int cmpint(const void *a, const void *b) { return *(int *)a - *(int *)b; }

int final_check(void) {
  int len[2][MAXN], np[2] = {0, 0};
  for (int c = 0; c < 2; c++) {
    int seen[MAXN] = {0};
    for (int v = 0; v < n; v++) {
      if (seen[v] || degc[v][c] == 0) continue;
      /* BFS component in colour c */
      int st[MAXN], sp = 0, nv = 0, ne2 = 0;
      st[sp++] = v; seen[v] = 1;
      while (sp) {
        int a = st[--sp]; nv++; ne2 += degc[a][c];
        for (int j = 0; j < 3; j++) {
          int e = nbe[a][j];
          if (col[e] == c && !seen[nbv[a][j]]) { seen[nbv[a][j]] = 1; st[sp++] = nbv[a][j]; }
        }
      }
      if (ne2 / 2 != nv - 1) return 0; /* not a tree (should not happen) */
      if (nv - 1 < 2) return 0;
      len[c][np[c]++] = nv - 1;
    }
  }
  if (np[0] != np[1]) return 0;
  qsort(len[0], np[0], sizeof(int), cmpint);
  qsort(len[1], np[1], sizeof(int), cmpint);
  for (int i = 0; i < np[0]; i++) if (len[0][i] != len[1][i]) return 0;
  return 1;
}

int rec(int idx) {
  nodes++;
  if (idx == no) {
    if (final_check()) {
      found++;
      memcpy(sol, col, sizeof(col));
      return stopfirst;
    }
    return 0;
  }
  int e = order[idx];
  int a = ea[e], b = eb[e];
  for (int c = 0; c < 2; c++) {
    if (degc[a][c] >= 2 || degc[b][c] >= 2) continue;
    /* x: non-xy edges must be W; y: non-xy edges must be B */
    if ((a == X || b == X) && c != 0) continue;
    if ((a == Y || b == Y) && c != 1) continue;
    int ra = fnd(c, a), rb = fnd(c, b);
    if (ra == rb) continue; /* cycle */
    if (sz[c][ra] > sz[c][rb]) { int t = ra; ra = rb; rb = t; }
    par[c][ra] = rb; sz[c][rb] += sz[c][ra];
    col[e] = c; degc[a][c]++; degc[b][c]++; cnt[a]++; cnt[b]++;
    int bad = short_at(a) || short_at(b);
    /* also neighbours whose status may now be decided: a single-edge comp a-b of colour c is caught above;
       other components are unaffected by completing a, b except via a or b themselves */
    if (!bad && rec(idx + 1)) return 1;
    col[e] = -1; degc[a][c]--; degc[b][c]--; cnt[a]--; cnt[b]--;
    sz[c][rb] -= sz[c][ra]; par[c][ra] = ra;
  }
  return 0;
}

int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r");
  if (argc > 2) stopfirst = atoi(argv[2]);
  if (fscanf(f, "%d %d", &n, &m) != 2) return 1;
  memset(dg, 0, sizeof(dg));
  for (int i = 0; i < m; i++) {
    if (fscanf(f, "%d %d", &ea[i], &eb[i]) != 2) return 1;
    int a = ea[i], b = eb[i];
    nbv[a][dg[a]] = b; nbe[a][dg[a]++] = i;
    nbv[b][dg[b]] = a; nbe[b][dg[b]++] = i;
  }
  for (int v = 0; v < n; v++) if (dg[v] != 3) { printf("not cubic at %d\n", v); return 1; }
  long long total = 0;
  for (int e0 = 0; e0 < m; e0++) {
    for (int orient = 0; orient < 2; orient++) {
      X = orient ? eb[e0] : ea[e0]; Y = orient ? ea[e0] : eb[e0]; XY = e0;
      for (int i = 0; i < m; i++) col[i] = -1;
      memset(degc, 0, sizeof(degc)); memset(cnt, 0, sizeof(cnt));
      for (int c = 0; c < 2; c++) for (int v = 0; v < n; v++) { par[c][v] = v; sz[c][v] = 1; }
      col[e0] = 2; cnt[X]++; cnt[Y]++;
      /* edge order: BFS over vertices from X, emitting incident uncoloured edges */
      int vis[MAXN] = {0}, q[MAXN], qh = 0, qt = 0, used[MAXM] = {0};
      used[e0] = 1; no = 0;
      q[qt++] = X; vis[X] = 1;
      while (qh < qt) {
        int v = q[qh++];
        for (int j = 0; j < 3; j++) {
          int e = nbe[v][j];
          if (!used[e]) { used[e] = 1; order[no++] = e; }
          if (!vis[nbv[v][j]]) { vis[nbv[v][j]] = 1; q[qt++] = nbv[v][j]; }
        }
      }
      if (no != m - 1) { printf("disconnected? ordered %d edges (adding rest)\n", no);
        for (int e = 0; e < m; e++) if (!used[e]) { used[e] = 1; order[no++] = e; } }
      long long before = found;
      rec(0);
      if (found > before) {
        printf("FOUND x=%d y=%d\n", X, Y);
        for (int i = 0; i < m; i++) printf("%d %d %c\n", ea[i], eb[i], sol[i] == 0 ? 'W' : sol[i] == 1 ? 'B' : '-');
        if (stopfirst) { printf("SW 1 nodes %lld\n", nodes); return 0; }
      }
      total++;
    }
  }
  printf("SW %lld nodes %lld\n", found, nodes);
  return 0;
}
