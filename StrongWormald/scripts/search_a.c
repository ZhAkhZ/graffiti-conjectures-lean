// Strong Wormald colouring solver for cubic graphs.
// Usage: sw MODE < graphfile   (graphfile: "n m" then m lines "u v"; several graphs may follow)
// MODE 2: order 2 mod 4: try every edge xy (x = first endpoint; colour swap makes orientation WLOG).
// MODE 0: order 0 mod 4: plain strong Wormald colouring.
// Prints for each graph: "SW <0|1> nodes" and if found the colouring.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 128
#define MAXM 192
int n, m, eu[MAXM], ev[MAXM];
int adj[MAXN][3], adje[MAXN][3], dg[MAXN];
int col[MAXM];             // -1 uncoloured, 0 W, 1 B, 2 removed (xy)
int deg[2][MAXN], ncol[MAXN], need[MAXN];
int oth[2][MAXN], plen[2][MAXN];
int cnt[2][MAXN];
int ecount[2], target;
int order[MAXM], norder;
long long nodes;
int X = -1, Y = -1;
int completeV(int w) { return ncol[w] == need[w]; }

// after colouring edge uv with colour c (merged c-path has ends a,b), detect newly completed paths
static int after_add(int c, int u, int v, int a, int b, int wasu, int wasv, int *rec, int *nrec) {
    if (completeV(a) && completeV(b)) {
        int L = plen[c][a];
        if (L < 2) return 0;
        cnt[c][L]++; rec[(*nrec)++] = c * 1000 + L;
    }
    int d = 1 - c;
    int cu = !wasu && completeV(u), cv = !wasv && completeV(v);
    if (cu && deg[d][u] == 1) {
        int o = oth[d][u];
        if (completeV(o)) { int L = plen[d][u]; if (L < 2) return 0; cnt[d][L]++; rec[(*nrec)++] = d * 1000 + L; }
    }
    if (cv && deg[d][v] == 1) {
        int o = oth[d][v];
        if (completeV(o) && !(cu && o == u)) { int L = plen[d][v]; if (L < 2) return 0; cnt[d][L]++; rec[(*nrec)++] = d * 1000 + L; }
    }
    return 1;
}

int found = 0;
void search(int idx) {
    nodes++;
    if (found) return;
    if (idx == norder) {
        for (int L = 0; L <= m; L++) if (cnt[0][L] != cnt[1][L]) return;
        found = 1; return;
    }
    int e = order[idx];
    int u = eu[e], v = ev[e];
    for (int c = 0; c < 2; c++) {
        if (found) return;
        if (ecount[c] >= target) continue;
        if (deg[c][u] >= 2 || deg[c][v] >= 2) continue;
        if (oth[c][u] == v) continue; // cycle
        int a = oth[c][u], b = oth[c][v];
        int sa_o = oth[c][a], sa_l = plen[c][a], sb_o = oth[c][b], sb_l = plen[c][b];
        int L = plen[c][u] + plen[c][v] + 1;
        oth[c][a] = b; oth[c][b] = a; plen[c][a] = L; plen[c][b] = L;
        deg[c][u]++; deg[c][v]++; ncol[u]++; ncol[v]++; col[e] = c; ecount[c]++;
        int rec[8], nrec = 0;
        int ok = after_add(c, u, v, a, b, 0, 0, rec, &nrec);
        if (ok) search(idx + 1);
        for (int i = 0; i < nrec; i++) cnt[rec[i] / 1000][rec[i] % 1000]--;
        ecount[c]--; col[e] = -1; ncol[u]--; ncol[v]--; deg[c][u]--; deg[c][v]--;
        oth[c][a] = sa_o; plen[c][a] = sa_l; oth[c][b] = sb_o; plen[c][b] = sb_l;
        if (found) { col[e] = c; return; }
    }
}

void init_state() {
    for (int v = 0; v < n; v++) {
        deg[0][v] = deg[1][v] = 0; ncol[v] = 0; need[v] = 3;
        for (int c = 0; c < 2; c++) { oth[c][v] = v; plen[c][v] = 0; }
    }
    memset(cnt, 0, sizeof cnt);
    ecount[0] = ecount[1] = 0;
    for (int e = 0; e < m; e++) col[e] = -1;
}

// BFS edge order starting from vertex s
void make_order(int s) {
    int seen[MAXM] = {0}, vs[MAXN] = {0}, q[MAXN], qh = 0, qt = 0;
    norder = 0; q[qt++] = s; vs[s] = 1;
    while (qh < qt) {
        int w = q[qh++];
        for (int i = 0; i < 3; i++) {
            int e = adje[w][i], z = adj[w][i];
            if (!seen[e] && col[e] == -1) { seen[e] = 1; order[norder++] = e; }
            if (!vs[z]) { vs[z] = 1; q[qt++] = z; }
        }
    }
    for (int e = 0; e < m; e++) if (!seen[e] && col[e] == -1) order[norder++] = e;
}

// colour edge forcibly (used for x/y pre-assignment); returns 0 on failure
int force(int e, int c) {
    int u = eu[e], v = ev[e];
    if (deg[c][u] >= 2 || deg[c][v] >= 2 || oth[c][u] == v) return 0;
    int a = oth[c][u], b = oth[c][v];
    int L = plen[c][u] + plen[c][v] + 1;
    oth[c][a] = b; oth[c][b] = a; plen[c][a] = L; plen[c][b] = L;
    deg[c][u]++; deg[c][v]++; ncol[u]++; ncol[v]++; col[e] = c; ecount[c]++;
    int rec[8], nrec = 0;
    return after_add(c, u, v, a, b, 0, 0, rec, &nrec);
}

int main(int argc, char **argv) {
    int mode = argc > 1 ? atoi(argv[1]) : 2;
    int verbose = argc > 2 ? atoi(argv[2]) : 1;
    int gi = 0;
    while (scanf("%d %d", &n, &m) == 2) {
        memset(dg, 0, sizeof dg);
        for (int e = 0; e < m; e++) {
            scanf("%d %d", &eu[e], &ev[e]);
            int u = eu[e], v = ev[e];
            adj[u][dg[u]] = v; adje[u][dg[u]++] = e;
            adj[v][dg[v]] = u; adje[v][dg[v]++] = e;
        }
        found = 0; nodes = 0;
        int fx = -1;
        if (mode == 0) {
            init_state(); target = m / 2;
            // WLOG edge 0 is W
            if (force(0, 0)) { make_order(eu[0]); search(0); }
        } else {
            target = (m - 1) / 2;
            for (int xy = 0; xy < m && !found; xy++) {
                init_state();
                X = eu[xy]; Y = ev[xy];
                col[xy] = 2; need[X] = 2; need[Y] = 2;
                int ok = 1;
                for (int i = 0; i < 3 && ok; i++) {
                    int e = adje[X][i]; if (e != xy) ok = force(e, 0);
                }
                for (int i = 0; i < 3 && ok; i++) {
                    int e = adje[Y][i]; if (e != xy) ok = force(e, 1);
                }
                if (!ok) continue;
                make_order(X);
                search(0);
                if (found) fx = xy;
            }
        }
        printf("graph %d SW %d nodes %lld", gi, found, nodes);
        if (found && verbose) {
            if (mode == 2) printf(" xy=%d(%d-%d)", fx, eu[fx], ev[fx]);
            printf(" col=");
            for (int e = 0; e < m; e++) printf("%c", col[e] == 0 ? 'W' : col[e] == 1 ? 'B' : '-');
        }
        printf("\n");
        fflush(stdout);
        gi++;
    }
    return 0;
}
