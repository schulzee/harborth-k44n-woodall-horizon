// Exact C++ (-O3) Zero-Approximation Multi-Orbit Branch-and-Bound Certifier for K_{4,4,7} = 168.
//
// For each pinned K_{4,4} core orbit (rA[4], rB[4], x_mask) and each surviving weight 7-tuple
// ws = (w0 >= w1 >= ... >= w6) with exact pairwise lower bounds L[s][t] (from proved Phi_j1 / Phi_free
// and Track #1 c_{ij} >= 1) and exact disjoint suffix lower bounds sub_lb[d] on actual crossing sums
// sum_{d <= s < t <= 6} c_{st} (from proved K344_SPECS_BY_W1, TRI_UNC, min_cr_S, K_{4,4,4..6}, and
// Kleitman/Woodall Z(k,8)):
//
// Proves (or emits a candidate 7-rotation witness from the relaxation):
//   There exists NO drawing-compatible crossing vector c_{st} (0 <= s < t <= 6) and rotation 7-tuple
//   (x_0, ..., x_6) in Z_8^7 simultaneously satisfying:
//     (i)   a(x_s) <= 8 - w_s  for all s = 0..6,
//     (ii)  c_{st} >= max(d_Woodall(x_s, x_t), L[s][t])  for all 0 <= s < t <= 6,
//     (iii) sum_{d <= s < t <= 6} c_{st} >= sub_lb[d]  for all d = 0..6, and
//     (iv)  sum_{0 <= s < t <= 6} c_{st} < req_c.
//   (A returned WIT is only a candidate from the pairwise relaxation satisfying (i) and pairwise sum
//    < req_c, not necessarily a realizable drawing.)
//
// Soundness guarantees:
//   1. Exact integer arithmetic throughout (zero floating point).
//   2. Exact Aut(rA, rB, x_mask) subset of (S_4 x S_4) x Z_2 x {+1, -1} preserves a(x) and d_Woodall(x, y);
//      restricting slot 0 to minimum-index Aut-orbit representatives is 100% sound even combined with
//      pool_idx(x_{s-1}) <= pool_idx(x_s) on equal-weight blocks.
//   3. At every depth d, the three terms cur_d (edges in {0..d-1}), sum_{s>=d} inc[d][s][x_s]
//      (cross edges between {0..d-1} and {d..6}), and rem_int[d] (edges in {d..6}) partition E(K_7)
//      into three pairwise-disjoint edge sets (zero double counting).
//
// Input protocol (stdin):
//   First line: N_ORBS
//   For each orbit:
//     ORB orb_id w1 rA0 rA1 rA2 rA3 rB0 rB1 rB2 rB3 x_mask N_TUPLES
//     Repeated N_TUPLES times:
//       w0 w1 w2 w3 w4 w5 w6 req_c sub_lb0 sub_lb1 sub_lb2 sub_lb3 sub_lb4 sub_lb5 sub_lb6 L_01 L_02 ... L_56
//       (21 pairwise L values in lexicographic (s, t), 0 <= s < t <= 6)

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

static constexpr int NROT = 5040;
static array<array<uint8_t, 8>, NROT> PERMS, POS_MAP;
static array<int, NROT> REV_IDX;
static array<uint8_t, NROT> DIST_ID;
static int FACT[8] = {1, 1, 2, 6, 24, 120, 720, 5040};
static const int CYC4[6][4] = {{0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1}};
static const int PAIRS4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static int PAIR_IDX4[4][4];
static array<uint32_t, NROT> V_ORI_A, V_ORI_B;

static inline int perm_to_idx(const uint8_t p[8]) {
    int idx = 0, used = 0;
    for (int i = 1; i < 8; ++i) {
        int x = p[i] - 1;
        idx += __builtin_popcount(((1 << x) - 1) & ~used) * FACT[7 - i];
        used |= (1 << x);
    }
    return idx;
}

static void init_z8() {
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) PAIR_IDX4[i][j] = -1;
    for (int p = 0; p < 6; ++p) {
        PAIR_IDX4[PAIRS4[p][0]][PAIRS4[p][1]] = p;
        PAIR_IDX4[PAIRS4[p][1]][PAIRS4[p][0]] = p;
    }
    uint8_t p[8] = {0,1,2,3,4,5,6,7}; int cnt = 0;
    do {
        for (int i = 0; i < 8; ++i) { PERMS[cnt][i] = p[i]; POS_MAP[cnt][p[i]] = (uint8_t)i; }
        ++cnt;
    } while (next_permutation(p + 1, p + 8));
    for (int i = 0; i < NROT; ++i) {
        uint8_t rp[8] = {0,PERMS[i][7],PERMS[i][6],PERMS[i][5],PERMS[i][4],PERMS[i][3],PERMS[i][2],PERMS[i][1]};
        REV_IDX[i] = perm_to_idx(rp);
    }
    DIST_ID.fill(255); DIST_ID[0] = 0; queue<int> q; q.push(0);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (int pos = 0; pos < 8; ++pos) {
            uint8_t nxt[8]; for (int i = 0; i < 8; ++i) nxt[i] = PERMS[u][i];
            swap(nxt[pos], nxt[(pos + 1) & 7]);
            uint8_t canon[8];
            if (pos == 0 || pos == 7) {
                int z0 = 0; while (nxt[z0] != 0) ++z0;
                for (int i = 0; i < 8; ++i) canon[i] = nxt[(z0 + i) & 7];
            } else {
                for (int i = 0; i < 8; ++i) canon[i] = nxt[i];
            }
            int v = perm_to_idx(canon);
            if (DIST_ID[v] == 255) { DIST_ID[v] = DIST_ID[u] + 1; q.push(v); }
        }
    }
    for (int pi = 0; pi < NROT; ++pi) {
        const auto &pm = POS_MAP[pi]; uint32_t mA = 0, mB = 0;
        for (int a = 0; a < 4; ++a)
            for (int pr = 0; pr < 6; ++pr)
                if (((pm[4 + PAIRS4[pr][0]] - pm[a]) & 7) < ((pm[4 + PAIRS4[pr][1]] - pm[a]) & 7))
                    mA |= (1u << (a * 6 + pr));
        for (int b = 0; b < 4; ++b)
            for (int pr = 0; pr < 6; ++pr)
                if (((pm[PAIRS4[pr][0]] - pm[4 + b]) & 7) < ((pm[PAIRS4[pr][1]] - pm[4 + b]) & 7))
                    mB |= (1u << (b * 6 + pr));
        V_ORI_A[pi] = mA; V_ORI_B[pi] = mB;
    }
}

static inline int woodall_dist(int u, int v) {
    const auto &pm = POS_MAP[u]; const auto &rv = PERMS[REV_IDX[v]];
    uint8_t mapped[8], canon[8]; int z0 = 0;
    for (int i = 0; i < 8; ++i) { mapped[i] = pm[rv[i]]; if (mapped[i] == 0) z0 = i; }
    for (int i = 0; i < 8; ++i) canon[i] = mapped[(z0 + i) & 7];
    return DIST_ID[perm_to_idx(canon)];
}

static inline int ori_with_v(int cyc4_id, int slot, int x, int y) {
    int px = 0, py = 0;
    for (int i = 0; i < 4; ++i) { int v = CYC4[cyc4_id][(slot + i) & 3]; if (v == x) px = i; if (v == y) py = i; }
    return px < py;
}

static void compute_all_a(const int rA[4], const int rB[4], uint64_t x_mask, array<uint8_t, NROT> &a_out) {
    uint32_t oa_tab[4][4], ob_tab[4][4];
    for (int a = 0; a < 4; ++a) for (int s = 0; s < 4; ++s) {
        uint32_t m = 0;
        for (int p = 0; p < 6; ++p) if (ori_with_v(rA[a], s, PAIRS4[p][0], PAIRS4[p][1])) m |= (1u << p);
        oa_tab[a][s] = m;
    }
    for (int b = 0; b < 4; ++b) for (int s = 0; s < 4; ++s) {
        uint32_t m = 0;
        for (int p = 0; p < 6; ++p) if (ori_with_v(rB[b], s, PAIRS4[p][0], PAIRS4[p][1])) m |= (1u << p);
        ob_tab[b][s] = m;
    }
    unordered_map<uint64_t, vector<uint32_t>> sigA_map; sigA_map.reserve(256);
    for (int s0 = 0; s0 < 4; ++s0) for (int s1 = 0; s1 < 4; ++s1)
        for (int s2 = 0; s2 < 4; ++s2) for (int s3 = 0; s3 < 4; ++s3) {
            uint32_t oa[4] = {oa_tab[0][s0], oa_tab[1][s1], oa_tab[2][s2], oa_tab[3][s3]};
            uint32_t oA_24 = oa[0] | (oa[1] << 6) | (oa[2] << 12) | (oa[3] << 18);
            uint64_t sig = 0;
            for (int pA = 0; pA < 6; ++pA)
                sig |= (uint64_t(oa[PAIRS4[pA][0]] ^ oa[PAIRS4[pA][1]]) << (pA * 6));
            sig ^= x_mask ^ ((1ULL << 36) - 1ULL);
            sigA_map[sig].push_back(oA_24);
        }
    uint32_t sB_oB24[256]; uint64_t sB_sig[256]; int idxB = 0;
    for (int s0 = 0; s0 < 4; ++s0) for (int s1 = 0; s1 < 4; ++s1)
        for (int s2 = 0; s2 < 4; ++s2) for (int s3 = 0; s3 < 4; ++s3) {
            uint32_t ob[4] = {ob_tab[0][s0], ob_tab[1][s1], ob_tab[2][s2], ob_tab[3][s3]};
            sB_oB24[idxB] = ob[0] | (ob[1] << 6) | (ob[2] << 12) | (ob[3] << 18);
            uint64_t sig = 0;
            for (int pA = 0; pA < 6; ++pA) {
                uint32_t bb = 0;
                for (int pB = 0; pB < 6; ++pB)
                    if (((ob[PAIRS4[pB][0]] >> pA) ^ (ob[PAIRS4[pB][1]] >> pA)) & 1) bb |= (1u << pB);
                sig |= (uint64_t(bb) << (pA * 6));
            }
            sB_sig[idxB++] = sig;
        }
    for (int pi = 0; pi < NROT; ++pi) {
        uint32_t vA = V_ORI_A[pi], vB = V_ORI_B[pi];
        uint32_t ovb[4] = {vB & 63u, (vB >> 6) & 63u, (vB >> 12) & 63u, (vB >> 18) & 63u};
        uint64_t sig_ovB = 0;
        for (int pA = 0; pA < 6; ++pA) {
            uint32_t bb = 0;
            for (int pB = 0; pB < 6; ++pB)
                if (((ovb[PAIRS4[pB][0]] >> pA) ^ (ovb[PAIRS4[pB][1]] >> pA)) & 1) bb |= (1u << pB);
            sig_ovB |= (uint64_t(bb) << (pA * 6));
        }
        int best_m = 99;
        for (int ib = 0; ib < 256; ++ib) {
            auto it = sigA_map.find(sB_sig[ib] ^ sig_ovB);
            if (it == sigA_map.end()) continue;
            int cB = __builtin_popcount((~(sB_oB24[ib] ^ vB)) & 0xFFFFFFu);
            if (cB >= best_m) continue;
            for (uint32_t oA24 : it->second) {
                int tot = cB + __builtin_popcount((~(oA24 ^ vA)) & 0xFFFFFFu);
                if (tot < best_m) best_m = tot;
            }
        }
        a_out[pi] = (uint8_t)best_m;
    }
}

static inline int cyc4_id_of(const int seq[4]) {
    int z = 0; while (seq[z] != 0) ++z;
    int c[4] = {seq[z], seq[(z+1)&3], seq[(z+2)&3], seq[(z+3)&3]};
    for (int id = 0; id < 6; ++id)
        if (CYC4[id][1] == c[1] && CYC4[id][2] == c[2] && CYC4[id][3] == c[3]) return id;
    return -1;
}

struct CoreAut {
    uint8_t vmap[8]; // maps old vertex in {0..7} to new vertex in {0..7}
    bool mirror;
};

static vector<CoreAut> compute_core_auts(const int rA[4], const int rB[4], uint64_t x_mask) {
    // Check all 24 * 24 * 2 * 2 = 2304 elements of ((S_4 x S_4) x Z_2) x {+1, -1}
    vector<CoreAut> auts;
    int pA[4] = {0,1,2,3}, pB[4] = {0,1,2,3};
    // Pre-generate all 24 permutations of 0..3
    int P24[24][4], np = 0;
    do { for (int i = 0; i < 4; ++i) P24[np][i] = pA[i]; ++np; } while (next_permutation(pA, pA + 4));

    for (int swap_ab = 0; swap_ab < 2; ++swap_ab) {
        for (int mir = 0; mir < 2; ++mir) {
            for (int ia = 0; ia < 24; ++ia) {
                for (int ib = 0; ib < 24; ++ib) {
                    const int *fA = P24[ia]; // old A -> new A (or new B if swap)
                    const int *fB = P24[ib]; // old B -> new B (or new A if swap)
                    bool ok = true;
                    // Check vertex rotations
                    for (int a = 0; a < 4 && ok; ++a) {
                        int seq[4];
                        for (int k = 0; k < 4; ++k) {
                            int b = CYC4[rA[a]][mir ? (3 - k) : k];
                            seq[k] = fB[b];
                        }
                        int target = swap_ab ? rB[fA[a]] : rA[fA[a]];
                        if (cyc4_id_of(seq) != target) ok = false;
                    }
                    if (!ok) continue;
                    for (int b = 0; b < 4 && ok; ++b) {
                        int seq[4];
                        for (int k = 0; k < 4; ++k) {
                            int a = CYC4[rB[b]][mir ? (3 - k) : k];
                            seq[k] = fA[a];
                        }
                        int target = swap_ab ? rA[fB[b]] : rB[fB[b]];
                        if (cyc4_id_of(seq) != target) ok = false;
                    }
                    if (!ok) continue;
                    // Check x_mask invariance!
                    // bit (pa * 6 + pb) corresponds to pair PAIRS4[pa] in A and PAIRS4[pb] in B.
                    uint64_t new_mask = 0;
                    for (int pa = 0; pa < 6; ++pa) {
                        int a1 = PAIRS4[pa][0], a2 = PAIRS4[pa][1];
                        int na = PAIR_IDX4[fA[a1]][fA[a2]];
                        for (int pb = 0; pb < 6; ++pb) {
                            if (!((x_mask >> (pa * 6 + pb)) & 1ULL)) continue;
                            int b1 = PAIRS4[pb][0], b2 = PAIRS4[pb][1];
                            int nb = PAIR_IDX4[fB[b1]][fB[b2]];
                            int bit = swap_ab ? (nb * 6 + na) : (na * 6 + nb);
                            new_mask |= (1ULL << bit);
                        }
                    }
                    if (new_mask != x_mask) continue;
                    CoreAut ca;
                    ca.mirror = (mir != 0);
                    for (int a = 0; a < 4; ++a) ca.vmap[a] = (uint8_t)(swap_ab ? (4 + fA[a]) : fA[a]);
                    for (int b = 0; b < 4; ++b) ca.vmap[4 + b] = (uint8_t)(swap_ab ? fB[b] : (4 + fB[b]));
                    auts.push_back(ca);
                }
            }
        }
    }
    return auts;
}

static inline int apply_aut_rot(const CoreAut &aut, int pi) {
    uint8_t mapped[8], canon[8];
    int z0 = 0;
    for (int i = 0; i < 8; ++i) {
        int src = aut.mirror ? ((8 - i) & 7) : i;
        mapped[i] = aut.vmap[PERMS[pi][src]];
        if (mapped[i] == 0) z0 = i;
    }
    for (int i = 0; i < 8; ++i) canon[i] = mapped[(z0 + i) & 7];
    return perm_to_idx(canon);
}

struct TupleCert {
    int n_pool;
    vector<int> rots;
    vector<uint8_t> costs;
    vector<uint8_t> is_canon0; // 1 iff min pool index in its Aut(core)-orbit
    vector<uint8_t> D;         // flat n_pool * n_pool, max(woodall_dist, 1)

    int lim[7];
    bool same_prev[7];
    int L[7][7];
    int min_pair_d[7][7];
    int sub_lb[7]; // exact proved lower bound on internal edges of {d..6}
    int rem_int[7]; // max(sub_lb[d], sum_{d<=s<t} min_pair_d[s][t])
    int req_c;

    bool found_lt;
    int wit[7];
    int wit_c;
    long long nodes;
    int chosen[7];
    // inc[d][s][u] = sum_{k=0}^{d-1} max(D[chosen[k]][u], L[k][s]) for s = d..6, u < lim[s]
    vector<int> inc_buf; // size 8 * 7 * n_pool
    inline int* inc_ptr(int d, int s) { return &inc_buf[((d * 7) + s) * n_pool]; }

    void dfs(int d, int cur_d) {
        if (found_lt) return;
        ++nodes;

        if (d == 5) {
            const int *arr5 = inc_ptr(5, 5);
            const int *arr6 = inc_ptr(5, 6);
            int st5 = same_prev[5] ? chosen[4] : 0;
            int L5 = lim[5], L6 = lim[6];
            int min5 = 1000000, min6 = 1000000;
            for (int j = st5; j < L5; ++j) if (arr5[j] < min5) min5 = arr5[j];
            int st6_lo = same_prev[6] ? st5 : 0;
            for (int j = st6_lo; j < L6; ++j) if (arr6[j] < min6) min6 = arr6[j];
            int md56 = min_pair_d[5][6];
            if (cur_d + min5 + min6 + md56 >= req_c) return;
            int thr5 = req_c - cur_d - min6 - md56;
            int thr6 = req_c - cur_d - min5 - md56;
            int c5[NROT], n5 = 0;
            int c6[NROT], n6 = 0;
            for (int j = st5; j < L5; ++j) if (arr5[j] < thr5) c5[n5++] = j;
            for (int j = st6_lo; j < L6; ++j) if (arr6[j] < thr6) c6[n6++] = j;
            int L56 = L[5][6];
            for (int a = 0; a < n5; ++a) {
                int j1 = c5[a];
                int base = cur_d + arr5[j1];
                const uint8_t *Drow = &D[(size_t)j1 * n_pool];
                for (int b = 0; b < n6; ++b) {
                    int j2 = c6[b];
                    if (same_prev[6] && j2 < j1) continue;
                    int d56 = (int)Drow[j2];
                    if (d56 < L56) d56 = L56;
                    int tot = base + arr6[j2] + d56;
                    if (tot < req_c) {
                        found_lt = true;
                        for (int i = 0; i < 5; ++i) wit[i] = rots[chosen[i]];
                        wit[5] = rots[j1];
                        wit[6] = rots[j2];
                        wit_c = tot;
                        return;
                    }
                }
            }
            return;
        }

        // Compute min inc[d][s][j] for s = d..6
        int min_s[7];
        int sum_min_all = 0;
        for (int s = d; s < 7; ++s) {
            const int *arrs = inc_ptr(d, s);
            int st = (s == d && same_prev[d]) ? chosen[d - 1] : 0;
            int m = 1000000;
            int Ls = lim[s];
            for (int j = st; j < Ls; ++j) if (arrs[j] < m) m = arrs[j];
            if (m >= 1000000) return;
            min_s[s] = m;
            sum_min_all += m;
        }
        if (cur_d + sum_min_all + rem_int[d] >= req_c) return;

        int sum_min_next = sum_min_all - min_s[d];
        int cross_min_d = 0;
        for (int t = d + 1; t < 7; ++t) cross_min_d += min_pair_d[d][t];
        int thr_j = req_c - cur_d - sum_min_next - rem_int[d + 1] - cross_min_d;

        const int *arrd = inc_ptr(d, d);
        int start = same_prev[d] ? chosen[d - 1] : 0;
        int Ld = lim[d];
        for (int j = start; j < Ld; ++j) {
            if (d == 0 && !is_canon0[j]) continue;
            if (arrd[j] >= thr_j) continue;
            int nd = cur_d + arrd[j];
            chosen[d] = j;
            const uint8_t *Drow = &D[(size_t)j * n_pool];
            for (int s = d + 1; s < 7; ++s) {
                const int *src = inc_ptr(d, s);
                int *dst = inc_ptr(d + 1, s);
                int Ls = lim[s];
                int Lds = L[d][s];
                if (Lds <= 1) {
                    for (int u = 0; u < Ls; ++u) dst[u] = src[u] + (int)Drow[u];
                } else {
                    for (int u = 0; u < Ls; ++u) {
                        int dv = (int)Drow[u];
                        dst[u] = src[u] + (dv < Lds ? Lds : dv);
                    }
                }
            }
            dfs(d + 1, nd);
            if (found_lt) return;
        }
    }
};

struct Query {
    int ws[7];
    int req_c;
    int sub_lb[7];
    int L[7][7];
};

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_z8();

    int n_orbs;
    if (!(cin >> n_orbs)) return 0;
    for (int o = 0; o < n_orbs; ++o) {
        string tag;
        int orb_id, w1, rA[4], rB[4], n_tup;
        uint64_t x_mask;
        cin >> tag >> orb_id >> w1
            >> rA[0] >> rA[1] >> rA[2] >> rA[3]
            >> rB[0] >> rB[1] >> rB[2] >> rB[3]
            >> x_mask >> n_tup;
        vector<Query> qs(n_tup);
        int max_a_needed = 8;
        for (int ti = 0; ti < n_tup; ++ti) {
            for (int s = 0; s < 7; ++s) {
                cin >> qs[ti].ws[s];
                max_a_needed = max(max_a_needed, 8 - qs[ti].ws[s]);
            }
            cin >> qs[ti].req_c;
            for (int d = 0; d < 7; ++d) cin >> qs[ti].sub_lb[d];
            for (int s = 0; s < 7; ++s) qs[ti].L[s][s] = 12;
            for (int s = 0; s < 7; ++s)
                for (int t = s + 1; t < 7; ++t) {
                    int lv; cin >> lv;
                    qs[ti].L[s][t] = qs[ti].L[t][s] = lv;
                }
        }
        // Note: a[pi] is a sum of two 24-bit popcounts, so 0 <= a[pi] <= 48 always (no hidden cutoff).
        if (max_a_needed > 48) max_a_needed = 48;

        auto t_orb0 = chrono::steady_clock::now();
        array<uint8_t, NROT> a;
        compute_all_a(rA, rB, x_mask, a);
        vector<CoreAut> auts = compute_core_auts(rA, rB, x_mask);

        vector<int> pool;
        for (int i = 0; i < NROT; ++i) if (a[i] <= max_a_needed) pool.push_back(i);
        sort(pool.begin(), pool.end(), [&](int x, int y) { return a[x] != a[y] ? a[x] < a[y] : x < y; });
        int P = (int)pool.size();
        array<int, NROT> rot_to_pool;
        rot_to_pool.fill(-1);
        for (int i = 0; i < P; ++i) rot_to_pool[pool[i]] = i;

        TupleCert tc;
        tc.n_pool = P;
        tc.rots = pool;
        tc.costs.resize(P);
        tc.is_canon0.assign(P, 1);
        for (int i = 0; i < P; ++i) tc.costs[i] = a[pool[i]];
        // Mark canonical Aut-orbit representatives (minimum pool index in orbit)
        for (int i = 0; i < P; ++i) {
            if (!tc.is_canon0[i]) continue;
            for (const auto &aut : auts) {
                int jrot = apply_aut_rot(aut, pool[i]);
                int jp = rot_to_pool[jrot];
                if (jp > i) tc.is_canon0[jp] = 0;
                else if (jp >= 0 && jp < i) { tc.is_canon0[i] = 0; break; }
            }
        }
        tc.D.resize((size_t)P * P);
        for (int i = 0; i < P; ++i)
            for (int j = i; j < P; ++j) {
                uint8_t d = (uint8_t)max(woodall_dist(pool[i], pool[j]), 1);
                tc.D[(size_t)i * P + j] = d;
                tc.D[(size_t)j * P + i] = d;
            }
        tc.inc_buf.assign((size_t)8 * 7 * P, 0);

        int end_by_a[50];
        for (int v = 0; v <= 49; ++v) {
            int cnt = 0;
            while (cnt < P && tc.costs[cnt] <= v) ++cnt;
            end_by_a[v] = cnt;
        }

        int n_proved = 0, n_wit = 0;
        long long tot_nodes = 0;
        for (int ti = 0; ti < n_tup; ++ti) {
            const auto &q = qs[ti];
            bool empty_slot = false;
            for (int s = 0; s < 7; ++s) {
                int amax = 8 - q.ws[s];
                tc.lim[s] = (amax < 0) ? 0 : end_by_a[min(amax, 48)];
                if (tc.lim[s] == 0) empty_slot = true;
                tc.same_prev[s] = (s > 0 && q.ws[s] == q.ws[s - 1]);
            }
            if (empty_slot) { ++n_proved; continue; }
            for (int s = 0; s < 7; ++s)
                for (int t = 0; t < 7; ++t) tc.L[s][t] = q.L[s][t];
            for (int s = 0; s < 7; ++s) {
                for (int t = s + 1; t < 7; ++t) {
                    int md = 99;
                    int Ls = tc.lim[s], Lt = tc.lim[t], Lst = tc.L[s][t];
                    for (int i = 0; i < Ls; ++i) {
                        const uint8_t *ri = &tc.D[(size_t)i * P];
                        for (int j = 0; j < Lt; ++j) {
                            int dv = (int)ri[j];
                            if (dv < Lst) dv = Lst;
                            if (dv < md) { md = dv; if (md == Lst) break; }
                        }
                        if (md == Lst) break;
                    }
                    tc.min_pair_d[s][t] = tc.min_pair_d[t][s] = md;
                }
            }
            for (int d = 0; d < 7; ++d) {
                int rp = 0;
                for (int s = d; s < 7; ++s)
                    for (int t = s + 1; t < 7; ++t) rp += tc.min_pair_d[s][t];
                tc.sub_lb[d] = q.sub_lb[d];
                tc.rem_int[d] = max(q.sub_lb[d], rp);
            }
            tc.req_c = q.req_c;
            tc.found_lt = false;
            tc.nodes = 0;
            for (int s = 0; s < 7; ++s) {
                int *p0 = tc.inc_ptr(0, s);
                fill(p0, p0 + tc.lim[s], 0);
            }
            tc.dfs(0, 0);
            tot_nodes += tc.nodes;
            if (tc.found_lt) {
                ++n_wit;
                cout << "WIT orb=" << orb_id << " ti=" << ti << " ws=";
                for (int s = 0; s < 7; ++s) cout << (s ? "," : "") << q.ws[s];
                cout << " wit_c=" << tc.wit_c << " req=" << q.req_c << " rots=";
                for (int s = 0; s < 7; ++s) cout << (s ? "," : "") << tc.wit[s];
                cout << "\n";
            } else {
                ++n_proved;
            }
        }
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t_orb0).count();
        cout << "ORB_DONE orb=" << orb_id << " w1=" << w1 << " aut=" << auts.size()
             << " pool=" << P << " proved=" << n_proved << "/" << n_tup
             << " wit=" << n_wit << " nodes=" << tot_nodes << " ms=" << ms << "\n" << flush;
    }
    return 0;
}
