// Exact C++ (-O3) Pure-Integer Two-Stage Certifier for K_{4,4,9} = 268 (F = 0..8).
//
// Stage 0 (--verify-psd):
//   Exhaustively verifies in exact __int128 arithmetic over all 5040*5041/2 = 12,703,320
//   unordered rotation pairs (u <= v) that the integer Gram matrix Q = B_int * B_int^T
//   (B_int in Z^{5040 x 169}, automatically PSD by construction: y^T Q y = ||B_int^T y||_2^2 >= 0)
//   satisfies the entrywise bound:
//       Q[u, v] <= M_PSD * max(d_Woodall(u, v), 1)   for ALL 0 <= u, v < 5040,
//   with explicit checked entry/range bounds (|B_int| <= MAX_B_ENTRY, 0 < M_PSD <= MAX_M_PSD,
//   |Q[u,v]| <= INT32_MAX, max_diag <= 12 * M_PSD) ensuring zero overflow anywhere downstream.
//
// Stage 1 (Exact __int128 PSD/QP Dual Orbit Closure):
//   For a core orbit (rA[4], rB[4], x_mask) with X_AB = 4 + F, uses float Frank-Wolfe strictly as
//   an untrusted hint to propose (ln/ld, v_int in Z^169), then verifies in 100% exact __int128
//   arithmetic over all 5,040 rotations that:
//       X_AB + sum_{i=0}^8 a(x_i) + max(192, sum_{0<=i<j<9} max(d_Woodall(x_i, x_j), 1)) >= 268
//   holds for EVERY 9-tuple (x_0, ..., x_8) in Z_8^9 simultaneously (zero tuple enumeration, zero B&B).
//
// Stage 2 (Exact Integer 9-Vertex Star-Level Rotation Branch-and-Bound):
//   For orbits not closed by Stage 1 and each surviving weight 9-tuple ws = (w0 >= ... >= w8) with
//   exact pairwise lower bounds L[s][t] (from proved Phi_j1 / Phi_free and c_{ij} >= 1), exact
//   integer-dual suffix bounds sub_lb[0..8], and exact integer-dual prefix bounds pre_lb[0..9]:
//   Proves (or emits a candidate 9-rotation relaxation witness) that there exists NO drawing-compatible
//   crossing vector c_{st} (0 <= s < t <= 8) and rotation 9-tuple (x_0, ..., x_8) in Z_8^9 satisfying:
//     (i)   a(x_s) <= 8 - w_s  for all s = 0..8,
//     (ii)  c_{st} >= max(d_Woodall(x_s, x_t), L[s][t])  for all 0 <= s < t <= 8,
//     (iii) sum_{0 <= s < t < d} c_{st} >= pre_lb[d]  and  sum_{d <= s < t <= 8} c_{st} >= sub_lb[d],
//     (iv)  sum_{0 <= s < t <= 8} c_{st} < req_c.
//
// Soundness guarantees:
//   1. ZERO floating-point trust: every Stage-1 closure and every Stage-2 PSD prune is verified in
//      100% exact __int128 integer arithmetic against Q = B_int * B_int^T <= M_PSD * D_{8,>=1} (entrywise).
//   2. Exact Aut(rA, rB, x_mask) subset ((S_4 x S_4) x Z_2) x {+1, -1} preserves a(x) and d_Woodall;
//      restricting slot 0 to minimum-index Aut-orbit representatives + monotonic pool indices on
//      equal-weight blocks (st_s[s] = chosen[d-1] whenever ws[s] == ws[d-1]) is 100% sound.
//   3. At every depth d, {0..d-1}, {0..d-1} x {d..8}, and {d..8} partition E(K_9) into three
//      pairwise-disjoint edge sets, so cur_lb[d+1] = max(cur_lb[d] + arr_d[x_d], pre_lb[d+1])
//      is an exact inductive lower bound on C({0..d}) with zero double counting.
//   4. Zero hidden rotation-cost cap: 0 <= a[pi] <= 48 for every valid insertion assignment
//      (sentinel 99 denotes an unavailable insertion assignment); end_by_a[0..49] covers full [0..48].

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

static constexpr int NROT = 5040;
static constexpr int K = 9;
static constexpr int RANK = 169;
static constexpr int INF = 1000000;
static constexpr int MAX_PQ = 2400;
static constexpr int64_t MAX_B_ENTRY = 65536LL;          // Checked on every B_int entry at load time
static constexpr int64_t MAX_M_PSD = 100000000LL;        // Checked on M_PSD (actual ~1.68e7)
static constexpr int64_t MAX_V1_ENTRY = 1000000000000LL; // Checked on Stage-1 untrusted hint v_int
static int64_t M_PSD = 16783032LL;

static array<array<uint8_t, 8>, NROT> PERMS, POS_MAP;
static array<int, NROT> REV_IDX;
static array<uint8_t, NROT> DIST_ID;
static int FACT[8] = {1, 1, 2, 6, 24, 120, 720, 5040};
static const int CYC4[6][4] = {{0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1}};
static const int PAIRS4[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static int PAIR_IDX4[4][4];
static array<uint32_t, NROT> V_ORI_A, V_ORI_B;

static vector<int32_t> BINT_T;
static vector<double> BDBL_T;
static float PROW0[NROT];

static inline int perm_to_idx(const uint8_t p[8]) {
    int idx = 0, used = 0;
    for (int i = 1; i < 8; ++i) {
        int x = p[i] - 1;
        idx += __builtin_popcount(((1 << x) - 1) & ~used) * FACT[7 - i];
        used |= (1 << x);
    }
    return idx;
}

static void init_z8(const string &bint_path, const string &prow0_path, bool load_prow0) {
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) PAIR_IDX4[i][j] = -1;
    for (int p = 0; p < 6; ++p) PAIR_IDX4[PAIRS4[p][0]][PAIRS4[p][1]] = PAIR_IDX4[PAIRS4[p][1]][PAIRS4[p][0]] = p;
    uint8_t p[8] = {0,1,2,3,4,5,6,7}; int cnt = 0;
    do { for (int i=0;i<8;++i){PERMS[cnt][i]=p[i]; POS_MAP[cnt][p[i]]=(uint8_t)i;} ++cnt; } while (next_permutation(p+1,p+8));
    for (int i=0;i<NROT;++i){ uint8_t rp[8]={0,PERMS[i][7],PERMS[i][6],PERMS[i][5],PERMS[i][4],PERMS[i][3],PERMS[i][2],PERMS[i][1]}; REV_IDX[i]=perm_to_idx(rp); }
    DIST_ID.fill(255); DIST_ID[0]=0; queue<int> q; q.push(0);
    while(!q.empty()){
        int u=q.front(); q.pop();
        for(int pos=0;pos<8;++pos){
            uint8_t nxt[8]; for(int i=0;i<8;++i) nxt[i]=PERMS[u][i]; swap(nxt[pos], nxt[(pos+1)&7]);
            uint8_t canon[8];
            if(pos==0||pos==7){ int z0=0; while(nxt[z0]!=0) ++z0; for(int i=0;i<8;++i) canon[i]=nxt[(z0+i)&7]; }
            else for(int i=0;i<8;++i) canon[i]=nxt[i];
            int v=perm_to_idx(canon); if(DIST_ID[v]==255){ DIST_ID[v]=DIST_ID[u]+1; q.push(v); }
        }
    }
    for (int pi = 0; pi < NROT; ++pi) {
        const auto &pm = POS_MAP[pi]; uint32_t mA = 0, mB = 0;
        for (int a = 0; a < 4; ++a) for (int pr = 0; pr < 6; ++pr)
            if (((pm[4 + PAIRS4[pr][0]] - pm[a]) & 7) < ((pm[4 + PAIRS4[pr][1]] - pm[a]) & 7)) mA |= (1u << (a * 6 + pr));
        for (int b = 0; b < 4; ++b) for (int pr = 0; pr < 6; ++pr)
            if (((pm[PAIRS4[pr][0]] - pm[4 + b]) & 7) < ((pm[PAIRS4[pr][1]] - pm[4 + b]) & 7)) mB |= (1u << (b * 6 + pr));
        V_ORI_A[pi] = mA; V_ORI_B[pi] = mB;
    }
    BINT_T.resize((size_t)NROT * RANK);
    FILE *f = fopen(bint_path.c_str(), "rb");
    if (!f || fread(BINT_T.data(), sizeof(int32_t), BINT_T.size(), f) != BINT_T.size()) {
        cerr << "Failed to read BINT_T from " << bint_path << "\n"; exit(1);
    }
    fclose(f);
    for (size_t i = 0; i < BINT_T.size(); ++i) {
        if (BINT_T[i] < -MAX_B_ENTRY || BINT_T[i] > MAX_B_ENTRY) {
            cerr << "BINT_T entry out of checked safe bound [-" << MAX_B_ENTRY << ", " << MAX_B_ENTRY << "]\n";
            exit(1);
        }
    }
    if (load_prow0) {
        if (M_PSD <= 0 || M_PSD > MAX_M_PSD) {
            cerr << "M_PSD out of checked safe range (0, " << MAX_M_PSD << "]: " << M_PSD << "\n";
            exit(1);
        }
        FILE *fp = fopen(prow0_path.c_str(), "rb");
        if (!fp || fread(PROW0, sizeof(float), NROT, fp) != NROT) {
            cerr << "Failed to read PROW0 from " << prow0_path << "\n"; exit(1);
        }
        fclose(fp);
    }
    BDBL_T.resize((size_t)NROT * RANK);
    double inv_s = (M_PSD > 0) ? (1.0 / sqrt((double)M_PSD)) : 1.0;
    for (size_t i = 0; i < BINT_T.size(); ++i) BDBL_T[i] = (double)BINT_T[i] * inv_s;
}

static inline int rel_perm(int u, int v) {
    const auto &pm = POS_MAP[u]; const auto &pv = PERMS[v];
    uint8_t mapped[8], canon[8]; int z0 = 0;
    for (int i=0;i<8;++i){ mapped[i]=pm[pv[i]]; if(mapped[i]==0) z0=i; }
    for (int i=0;i<8;++i) canon[i]=mapped[(z0+i)&7];
    return perm_to_idx(canon);
}
static inline int woodall_dist(int u, int v) { return DIST_ID[rel_perm(u, REV_IDX[v])]; }

static int verify_psd_exhaustive() {
    auto t0 = chrono::steady_clock::now();
    __int128 max_req_m = 0, max_q = -((__int128)1 << 120), min_q = ((__int128)1 << 120), max_diag = 0;
    int64_t pairs = 0;
    // Accumulate every dot product Q[i,j] = B_int[i] . B_int[j] in exact __int128
    // (|B_int| <= 65536 already checked in init_z8 => |q| <= 169 * 65536^2 ~ 7.26e11 << 2^127).
    for (int i = 0; i < NROT; ++i) {
        const int32_t *bi = &BINT_T[(size_t)i * RANK];
        for (int j = i; j < NROT; ++j) {
            const int32_t *bj = &BINT_T[(size_t)j * RANK];
            __int128 q = 0;
            for (int k = 0; k < RANK; ++k) q += (__int128)bi[k] * (__int128)bj[k];
            __int128 d = woodall_dist(i, j);
            if (d < 1) d = 1;
            if (q > 0) {
                __int128 rm = (q + d - 1) / d;
                if (rm > max_req_m) max_req_m = rm;
            }
            if (q > max_q) max_q = q;
            if (q < min_q) min_q = q;
            if (i == j && q > max_diag) max_diag = q;
            ++pairs;
        }
    }
    bool bounds_ok = (max_req_m > 0 && max_req_m <= (__int128)MAX_M_PSD &&
                      max_q <= (__int128)2147483647LL && min_q >= -(__int128)2147483647LL &&
                      max_diag <= (__int128)12 * max_req_m);
    // Also exhaustively verify the antipodal triangle inequality on anchor 0 (S_8-transitive!)
    int phi0[NROT], psi0[NROT];
    for (int u = 0; u < NROT; ++u) { phi0[u] = woodall_dist(u, REV_IDX[0]); psi0[u] = woodall_dist(u, 0); }
    int64_t anti_fails = 0;
    for (int u = 0; u < NROT; ++u)
        for (int v = u; v < NROT; ++v) {
            int d = woodall_dist(u, v);
            if (d < 12 - phi0[u] - phi0[v] || d < 12 - psi0[u] - psi0[v]) ++anti_fails;
        }
    double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
    cout << "PSD_VERIFY pairs=" << pairs
         << " computed_M_PSD=" << (long long)max_req_m
         << " entry_dom_pass=" << (bounds_ok ? 1 : 0)
         << " max_diag=" << (long long)max_diag
         << " q_min=" << (long long)min_q
         << " q_max=" << (long long)max_q
         << " anti_fails=" << anti_fails
         << " ms=" << ms << "\n";
    return (bounds_ok && anti_fails == 0) ? 0 : 1;
}

static inline int ori_with_v(int cyc4_id, int slot, int x, int y) {
    int px = 0, py = 0;
    for (int i = 0; i < 4; ++i) { int v = CYC4[cyc4_id][(slot + i) & 3]; if (v == x) px = i; if (v == y) py = i; }
    return px < py;
}
static void compute_all_a(const int rA[4], const int rB[4], uint64_t x_mask, array<uint8_t, NROT> &a_out) {
    uint32_t oa_tab[4][4], ob_tab[4][4];
    for (int a=0;a<4;++a) for (int s=0;s<4;++s){ uint32_t m=0; for(int p=0;p<6;++p) if(ori_with_v(rA[a],s,PAIRS4[p][0],PAIRS4[p][1])) m|=(1u<<p); oa_tab[a][s]=m; }
    for (int b=0;b<4;++b) for (int s=0;s<4;++s){ uint32_t m=0; for(int p=0;p<6;++p) if(ori_with_v(rB[b],s,PAIRS4[p][0],PAIRS4[p][1])) m|=(1u<<p); ob_tab[b][s]=m; }
    unordered_map<uint64_t, vector<uint32_t>> sigA_map; sigA_map.reserve(256);
    for(int s0=0;s0<4;++s0) for(int s1=0;s1<4;++s1) for(int s2=0;s2<4;++s2) for(int s3=0;s3<4;++s3){
        uint32_t oa[4]={oa_tab[0][s0],oa_tab[1][s1],oa_tab[2][s2],oa_tab[3][s3]};
        uint32_t oA_24=oa[0]|(oa[1]<<6)|(oa[2]<<12)|(oa[3]<<18);
        uint64_t sig=0; for(int pA=0;pA<6;++pA) sig|=(uint64_t(oa[PAIRS4[pA][0]]^oa[PAIRS4[pA][1]])<<(pA*6));
        sig^=x_mask^((1ULL<<36)-1ULL); sigA_map[sig].push_back(oA_24);
    }
    uint32_t sB_oB24[256]; uint64_t sB_sig[256]; int idxB=0;
    for(int s0=0;s0<4;++s0) for(int s1=0;s1<4;++s1) for(int s2=0;s2<4;++s2) for(int s3=0;s3<4;++s3){
        uint32_t ob[4]={ob_tab[0][s0],ob_tab[1][s1],ob_tab[2][s2],ob_tab[3][s3]};
        sB_oB24[idxB]=ob[0]|(ob[1]<<6)|(ob[2]<<12)|(ob[3]<<18);
        uint64_t sig=0; for(int pA=0;pA<6;++pA){ uint32_t bb=0; for(int pB=0;pB<6;++pB) if(((ob[PAIRS4[pB][0]]>>pA)^(ob[PAIRS4[pB][1]]>>pA))&1) bb|=(1u<<pB); sig|=(uint64_t(bb)<<(pA*6)); }
        sB_sig[idxB++]=sig;
    }
    for(int pi=0;pi<NROT;++pi){
        uint32_t vA=V_ORI_A[pi], vB=V_ORI_B[pi];
        uint32_t ovb[4]={vB&63u,(vB>>6)&63u,(vB>>12)&63u,(vB>>18)&63u};
        uint64_t sig_ovB=0; for(int pA=0;pA<6;++pA){ uint32_t bb=0; for(int pB=0;pB<6;++pB) if(((ovb[PAIRS4[pB][0]]>>pA)^(ovb[PAIRS4[pB][1]]>>pA))&1) bb|=(1u<<pB); sig_ovB|=(uint64_t(bb)<<(pA*6)); }
        int best_m=99;
        for(int ib=0;ib<256;++ib){
            auto it=sigA_map.find(sB_sig[ib]^sig_ovB);
            if(it==sigA_map.end()) continue;
            int cB=__builtin_popcount((~(sB_oB24[ib]^vB))&0xFFFFFFu);
            if(cB>=best_m) continue;
            for(uint32_t oA24 : it->second){ int tot=cB+__builtin_popcount((~(oA24^vA))&0xFFFFFFu); if(tot<best_m) best_m=tot; }
        }
        a_out[pi]=(uint8_t)best_m;
    }
}
static inline int cyc4_id_of(const int seq[4]) {
    int z = 0; while (seq[z] != 0) ++z;
    int c[4] = {seq[z], seq[(z+1)&3], seq[(z+2)&3], seq[(z+3)&3]};
    for (int id = 0; id < 6; ++id)
        if (CYC4[id][1] == c[1] && CYC4[id][2] == c[2] && CYC4[id][3] == c[3]) return id;
    return -1;
}
struct CoreAut { uint8_t vmap[8]; bool mirror; };
static vector<CoreAut> compute_core_auts(const int rA[4], const int rB[4], uint64_t x_mask) {
    vector<CoreAut> auts;
    int pA[4] = {0,1,2,3}, P24[24][4], np = 0;
    do { for (int i = 0; i < 4; ++i) P24[np][i] = pA[i]; ++np; } while (next_permutation(pA, pA + 4));
    for (int swap_ab = 0; swap_ab < 2; ++swap_ab)
        for (int mir = 0; mir < 2; ++mir)
            for (int ia = 0; ia < 24; ++ia)
                for (int ib = 0; ib < 24; ++ib) {
                    const int *fA = P24[ia], *fB = P24[ib]; bool ok = true;
                    for (int a = 0; a < 4 && ok; ++a) { int seq[4]; for (int k = 0; k < 4; ++k) seq[k] = fB[CYC4[rA[a]][mir ? (3 - k) : k]]; if (cyc4_id_of(seq) != (swap_ab ? rB[fA[a]] : rA[fA[a]])) ok = false; }
                    if (!ok) continue;
                    for (int b = 0; b < 4 && ok; ++b) { int seq[4]; for (int k = 0; k < 4; ++k) seq[k] = fA[CYC4[rB[b]][mir ? (3 - k) : k]]; if (cyc4_id_of(seq) != (swap_ab ? rA[fB[b]] : rB[fB[b]])) ok = false; }
                    if (!ok) continue;
                    uint64_t new_mask = 0;
                    for (int pa = 0; pa < 6; ++pa) { int na = PAIR_IDX4[fA[PAIRS4[pa][0]]][fA[PAIRS4[pa][1]]];
                        for (int pb = 0; pb < 6; ++pb) { if (!((x_mask >> (pa * 6 + pb)) & 1ULL)) continue;
                            int nb = PAIR_IDX4[fB[PAIRS4[pb][0]]][fB[PAIRS4[pb][1]]];
                            new_mask |= (1ULL << (swap_ab ? (nb * 6 + na) : (na * 6 + nb)));
                        }
                    }
                    if (new_mask != x_mask) continue;
                    CoreAut ca; ca.mirror = (mir != 0);
                    for (int a = 0; a < 4; ++a) ca.vmap[a] = (uint8_t)(swap_ab ? (4 + fA[a]) : fA[a]);
                    for (int b = 0; b < 4; ++b) ca.vmap[4 + b] = (uint8_t)(swap_ab ? fB[b] : (4 + fB[b]));
                    auts.push_back(ca);
                }
    return auts;
}
static inline int apply_aut_rot(const CoreAut &aut, int pi) {
    uint8_t mapped[8], canon[8]; int z0 = 0;
    for (int i = 0; i < 8; ++i) { int src = aut.mirror ? ((8 - i) & 7) : i; mapped[i] = aut.vmap[PERMS[pi][src]]; if (mapped[i] == 0) z0 = i; }
    for (int i = 0; i < 8; ++i) canon[i] = mapped[(z0 + i) & 7];
    return perm_to_idx(canon);
}

static bool certify_stage1_exact_int(const array<uint8_t, NROT> &a, int X_AB) {
    int min_a = 99, u0 = 0;
    for (int u = 0; u < NROT; ++u) if (a[u] < min_a) { min_a = a[u]; u0 = u; }
    if (X_AB + 9 * min_a + 192 >= 268) return true;

    static const int LN_LIST[8] = {25, 40, 55, 70, 85, 100, 15, 32};
    static constexpr int64_t LD = 100, S = 1000;
    double z[RANK], dz[RANK];
    for (int li = 0; li < 8; ++li) {
        int64_t ln = LN_LIST[li]; double lam = (double)ln / (double)LD;
        const double *bu0 = &BDBL_T[(size_t)u0 * RANK];
        for (int k = 0; k < RANK; ++k) z[k] = 9.0 * bu0[k];
        double ay = 9.0 * a[u0];
        bool hint_closed = false;
        for (int it = 0; it < 70; ++it) {
            int best_u = 0; double min_g = 1e18;
            for (int u = 0; u < NROT; ++u) {
                const double *bu = &BDBL_T[(size_t)u * RANK];
                double dot = 0.0; for (int k = 0; k < RANK; ++k) dot += z[k] * bu[k];
                double g = (double)a[u] + lam * dot;
                if (g < min_g) { min_g = g; best_u = u; }
            }
            double zz = 0.0; for (int k = 0; k < RANK; ++k) zz += z[k] * z[k];
            double lb = (double)X_AB + (1.0 - lam) * 192.0 - lam * (0.5 * zz + 54.0) + 9.0 * min_g;
            if (lb > 267.02) { hint_closed = true; break; }
            const double *bu = &BDBL_T[(size_t)best_u * RANK];
            double denom = 0.0, zdz = 0.0;
            for (int k = 0; k < RANK; ++k) { dz[k] = 9.0 * bu[k] - z[k]; denom += dz[k] * dz[k]; zdz += z[k] * dz[k]; }
            denom *= lam; if (denom <= 1e-12) break;
            double da = 9.0 * a[best_u] - ay;
            double num = -(da + lam * zdz); if (num <= 0.0) break;
            double step = min(1.0, num / denom);
            for (int k = 0; k < RANK; ++k) z[k] += step * dz[k];
            ay += step * da;
        }
        if (hint_closed) {
            double scale_v = (double)S * sqrt((double)M_PSD);
            int64_t v_int[RANK]; __int128 v_norm2 = 0;
            bool hint_safe = true;
            for (int k = 0; k < RANK; ++k) {
                double zv = z[k] * scale_v;
                if (!isfinite(zv) || fabs(zv) > (double)MAX_V1_ENTRY) { hint_safe = false; break; }
                v_int[k] = (int64_t)llround(zv);
                if (v_int[k] < -MAX_V1_ENTRY || v_int[k] > MAX_V1_ENTRY) { hint_safe = false; break; }
                v_norm2 += (__int128)v_int[k] * (__int128)v_int[k];
            }
            if (!hint_safe) continue;
            // Overflow bounds (all checked):
            //   |v_int[k]| <= 1e12, |BINT_T| <= 65536, M_PSD <= 1e8, S=1000, LD=100, ln<=100, a[u]<=99.
            //   v_norm2 <= 169e24, |dot| <= 169*65536e12 ~ 1.1e19, C2_ld <= 2e16, |lhs| < 2e28 << 2^127.
            __int128 C2 = (__int128)2 * (__int128)M_PSD * (__int128)S * (__int128)S;
            __int128 C2_ld = C2 * (__int128)LD;
            __int128 min_term = ((__int128)1 << 120);
            for (int u = 0; u < NROT; ++u) {
                const int32_t *bi = &BINT_T[(size_t)u * RANK];
                __int128 dot = 0; for (int k = 0; k < RANK; ++k) dot += (__int128)v_int[k] * (__int128)bi[k];
                __int128 term = C2_ld * (__int128)a[u] + (__int128)(2 * S * ln) * dot;
                if (term < min_term) min_term = term;
            }
            __int128 lhs = C2_ld * (__int128)X_AB + C2 * (__int128)(LD - ln) * (__int128)192
                         - (__int128)ln * (v_norm2 + (__int128)54 * C2) + (__int128)9 * min_term;
            if (lhs > C2_ld * (__int128)267) return true;
        }
    }
    return false;
}

struct TupleCert {
    int n_pool, pq_lim;
    vector<int> rots;
    vector<uint8_t> costs, is_canon0, D, D_raw, D_cay;
    vector<float> PMAT;    // n_pool * n_pool untrusted float hint (O(1) PROW0 lookup)
    vector<int32_t> QMAT;  // pq_lim * pq_lim exact int32 Gram matrix (B_int * B_int^T <= M_PSD * D_ge1 entrywise)
    int ws[K], lim[K], L[K][K], min_pair_d[K][K], sub_lb[K], pre_lb[K + 1], rem_int[K], req_c;
    bool same_prev[K];
    bool found_lt;
    int wit[K], wit_c, chosen[K];
    long long nodes;
    vector<int> inc_buf;
    inline int* inc_ptr(int d, int s) { return &inc_buf[((d * K) + s) * n_pool]; }

    // Untrusted float FW hint + 100% EXACT checked __int128 verification AND exact reduced-cost child filter!
    // Returns true if the entire node is pruned; otherwise fills allowed[st_s[d]..lim[d]-1] (1=keep, 0=pruned).
    inline bool psd_prune_and_filter(int d, int cur_d, const int arg_s[K], const int st_s[K],
                                     int max_it, uint8_t *allowed) {
        int r = K - d, Lmax = lim[K - 1];
        static float g_vec[NROT], s_g[NROT], y_w[NROT];
        static uint8_t in_touched[NROT];
        static int touched[NROT];
        int n_touched = 0;

        for (int u = 0; u < Lmax; ++u) g_vec[u] = 0.0f;
        double cur_lin = 0.0;
        for (int s = d; s < K; ++s) {
            int a = arg_s[s]; cur_lin += inc_ptr(d, s)[a];
            if (!in_touched[a]) { in_touched[a] = 1; touched[n_touched++] = a; }
            y_w[a] += 1.0f;
            const float *prow = &PMAT[(size_t)a * n_pool];
            for (int u = 0; u < Lmax; ++u) g_vec[u] += prow[u];
        }
        double yPy = 0.0;
        for (int s = d; s < K; ++s) yPy += g_vec[arg_s[s]];
        double target = (double)req_c - 0.995 - (double)cur_d + 6.0 * r;

        double best_gap = 1e18;
        bool hint_ok = false;
        for (int it = 0; it < max_it; ++it) {
            double sum_min = 0.0; int best_u[K];
            for (int s = d; s < K; ++s) {
                const int *arrs = inc_ptr(d, s);
                int st = st_s[s], Ls = lim[s];
                float mg = 1e18f; int bu = st;
                for (int u = st; u < Ls; ++u) { float g = (float)arrs[u] + g_vec[u]; if (g < mg) { mg = g; bu = u; } }
                sum_min += mg; best_u[s] = bu;
            }
            double gap = target - (sum_min - 0.5 * yPy);
            if (gap < best_gap) best_gap = gap;
            if (gap < 0.0) { hint_ok = true; break; }
            if (it + 1 == max_it) break;
            double s_lin = 0.0, yPs = 0.0;
            for (int u = 0; u < Lmax; ++u) s_g[u] = 0.0f;
            for (int s = d; s < K; ++s) {
                int bu = best_u[s]; s_lin += inc_ptr(d, s)[bu]; yPs += g_vec[bu];
                const float *prow = &PMAT[(size_t)bu * n_pool];
                for (int u = 0; u < Lmax; ++u) s_g[u] += prow[u];
            }
            double sPs = 0.0; for (int s = d; s < K; ++s) sPs += s_g[best_u[s]];
            double denom = sPs - 2.0 * yPs + yPy; if (denom <= 1e-9) break;
            double num = -((s_lin - cur_lin) + (yPs - yPy)); if (num <= 0.0) break;
            double step = min(1.0, num / denom);
            float sf = (float)step, om = 1.0f - sf;
            for (int u = 0; u < Lmax; ++u) g_vec[u] = om * g_vec[u] + sf * s_g[u];
            for (int i = 0; i < n_touched; ++i) y_w[touched[i]] *= om;
            for (int s = d; s < K; ++s) {
                int bu = best_u[s];
                if (!in_touched[bu]) { in_touched[bu] = 1; touched[n_touched++] = bu; }
                y_w[bu] += sf;
            }
            yPy = om * om * yPy + 2.0 * om * step * yPs + step * step * sPs;
            cur_lin += step * (s_lin - cur_lin);
        }

        bool certified = false;
        // Run exact checked arithmetic verification whenever node might prune OR reduced-cost filter is tight!
        if (hint_ok || best_gap < 18.0) {
            static constexpr int64_t S = 256;
            static constexpr int64_t MAX_SUM_WI = 10 * S; // 2560 (exact sum(y_w) = r <= 9 => ~2304)
            static int64_t qw[NROT];
            bool all_in_pq = true;
            bool w_safe = true;
            int w_idx[NROT]; int64_t w_val[NROT]; int nw = 0;
            int64_t sum_wi = 0;
            for (int i = 0; i < n_touched; ++i) {
                int idx = touched[i];
                double yv = (double)y_w[idx];
                if (!isfinite(yv) || yv < 0.0 || yv > 10.0) { w_safe = false; break; }
                int64_t wi = (int64_t)llround(yv * (double)S);
                if (wi < 0 || wi > MAX_SUM_WI) { w_safe = false; break; }
                sum_wi += wi;
                if (sum_wi > MAX_SUM_WI) { w_safe = false; break; }
                if (wi != 0) {
                    w_idx[nw] = idx; w_val[nw] = wi; ++nw;
                    if (idx >= pq_lim) all_in_pq = false;
                }
            }
            if (w_safe) {
                // Overflow proofs (all inputs checked):
                //   sum(w_val) <= 2560, |QMAT| <= 2^31-1, |BINT_T| <= 65536, M_PSD <= 1e8, S=256.
                //   |v_int[k]| <= 2560 * 65536 = 1.68e8 (fits int64 with 5e10x margin).
                //   |qw[u]| <= max(2560 * 2.15e9, 169 * 1.68e8 * 65536) = 1.86e15 << 9.22e18 (fits int64!).
                //   wQw accumulated in __int128 (<= 169 * (1.68e8)^2 ~ 4.77e18 << 2^127).
                //   Every multiplication by 2*S = 512 promoted to __int128 BEFORE multiplying (zero signed-shift UB!).
                __int128 wQw = 0;
                if (all_in_pq && Lmax <= pq_lim) {
                    for (int u = 0; u < Lmax; ++u) qw[u] = 0;
                    for (int i = 0; i < nw; ++i) {
                        int idx = w_idx[i]; int64_t wi = w_val[i];
                        const int32_t *qrow = &QMAT[(size_t)idx * pq_lim];
                        for (int u = 0; u < Lmax; ++u) qw[u] += wi * (int64_t)qrow[u];
                    }
                    for (int i = 0; i < nw; ++i) wQw += (__int128)w_val[i] * (__int128)qw[w_idx[i]];
                } else {
                    int64_t v_int[RANK]; for (int k = 0; k < RANK; ++k) v_int[k] = 0;
                    for (int i = 0; i < nw; ++i) {
                        const int32_t *bi = &BINT_T[(size_t)rots[w_idx[i]] * RANK];
                        int64_t wi = w_val[i];
                        for (int k = 0; k < RANK; ++k) v_int[k] += wi * (int64_t)bi[k];
                    }
                    for (int k = 0; k < RANK; ++k) wQw += (__int128)v_int[k] * (__int128)v_int[k];
                    int u_start = 0;
                    if (all_in_pq) {
                        u_start = min(Lmax, pq_lim);
                        for (int u = 0; u < u_start; ++u) qw[u] = 0;
                        for (int i = 0; i < nw; ++i) {
                            const int32_t *qrow = &QMAT[(size_t)w_idx[i] * pq_lim];
                            int64_t wi = w_val[i];
                            for (int u = 0; u < u_start; ++u) qw[u] += wi * (int64_t)qrow[u];
                        }
                    }
                    for (int u = u_start; u < Lmax; ++u) {
                        const int32_t *bu = &BINT_T[(size_t)rots[u] * RANK];
                        int64_t dot = 0; for (int k = 0; k < RANK; ++k) dot += v_int[k] * (int64_t)bu[k];
                        qw[u] = dot;
                    }
                }
                const __int128 C2 = (__int128)2 * (__int128)M_PSD * (__int128)S * (__int128)S;
                const __int128 TWO_S = (__int128)(2 * S);
                __int128 sum_min_exact = 0;
                __int128 mn_d = 0;
                for (int s = d; s < K; ++s) {
                    const int *arrs = inc_ptr(d, s);
                    int st = st_s[s], Ls = lim[s];
                    __int128 mn = ((__int128)1 << 120);
                    for (int u = st; u < Ls; ++u) {
                        __int128 val = C2 * (__int128)arrs[u] + (__int128)qw[u] * TWO_S;
                        if (val < mn) mn = val;
                    }
                    if (s == d) mn_d = mn;
                    sum_min_exact += mn;
                }
                __int128 lhs = C2 * (__int128)cur_d + sum_min_exact - wQw - (__int128)(6 * r) * C2;
                __int128 rhs = C2 * (__int128)(req_c - 1);
                if (lhs > rhs) {
                    certified = true;
                } else if (allowed != nullptr) {
                    // Exact reduced-cost child pruning on slot d!
                    // Any child j with (C2 * arr_d[j] + 2*S * qw[j]) > rhs - (lhs - mn_d) forces total >= req_c!
                    __int128 rc_limit = rhs - (lhs - mn_d);
                    const int *arrd = inc_ptr(d, d);
                    int st = st_s[d], Ld = lim[d];
                    for (int j = st; j < Ld; ++j) {
                        __int128 vj = C2 * (__int128)arrd[j] + (__int128)qw[j] * TWO_S;
                        if (vj > rc_limit) allowed[j] = 0;
                    }
                }
            }
        }
        for (int i = 0; i < n_touched; ++i) { y_w[touched[i]] = 0.0f; in_touched[touched[i]] = 0; }
        return certified;
    }

    inline int antipodal_lb(int d, int anchor_p, const int st_s[K]) {
        const uint8_t *phi = &D_cay[(size_t)anchor_p * n_pool];
        const uint8_t *psi = &D_raw[(size_t)anchor_p * n_pool];
        int r = K - d, bestS[K][K], bestT[K][K];
        for (int i = 0; i < r; ++i) {
            int s = d + i; const int *arrs = inc_ptr(d, s);
            int st = st_s[s], Ls = lim[s];
            int minS_by_p[13], minT_by_p[13];
            for (int p = 0; p <= 12; ++p) { minS_by_p[p] = INF; minT_by_p[p] = INF; }
            for (int u = st; u < Ls; ++u) {
                int ph = phi[u], ps = psi[u], av = arrs[u];
                if (ph <= ps) { if (av < minS_by_p[ph]) minS_by_p[ph] = av; }
                else { if (av < minT_by_p[ps]) minT_by_p[ps] = av; }
            }
            for (int c = 0; c < r; ++c) {
                int bs = INF, bt = INF;
                for (int p = 0; p <= 12; ++p) {
                    if (minS_by_p[p] < INF) { int v = minS_by_p[p] - c * p; if (v < bs) bs = v; }
                    if (minT_by_p[p] < INF) { int v = minT_by_p[p] - c * p; if (v < bt) bt = v; }
                }
                bestS[i][c] = bs; bestT[i][c] = bt;
            }
        }
        int overall = INF;
        for (int k = 0; k <= r; ++k) {
            int t = r - k, base = 6 * k * (k - 1) + 6 * t * (t - 1) + k * t;
            if (k == 0) {
                int sm = base; bool ok = true;
                for (int i = 0; i < r; ++i) { if (bestT[i][r - 1] >= INF) { ok = false; break; } sm += bestT[i][r - 1]; }
                if (ok && sm < overall) overall = sm;
            } else if (k == r) {
                int sm = base; bool ok = true;
                for (int i = 0; i < r; ++i) { if (bestS[i][r - 1] >= INF) { ok = false; break; } sm += bestS[i][r - 1]; }
                if (ok && sm < overall) overall = sm;
            } else {
                int forcedS = 0, forcedT = 0, sm = base, diffs[K], nd = 0; bool ok = true;
                for (int i = 0; i < r; ++i) {
                    int vs = bestS[i][k - 1], vt = bestT[i][t - 1];
                    if (vs >= INF && vt >= INF) { ok = false; break; }
                    if (vt >= INF) { ++forcedS; sm += vs; }
                    else if (vs >= INF) { ++forcedT; sm += vt; }
                    else { sm += vt; diffs[nd++] = vs - vt; }
                }
                if (!ok || forcedS > k || forcedT > t) continue;
                int needS = k - forcedS; if (needS > nd) continue;
                sort(diffs, diffs + nd);
                for (int i = 0; i < needS; ++i) sm += diffs[i];
                if (sm < overall) overall = sm;
            }
        }
        return overall;
    }

    void dfs(int d, int cur_d) {
        if (found_lt) return;
        ++nodes;
        int st_s[K];
        for (int s = d; s < K; ++s) st_s[s] = (d > 0 && ws[s] == ws[d - 1]) ? chosen[d - 1] : 0;

        if (d == K - 2) {
            const int *arrA = inc_ptr(K - 2, K - 2), *arrB = inc_ptr(K - 2, K - 1);
            int stA = st_s[K - 2], stB_lo = st_s[K - 1], LA = lim[K - 2], LB = lim[K - 1];
            int minA = INF, minB = INF, argA = stA;
            for (int j = stA; j < LA; ++j) if (arrA[j] < minA) { minA = arrA[j]; argA = j; }
            for (int j = stB_lo; j < LB; ++j) if (arrB[j] < minB) minB = arrB[j];
            if (minA >= INF || minB >= INF) return;
            int md = min_pair_d[K - 2][K - 1];
            int base_A_min = max(cur_d + minA, pre_lb[K - 1]);
            if (base_A_min + minB + md >= req_c) return;
            if (cur_d + antipodal_lb(K - 2, argA, st_s) >= req_c) return;
            int thrA = req_c - cur_d - minB - md, thrB = req_c - base_A_min - md;
            int cA[NROT], nA = 0, cB[NROT], nB = 0;
            for (int j = stA; j < LA; ++j) if (arrA[j] < thrA) cA[nA++] = j;
            for (int j = stB_lo; j < LB; ++j) if (arrB[j] < thrB) cB[nB++] = j;
            int LAB = L[K - 2][K - 1];
            for (int a = 0; a < nA; ++a) {
                int j1 = cA[a], base = max(cur_d + arrA[j1], pre_lb[K - 1]);
                if (base + minB + md >= req_c) continue;
                const uint8_t *Drow = &D[(size_t)j1 * n_pool];
                for (int b = 0; b < nB; ++b) {
                    int j2 = cB[b];
                    if (same_prev[K - 1] && j2 < j1) continue;
                    int dab = (int)Drow[j2]; if (dab < LAB) dab = LAB;
                    if (base + arrB[j2] + dab < req_c) {
                        found_lt = true;
                        for (int i = 0; i < K - 2; ++i) wit[i] = rots[chosen[i]];
                        wit[K - 2] = rots[j1]; wit[K - 1] = rots[j2]; wit_c = base + arrB[j2] + dab;
                        return;
                    }
                }
            }
            return;
        }
        int min_s[K], arg_s[K], sum_min_all = 0;
        for (int s = d; s < K; ++s) {
            const int *arrs = inc_ptr(d, s);
            int st = st_s[s], m = INF, am = st, Ls = lim[s];
            for (int j = st; j < Ls; ++j) if (arrs[j] < m) { m = arrs[j]; am = j; }
            if (m >= INF) return;
            min_s[s] = m; arg_s[s] = am; sum_min_all += m;
        }
        if (cur_d + sum_min_all + rem_int[d] >= req_c) return;
        if (d >= 1 && cur_d + antipodal_lb(d, arg_s[K - 1], st_s) >= req_c) return;
        int start = st_s[d], Ld = lim[d];
        uint8_t allowed[NROT];
        for (int j = start; j < Ld; ++j) allowed[j] = 1;
        if (d <= 6) {
            int max_it = (d <= 2) ? 30 : (d <= 4 ? 10 : (d == 5 ? 5 : (lim[K - 1] > 800 ? 1 : 3)));
            if (psd_prune_and_filter(d, cur_d, arg_s, st_s, max_it, allowed)) return;
        }
        int sum_min_next = sum_min_all - min_s[d], cross_min_d = 0;
        for (int t = d + 1; t < K; ++t) cross_min_d += min_pair_d[d][t];
        if (pre_lb[d + 1] + sum_min_next + rem_int[d + 1] + cross_min_d >= req_c) return;
        int thr_j = req_c - cur_d - sum_min_next - rem_int[d + 1] - cross_min_d;

        const int *arrd = inc_ptr(d, d);
        for (int j = start; j < Ld; ++j) {
            if (!allowed[j]) continue;
            if (d == 0 && !is_canon0[j]) continue;
            if (arrd[j] >= thr_j) continue;
            int nd = max(cur_d + arrd[j], pre_lb[d + 1]);
            chosen[d] = j;
            const uint8_t *Drow = &D[(size_t)j * n_pool];
            for (int s = d + 1; s < K; ++s) {
                const int *src = inc_ptr(d, s);
                int *dst = inc_ptr(d + 1, s);
                int Ls = lim[s], Lds = L[d][s];
                if (Lds <= 1) { for (int u = 0; u < Ls; ++u) dst[u] = src[u] + (int)Drow[u]; }
                else { for (int u = 0; u < Ls; ++u) { int dv = (int)Drow[u]; dst[u] = src[u] + (dv < Lds ? Lds : dv); } }
            }
            dfs(d + 1, nd);
            if (found_lt) return;
        }
    }
};

struct Query { int ws[K], req_c, sub_lb[K], pre_lb[K + 1], L[K][K]; };

int main(int argc, char **argv) {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    if (argc >= 3 && string(argv[1]) == "--verify-psd") {
        init_z8(argv[2], "", false);
        return verify_psd_exhaustive();
    }
    if (argc < 4) {
        cerr << "Usage: k449_certify_bb --verify-psd <BintT.bin> | k449_certify_bb <BintT.bin> <prow0.bin> <M_PSD>\n";
        return 2;
    }
    string bint_path = argv[1];
    string prow0_path = argv[2];
    M_PSD = stoll(argv[3]);
    init_z8(bint_path, prow0_path, true);

    int n_orbs, n_tup;
    if (!(cin >> n_orbs >> n_tup)) return 0;
    vector<Query> qs(n_tup); int max_a_needed = 8;
    for (int ti = 0; ti < n_tup; ++ti) {
        for (int s = 0; s < K; ++s) { cin >> qs[ti].ws[s]; max_a_needed = max(max_a_needed, 8 - qs[ti].ws[s]); }
        cin >> qs[ti].req_c;
        for (int d = 0; d < K; ++d) cin >> qs[ti].sub_lb[d];
        for (int d = 0; d <= K; ++d) cin >> qs[ti].pre_lb[d];
        for (int s = 0; s < K; ++s) qs[ti].L[s][s] = 12;
        for (int s = 0; s < K; ++s) for (int t = s + 1; t < K; ++t) { int lv; cin >> lv; qs[ti].L[s][t] = qs[ti].L[t][s] = lv; }
    }
    if (max_a_needed > 48) max_a_needed = 48;

    for (int o = 0; o < n_orbs; ++o) {
        string tag; int orb_id, w1, X_AB, rA[4], rB[4], skip_s1; uint64_t x_mask;
        cin >> tag >> orb_id >> w1 >> X_AB >> skip_s1
            >> rA[0] >> rA[1] >> rA[2] >> rA[3]
            >> rB[0] >> rB[1] >> rB[2] >> rB[3] >> x_mask;
        auto t0 = chrono::steady_clock::now();
        array<uint8_t, NROT> a; compute_all_a(rA, rB, x_mask, a);

        if (!skip_s1 && certify_stage1_exact_int(a, X_AB)) {
            double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
            cout << "ORB_DONE orb=" << orb_id << " stage=1 proved=" << n_tup << "/" << n_tup
                 << " wit=0 nodes=0 ms=" << ms << "\n" << flush;
            continue;
        }

        vector<CoreAut> auts = compute_core_auts(rA, rB, x_mask);
        vector<int> pool;
        for (int i = 0; i < NROT; ++i) if (a[i] <= max_a_needed) pool.push_back(i);
        sort(pool.begin(), pool.end(), [&](int x, int y) { return a[x] != a[y] ? a[x] < a[y] : x < y; });
        int P = (int)pool.size();
        array<int, NROT> r2p; r2p.fill(-1);
        for (int i = 0; i < P; ++i) r2p[pool[i]] = i;

        TupleCert tc; tc.n_pool = P; tc.rots = pool; tc.costs.resize(P); tc.is_canon0.assign(P, 1);
        for (int i = 0; i < P; ++i) tc.costs[i] = a[pool[i]];
        for (int i = 0; i < P; ++i) {
            if (!tc.is_canon0[i]) continue;
            for (const auto &aut : auts) {
                int jp = r2p[apply_aut_rot(aut, pool[i])];
                if (jp > i) tc.is_canon0[jp] = 0;
                else if (jp >= 0 && jp < i) { tc.is_canon0[i] = 0; break; }
            }
        }
        int end_by_a[50];
        for (int v = 0; v <= 49; ++v) { int cnt = 0; while (cnt < P && tc.costs[cnt] <= v) ++cnt; end_by_a[v] = cnt; }

        int max_lim_needed = 0;
        for (int ti = 0; ti < n_tup; ++ti) {
            bool emp = false; int ml = 0;
            for (int s = 0; s < K; ++s) {
                int amax = 8 - qs[ti].ws[s];
                int lims = (amax < 0) ? 0 : end_by_a[min(amax, 48)];
                if (lims == 0) emp = true;
                if (lims > ml) ml = lims;
            }
            if (!emp && ml > max_lim_needed) max_lim_needed = ml;
        }
        if (max_lim_needed == 0) {
            double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
            cout << "ORB_DONE orb=" << orb_id << " stage=2e proved=" << n_tup << "/" << n_tup
                 << " wit=0 nodes=0 ms=" << ms << "\n" << flush;
            continue;
        }
        P = max_lim_needed; tc.n_pool = P;
        tc.D.resize((size_t)P * P); tc.D_raw.resize((size_t)P * P); tc.D_cay.resize((size_t)P * P);
        tc.PMAT.resize((size_t)P * P);
        for (int i = 0; i < P; ++i) {
            for (int j = i; j < P; ++j) {
                int rp_rev = rel_perm(pool[i], REV_IDX[pool[j]]);
                uint8_t dr = DIST_ID[rp_rev];
                tc.D[(size_t)i * P + j] = tc.D[(size_t)j * P + i] = (dr < 1 ? 1 : dr);
                tc.D_raw[(size_t)i * P + j] = tc.D_raw[(size_t)j * P + i] = dr;
                int rp = rel_perm(pool[i], pool[j]);
                tc.D_cay[(size_t)i * P + j] = tc.D_cay[(size_t)j * P + i] = DIST_ID[rp];
                tc.PMAT[(size_t)i * P + j] = tc.PMAT[(size_t)j * P + i] = PROW0[rp];
            }
        }
        tc.pq_lim = min(P, MAX_PQ);
        tc.QMAT.resize((size_t)tc.pq_lim * tc.pq_lim);
        for (int i = 0; i < tc.pq_lim; ++i) {
            const int32_t *bi = &BINT_T[(size_t)pool[i] * RANK];
            for (int j = i; j < tc.pq_lim; ++j) {
                const int32_t *bj = &BINT_T[(size_t)pool[j] * RANK];
                __int128 qv = 0; for (int k = 0; k < RANK; ++k) qv += (__int128)bi[k] * (__int128)bj[k];
                if (qv < -(__int128)2147483647LL || qv > (__int128)2147483647LL) {
                    cerr << "QMAT entry out of int32 safe range!\n"; exit(1);
                }
                tc.QMAT[(size_t)i * tc.pq_lim + j] = tc.QMAT[(size_t)j * tc.pq_lim + i] = (int32_t)qv;
            }
        }
        tc.inc_buf.assign((size_t)(K + 1) * K * P, 0);

        int n_proved = 0, n_wit = 0; long long tot_nodes = 0;
        for (int ti = 0; ti < n_tup; ++ti) {
            const auto &q = qs[ti]; bool empty_slot = false;
            for (int s = 0; s < K; ++s) {
                tc.ws[s] = q.ws[s];
                int amax = 8 - q.ws[s];
                tc.lim[s] = (amax < 0) ? 0 : end_by_a[min(amax, 48)];
                if (tc.lim[s] == 0) empty_slot = true;
                tc.same_prev[s] = (s > 0 && q.ws[s] == q.ws[s - 1]);
            }
            if (empty_slot) { ++n_proved; continue; }
            for (int s = 0; s < K; ++s) for (int t = 0; t < K; ++t) tc.L[s][t] = q.L[s][t];
            for (int s = 0; s < K; ++s) for (int t = s + 1; t < K; ++t) {
                int md = 99, Ls = tc.lim[s], Lt = tc.lim[t], Lst = tc.L[s][t];
                for (int i = 0; i < Ls; ++i) {
                    const uint8_t *ri = &tc.D[(size_t)i * P];
                    for (int j = 0; j < Lt; ++j) { int dv = (int)ri[j]; if (dv < Lst) dv = Lst; if (dv < md) { md = dv; if (md == Lst) break; } }
                    if (md == Lst) break;
                }
                tc.min_pair_d[s][t] = tc.min_pair_d[t][s] = md;
            }
            for (int d = 0; d < K; ++d) {
                int rp = 0; for (int s = d; s < K; ++s) for (int t = s + 1; t < K; ++t) rp += tc.min_pair_d[s][t];
                tc.sub_lb[d] = q.sub_lb[d]; tc.rem_int[d] = max(q.sub_lb[d], rp);
            }
            for (int d = 0; d <= K; ++d) tc.pre_lb[d] = q.pre_lb[d];
            tc.req_c = q.req_c; tc.found_lt = false; tc.nodes = 0;
            for (int s = 0; s < K; ++s) { int *p0 = tc.inc_ptr(0, s); fill(p0, p0 + tc.lim[s], 0); }
            tc.dfs(0, 0);
            tot_nodes += tc.nodes;
            if (tc.found_lt) {
                ++n_wit;
                cout << "WIT orb=" << orb_id << " ti=" << ti << " ws=";
                for (int s = 0; s < K; ++s) cout << (s?",":"") << q.ws[s];
                cout << " wit_c=" << tc.wit_c << " req=" << q.req_c << " rots=";
                for (int s = 0; s < K; ++s) cout << (s?",":"") << tc.wit[s];
                cout << "\n" << flush;
            } else ++n_proved;
        }
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
        cout << "ORB_DONE orb=" << orb_id << " stage=2 proved=" << n_proved << "/" << n_tup
             << " wit=" << n_wit << " nodes=" << tot_nodes << " ms=" << ms << "\n" << flush;
    }
    return 0;
}
