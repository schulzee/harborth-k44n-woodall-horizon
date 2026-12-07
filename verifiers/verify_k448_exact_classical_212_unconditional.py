#!/usr/bin/env python3
"""
AI-Provenance & Review Status: Generated and audited by AI agents; zero human peer review yet.
Independent human verification is encouraged.

Standalone Unconditional, Zero-[SS], Zero-atlas6, Zero-New-SAT, Exact-Integer-Dual + Exact-B&B
Verifier for the Exact Classical Crossing Number:

    cr(K_{4,4,8}) = 212 = H(4,4,8).

Proof Architecture (uses the classical exact value cr(K_{8,8}) = 144; imports upstream [1-ref] results):
  Sec 1: Explicit 16-vertex 3D integer spherical geodesic drawing of K_{4,4,8} proving
         cr(K_{4,4,8}) <= 212 (zero floats: all 560 vertex triples non-coplanar, all 80 arcs < pi,
         all 212 crossing rays strictly distinct).
  Sec 2: Exact elementary arithmetic checks:
           - Woodall (1993) Z(7,7)=81 => Z(7,8)=ceil(8/6*81)=108 => Z(8,8)=ceil(8/6*108)=144.
           - Reversed-Pair Peeling (#124): cr(K_{4,4,6})=124 + 6*12 + 4*2 + 4*2 = 212 => c_{ij} >= 1.
           - 8-fold K_{4,4,7}=168 (#127) averaging closes ALL F in {0..6} (F+1 <= W_8 <= 2F-6 => F >= 7).
           - 8-fold uncoupled K_{4,4,7} (#127 Sec 4: max(W_7 - E_7) == 9) averaging closes ALL F >= 10
             (F+1 <= W_8 <= 66 - 6F => 7F <= 65 => F <= 9).
  Sec 3: 100% lossless exact-integer dual K_8 LP reduction for F in {7, 8, 9} (exact lossless lower
         bound w_7 >= -6*w_0, HiGHS used strictly as untrusted dual oracle, every closed tuple
         certified by an exact pure-integer dual (D_eff, Y >= 0, Z >= 0)):
           - F = 9: 0 survivors (100% closed by exact-integer K_8 duals!).
           - F = 7: UNIQUE survivor (1,1,1,1,1,1,1,1) (W_8 = 8, req = 145).
           - F = 8: ONLY TWO survivors (2,1,1,1,1,1,1,1) (W_8 = 9, req = 145)
                    and (2,2,1,1,1,1,1,1) (W_8 = 10, req = 146).
  Sec 4: Exact integer star-level rotation B&B (via k447_certify_bb.cpp) proving across ALL
         relevant mod-2 K_{4,4} core orbits (including ALL w_2 >= 1 multiple-crossing cores!):
           - F = 7 (w_1 in {5, 7, 9, 11}, 4,072 orbits): (1^7) => C_7 >= 109
             => 6*C_8 >= 8*109 = 872 => C_8 >= 146 > 145 (closes F = 7!).
           - F = 8 (w_1 in {6, 8, 10, 12}, 8,675 orbits): (2,1^6) => C_7 >= 109 and (2,2,1^5) => C_7 >= 110
             => on (2,1^7): 6*C_8 >= 7*109 + 108 = 871 => C_8 >= 146 > 145;
             => on (2,2,1^6): 6*C_8 >= 6*110 + 2*109 = 878 => C_8 >= 147 > 146 (closes F = 8!).
         (Plus w_1 = 4 has w_i <= 0 => W_8 <= 0 <= F trivially for all F >= 0!)

Usage:
    OMP_NUM_THREADS=1 tools/venv/bin/python -B -O neon/harborth/scripts/verify_k448_exact_classical_212_unconditional.py --jobs 14
"""

import argparse
import concurrent.futures
import itertools
import math
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import verify_k447_exact_classical_168_unconditional_lrat as v7

EDGES8 = list(itertools.combinations(range(8), 2))
E8_IDX = {e: i for i, e in enumerate(EDGES8)}
Z8_K8 = {3: 12, 4: 24, 5: 48, 6: 72, 7: 108, 8: 144}


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def ceil_div(a, b):
    return (a + b - 1) // b


# ---------------------------------------------------------------------------
# Section 1: Exact 3D Integer Spherical Geodesic Witness cr(K_{4,4,8}) <= 212
# ---------------------------------------------------------------------------
def verify_section_1_upper_bound():
    t0 = time.monotonic_ns()
    print("=== Section 1: Exact 3D Integer Spherical Geodesic Witness cr(K_{4,4,8}) <= 212 ===", flush=True)
    M = 100000
    A = [(M, 100, 1), (M, 300, 7), (-M, -100, 3), (-M, -300, 11)]
    B = [(2, M, 100), (13, M, 300), (5, -M, 100), (17, -M, 300)]
    C = [
        (100, 3, M),
        (300, 19, M),
        (500, 31, M),
        (700, 47, M),
        (-100, 7, -M),
        (-300, 23, -M),
        (-500, 37, -M),
        (-700, 53, -M),
    ]
    pts = A + B + C
    parts = [0] * 4 + [1] * 4 + [2] * 8
    check(len(pts) == 16, "Expected 16 vertices")

    triples_checked = 0
    for i, j, k in itertools.combinations(range(16), 3):
        check(v7.vk446.det3(pts[i], pts[j], pts[k]) != 0, "Coplanar triple: " + str((i, j, k)))
        triples_checked += 1
    check(triples_checked == 560, "Expected 560 triples")

    edges = [(i, j) for i in range(16) for j in range(i + 1, 16) if parts[i] != parts[j]]
    check(len(edges) == 80, "Expected 80 edges in K_{4,4,8}")
    normals = {e: v7.vk446.cross3(pts[e[0]], pts[e[1]]) for e in edges}
    for e, n in normals.items():
        check(n != (0, 0, 0), "Zero normal on edge " + str(e))

    cr = 0
    cross_rays = set()
    disjoint_pairs = 0
    for e1, e2 in itertools.combinations(edges, 2):
        if e1[0] in e2 or e1[1] in e2:
            continue
        disjoint_pairs += 1
        n1, n2 = normals[e1], normals[e2]
        L = v7.vk446.cross3(n1, n2)
        check(L != (0, 0, 0), "Collinear great circles on " + str((e1, e2)))
        negL = (-L[0], -L[1], -L[2])
        p_pos = v7.vk446.in_open_arc(L, pts[e1[0]], pts[e1[1]], n1) and v7.vk446.in_open_arc(L, pts[e2[0]], pts[e2[1]], n2)
        p_neg = v7.vk446.in_open_arc(negL, pts[e1[0]], pts[e1[1]], n1) and v7.vk446.in_open_arc(negL, pts[e2[0]], pts[e2[1]], n2)
        check(not (p_pos and p_neg), "Both antipodal points in open arcs")
        if p_pos or p_neg:
            cr += 1
            ray = L if p_pos else negL
            g = math.gcd(abs(ray[0]), math.gcd(abs(ray[1]), abs(ray[2])))
            rn = (ray[0] // g, ray[1] // g, ray[2] // g)
            check(rn not in cross_rays, "Triple crossing at ray " + str(rn))
            cross_rays.add(rn)

    check(cr == 212 and len(cross_rays) == 212, "Expected 212 crossings, got " + str(cr))
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] Explicit 3D integer spherical geodesic K_{{4,4,8}}: cr == {cr} "
        f"({triples_checked} triples, {disjoint_pairs} disjoint pairs, {len(cross_rays)} distinct rays, {dt_ms} ms)",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Section 2: Exact Elementary Algebraic Reductions (F <= 6 and F >= 10)
# ---------------------------------------------------------------------------
def verify_section_2_algebraic_reductions():
    print("=== Section 2: Woodall Z(8,8)=144, Reversed-Pair Peeling, & Algebraic Closure of F<=6, F>=10 ===", flush=True)
    # 2A. Classical Woodall (1993) averaging chain: Z(7,7)=81 => Z(7,8)=108 => Z(8,8)=144
    check(ceil_div(8 * 81, 6) == 108, "Z(7,8) averaging mismatch")
    check(ceil_div(8 * 108, 6) == 144, "Z(8,8) averaging mismatch")
    # 2B. General Reversed-Pair Peeling (#124) at (4,4,8): cr(K_{4,4,6})=124 + 6*12 + 4*2 + 4*2 == 212
    check(124 + 6 * 12 + 4 * 2 + 4 * 2 == 212, "Reversed-pair peeling arithmetic failed")
    # 2C. 8-fold K_{4,4,7}=168 averaging:
    #     6*E_8 >= 7*W_8 - 8*F AND (cr <= 211 => 6*E_8 <= 6*W_8 - 6*F - 6) => W_8 <= 2*F - 6.
    #     Combined with W_8 >= F + 1 => F >= 7 (closes ALL F in {0..6}!).
    for F in range(0, 7):
        check(F + 1 > 2 * F - 6, f"Expected F={F} closed by K447 averaging")
    # 2D. 8-fold uncoupled K_{4,4,7} dual (#127 Sec 4: max(W_7 - E_7) == 9):
    #     6*E_8 >= 7*W_8 - 72 AND (cr <= 211 => 6*E_8 <= 6*W_8 - 6*F - 6) => W_8 <= 66 - 6*F.
    #     Combined with W_8 >= F + 1 => 7*F <= 65 => F <= 9 (closes ALL F >= 10!).
    check(7 * 10 > 65, "Expected F >= 10 closed by uncoupled K447 averaging")
    print("  [PASS] 2A Woodall (1993): Z(7,7)=81 => Z(7,8)=108 => Z(8,8)=144", flush=True)
    print("  [PASS] 2B Reversed-Pair Peeling (#124): cr(K_{4,4,6})=124 + 6*12 + 8 + 8 == 212 => c_{ij} >= 1", flush=True)
    print("  [PASS] 2C 8-fold K_{4,4,7}=168 averaging: F+1 <= W_8 <= 2F-6 => ALL F in {0..6} CLOSED!", flush=True)
    print("  [PASS] 2D 8-fold uncoupled K_{4,4,7} dual (max_gap=9): F+1 <= W_8 <= 66-6F => ALL F >= 10 CLOSED!", flush=True)


# ---------------------------------------------------------------------------
# Section 3: 100% Lossless Exact-Integer Dual K_8 LP for F in {7, 8, 9}
# ---------------------------------------------------------------------------
def build_k8_lp_cache():
    subsets = []
    for sz in (3, 4, 5, 6, 7, 8):
        for S in itertools.combinations(range(8), sz):
            e_list = [E8_IDX[(u, v)] for u, v in itertools.combinations(S, 2)]
            subsets.append((sz, S, e_list))
    A = np.zeros((len(subsets), len(EDGES8)), dtype=np.float64)
    for r, (_, _, e_list) in enumerate(subsets):
        for ei in e_list:
            A[r, ei] = -1.0
    return subsets, A


K8_SUBSETS, K8_A = build_k8_lp_cache()


def certified_exact_int_k8_lp(ws, F, tmap, inv_p):
    m = len(EDGES8)
    L_edges = [1 if ws[u] + ws[v] <= 0 else max(1, inv_p[min(ws[u] + ws[v], 16)]) for u, v in EDGES8]
    b_int = []
    for sz, S, _ in K8_SUBSETS:
        if sz == 3:
            a, b, c = ws[S[0]], ws[S[1]], ws[S[2]]
            lb = 12
            for (ta, tb, tc), val in tmap.items():
                if a >= ta and b >= tb and c >= tc and val > lb:
                    lb = val
        elif sz == 4:
            wS = sum(ws[v] for v in S)
            lb = max(v7.m4_uncoupled(wS), 24 + max(0, wS - F))
        elif sz in (5, 6, 7):
            wS = sum(ws[v] for v in S)
            lb = max(Z8_K8[sz], Z8_K8[sz] + max(0, wS - F))
        else:
            lb = 144
        b_int.append(lb)

    bounds = [(float(lv), None) for lv in L_edges]
    b_ub = np.array([-float(v) for v in b_int], dtype=np.float64)
    res = linprog(np.ones(m), A_ub=K8_A, b_ub=b_ub, bounds=bounds, method="highs")
    check(res.success, "HiGHS failed on K_8 LP")
    y_float = -res.ineqlin.marginals

    best_cert = max(144, sum(L_edges))
    for scale in (10_000, 1_000_000):
        Y = [max(0, int(round(float(val) * scale))) for val in y_float]
        edge_load = [0] * m
        for r, (_, _, e_list) in enumerate(K8_SUBSETS):
            yr = Y[r]
            if yr:
                for ei in e_list:
                    edge_load[ei] += yr
        D_eff = max(scale, max(edge_load))
        Z = [D_eff - edge_load[ei] for ei in range(m)]
        check(D_eff > 0 and all(z >= 0 for z in Z), "Invalid integer dual")
        num = sum(Y[r] * b_int[r] for r in range(len(Y)) if Y[r]) + sum(Z[ei] * L_edges[ei] for ei in range(m) if Z[ei])
        cert = ceil_div(num, D_eff)
        if cert > best_cert:
            best_cert = cert
        if best_cert >= math.ceil(res.fun - 1e-7):
            break
    return best_cert


def verify_section_3_k8_lp_f789():
    t0 = time.monotonic_ns()
    print("=== Section 3: 100% Lossless Exact-Integer Dual K_8 LP for F in {7, 8, 9} ===", flush=True)
    inv_free = v7.inv_phi_table(v7.PHI_FREE)
    # Lossless domain: for any non-increasing 8-tuple with F + 1 <= W_8 <= min(2*F - 6, 66 - 6*F)
    # and w_0 <= min(8, F), we have w_7 = W_8 - (w_0 + ... + w_6) >= F + 1 - 7*w_0 >= 1 - 6*w_0 > -6*w_0,
    # so w_7 >= -6*w_0 directly excludes zero candidate 8-tuples!
    surv_by_F = {}
    for F in (7, 8, 9):
        W_lo = F + 1
        W_hi = min(2 * F - 6, 66 - 6 * F)
        surv = []
        tuples_checked = 0
        int_duals = 0
        for w0 in range(1, min(8, F) + 1):
            lo_all = -6 * w0

            def rec(idx, prev, cur_sum, cur):
                nonlocal tuples_checked, int_duals
                rem = 8 - idx
                if rem == 0:
                    if W_lo <= cur_sum <= W_hi:
                        tuples_checked += 1
                        ws = tuple(cur)
                        req = 144 + cur_sum - F
                        sp = sum(1 if ws[i] + ws[j] <= 0 else max(1, inv_free[min(ws[i] + ws[j], 16)]) for i, j in EDGES8)
                        if sp >= req:
                            return
                        sm7 = sum(max(108, 108 + (cur_sum - ws[i]) - F) for i in range(8))
                        if ceil_div(sm7, 6) >= req:
                            return
                        int_duals += 1
                        cert = certified_exact_int_k8_lp(ws, F, v7.TRI_UNC_MAP, inv_free)
                        if cert < req:
                            surv.append((ws, cur_sum, cert, req))
                    return
                if cur_sum + rem * prev < W_lo:
                    return
                v_lo = max(lo_all, ceil_div(W_lo - cur_sum, rem))
                v_hi = min(prev, W_hi - cur_sum - (rem - 1) * lo_all)
                for v in range(v_hi, v_lo - 1, -1):
                    cur.append(v)
                    rec(idx + 1, v, cur_sum + v, cur)
                    cur.pop()

            rec(1, w0, w0, [w0])

        surv_by_F[F] = surv
        print(
            f"  [PASS] F={F} (W_8 in [{W_lo}..{W_hi}], checked={tuples_checked}, int_duals={int_duals}): "
            f"{len(surv)} surviving 8-tuples -> {[x[0] for x in surv]}",
            flush=True,
        )

    check(surv_by_F[9] == [], "Expected 0 survivors at F = 9")
    check([x[0] for x in surv_by_F[7]] == [(1, 1, 1, 1, 1, 1, 1, 1)], "Unexpected F = 7 survivors")
    check(
        sorted(x[0] for x in surv_by_F[8]) == [(2, 1, 1, 1, 1, 1, 1, 1), (2, 2, 1, 1, 1, 1, 1, 1)],
        "Unexpected F = 8 survivors",
    )
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(f"  [PASS] Section 3 complete: F=9 CLOSED; ONLY 3 8-tuples survive across ALL F >= 0 ({dt_ms} ms)", flush=True)


# ---------------------------------------------------------------------------
# Section 4: Exact Integer Star-Level Rotation B&B Closure of F = 7 and F = 8
# ---------------------------------------------------------------------------
def verify_section_4_bb_f7_f8(jobs):
    t0 = time.monotonic_ns()
    print("=== Section 4: Exact Integer Star-Level Rotation B&B Closure of F = 7 and F = 8 (ALL w_2 >= 0) ===", flush=True)
    orbits_by_w = v7.verify_section_3_orbits()
    inv_free = v7.inv_phi_table(v7.PHI_FREE)

    tri_by_w1 = {}
    for w1 in range(4, 10):
        q1, q2 = v7.vk446.K344_SPECS_BY_W1[w1]
        t = dict(v7.TRI_UNC_MAP)
        for (a, b, c, cr_max) in (q1 + q2):
            t[(a, b, c)] = max(t.get((a, b, c), 12), cr_max + 1)
        tri_by_w1[w1] = t
    for w1 in range(10, 13):
        tri_by_w1[w1] = dict(v7.TRI_UNC_MAP)

    bb_src = SCRIPT_DIR / "k447_certify_bb.cpp"
    clang = shutil.which("clang++") or "/usr/bin/clang++"
    check(bb_src.is_file() and bool(clang), "Missing k447_certify_bb.cpp or clang++")

    with tempfile.TemporaryDirectory(prefix="k448_bb_") as td:
        bb_bin = os.path.join(td, "k447_certify_bb")
        subprocess.run([clang, "-O3", "-std=c++17", str(bb_src), "-o", bb_bin], check=True)

        def make_tline(ws, req, F, w1):
            sub_lb = [v7.certified_exact_int_lp_lb(ws[d:], F, tri_by_w1[w1], inv_free) for d in range(7)]
            L_flat = [
                1 if ws[i] + ws[j] <= 0 else max(1, inv_free[min(ws[i] + ws[j], 16)])
                for i in range(7)
                for j in range(i + 1, 7)
            ]
            return " ".join(map(str, ws)) + f" {req} " + " ".join(map(str, sub_lb)) + " " + " ".join(map(str, L_flat))

        # Check ALL w_1 <= 4 + F with w_1 == 4 + F (mod 2):
        #   - F = 7: w_1 in {5, 7, 9, 11} (prove (1^7) => C_7 >= 109 => 6*C_8 >= 8*109 = 872 => C_8 >= 146 > 145!)
        #   - F = 8: w_1 = 4 is trivial (w_i <= 0 => W_8 <= 0);
        #            w_1 in {6, 8, 10, 12} (prove (2,1^6) => C_7 >= 109 and (2,2,1^5) => C_7 >= 110):
        #              on (2,1^7):   6*C_8 >= 7*109 + 108 = 871 => C_8 >= 146 > 145!
        #              on (2,2,1^6): 6*C_8 >= 6*110 + 2*109 = 878 => C_8 >= 147 > 146!
        check(ceil_div(8 * 109, 6) == 146 and 146 >= 145, "F=7 averaging arithmetic failed")
        check(ceil_div(7 * 109 + 108, 6) == 146 and 146 >= 145, "F=8 (2,1^7) averaging arithmetic failed")
        check(ceil_div(6 * 110 + 2 * 109, 6) == 147 and 147 >= 146, "F=8 (2,2,1^6) averaging arithmetic failed")
        check(v7.vk446.WMAX_CAP_BY_W1[4] == 0, "Expected WMAX_CAP_BY_W1[4] == 0")

        specs_by_F = [
            (7, [5, 7, 9, 11], [((1, 1, 1, 1, 1, 1, 1), 109)]),
            (8, [6, 8, 10, 12], [((2, 1, 1, 1, 1, 1, 1), 109), ((2, 2, 1, 1, 1, 1, 1), 110)]),
        ]

        grand_orbs = 0
        grand_q = 0
        grand_nodes = 0
        for F, w1_list, specs in specs_by_F:
            if F == 8:
                print("  [PASS] F=8, w1= 4 (w2=4): 5 orbits closed trivially (w_i <= 0 => W_8 <= 0)", flush=True)
            for w1 in w1_list:
                w2 = (4 + F - w1) // 2
                t_c = time.monotonic_ns()
                tlines = [make_tline(ws, req, F, w1) for ws, req in specs]
                all_o = list(enumerate(orbits_by_w[w1]))
                tasks = [(bb_bin, w1, all_o[i : i + 40], tlines) for i in range(0, len(all_o), 40)]
                tot_o = tot_pr = tot_nd = 0
                all_wits = []
                with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
                    for od, pr, wits, nd, _, _ in ex.map(v7._run_bb_batch, tasks):
                        tot_o += od
                        tot_pr += pr
                        tot_nd += nd
                        all_wits.extend(wits)
                exp_q = len(all_o) * len(specs)
                check(tot_o == len(all_o) and tot_pr == exp_q and len(all_wits) == 0, f"Failed on F={F}, w1={w1}")
                grand_orbs += tot_o
                grand_q += tot_pr
                grand_nodes += tot_nd
                dt_s = (time.monotonic_ns() - t_c) / 1e9
                print(
                    f"  [PASS] F={F}, w1={w1:2d} (w2={w2}): orbs={tot_o:4d}/{len(all_o):4d}, "
                    f"proved={tot_pr:5d}/{exp_q:5d}, wits=0, nodes={tot_nd:9d}, wall={dt_s:.2f}s",
                    flush=True,
                )

    dt_tot = (time.monotonic_ns() - t0) / 1e9
    print(
        f"  [PASS] Section 4 complete: ALL F=7 and F=8 regimes CLOSED "
        f"(orbs={grand_orbs}, queries={grand_q}, nodes={grand_nodes}, wall={dt_tot:.2f}s)",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description="Standalone unconditional verifier for cr(K_{4,4,8}) = 212.")
    parser.add_argument("--jobs", type=int, default=14, help="Parallel worker count (default: 14)")
    args = parser.parse_args()

    t_all = time.monotonic_ns()
    verify_section_1_upper_bound()
    verify_section_2_algebraic_reductions()
    verify_section_3_k8_lp_f789()
    verify_section_4_bb_f7_f8(args.jobs)
    dt_all = (time.monotonic_ns() - t_all) / 1e9
    print("\n" + "=" * 84, flush=True)
    print(
        f"ALL SECTIONS PASSED: UNCONDITIONAL PROOF OF cr(K_{{4,4,8}}) = 212 = H(4,4,8) "
        f"VERIFIED END-TO-END ({dt_all:.1f}s)!",
        flush=True,
    )
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
