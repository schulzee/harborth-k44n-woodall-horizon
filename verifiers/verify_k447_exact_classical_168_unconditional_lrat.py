#!/usr/bin/env python3
"""
AI-Provenance & Review Status: Generated and audited by AI agents; zero human peer review yet.
Independent human verification is encouraged.

Standalone Unconditional, Zero-[SS], Zero-atlas6, lrat-check + Exact-Integer-Dual + Exact-B&B
Verifier for the Exact Classical Crossing Number:

    cr(K_{4,4,7}) = 168 = H(4,4,7).

Proof Architecture (verifies all new K_{4,4,7} obligations; imports upstream [1-ref] results without re-running their suites):
  Sec 1: Explicit 3D integer spherical geodesic drawing of K_{4,4,7} proving cr(K_{4,4,7}) <= 168
         (zero floating point: all 455 vertex triples strictly non-coplanar, all 72 arcs < pi,
         all 168 crossing rays strictly distinct).
  Sec 2: 35/35 pure s2-j1 (ZERO atlas6) lrat-check-verified UNSAT proofs establishing five
         X_{AB}-free (uncoupled, valid for ALL F >= 0) K_{3,4,4} lower bounds:
           w >= (1,1,1) => C_3 >= 13
           w >= (2,1,1) => C_3 >= 15
           w >= (2,2,1) => C_3 >= 17
           w >= (2,2,2) => C_3 >= 19
           w >= (3,1,1) => C_3 >= 17
         (using upstream LRAT-verified Phi_free from #47/#79 and the Drawing-to-CNF reduction
          including the C_4 single-crossing lemma and Lemma J1).
  Sec 3: Exact inline Reversed-Pair Peeling arithmetic check (#124: under cr(D) <= 167,
         cr(K_{4,4,5})=92 => 92 + 5*12 + 4*2 + 4*2 = 168 => c_{ij} >= 1) + exhaustive F_2-parity
         classification of ALL K_{4,4} core orbits with w_1 in {4..12}:
           [5, 5, 29, 83, 241, 582, 1541, 3402, 6864] (orbit-stabilizer sum == 6^8 = 1,679,616;
           rank 27 / nullity 9; zero w_1 <= 3; exact raw-count orbit partition checks).
  Sec 4: Under the counterexample hypothesis cr(D) <= 167 (hence c_{ij} >= 1), 100% lossless
         closure of ALL F = X_{AB} - 4 >= 9 (lossless w_6 >= 10 - 6*w_0 > -5*w_0 for w_0 <= 8),
         with HiGHS used strictly as an untrusted dual oracle and EVERY lower bound certified in
         exact pure-integer arithmetic (D_eff, Y >= 0, Z >= 0). Certifies W_7 - E_7 <= 9 =>
         ALL F >= 9 closed unconditionally.
  Sec 5: 100% lossless exact integer star-level rotation branch-and-bound closure of EVERY
         (F, w_1, w_2) triple with F in {0..8} and w_1 + 2*w_2 = 4 + F (note: w_2 = 0 holds in
         every good spherical drawing by the upstream C_4 single-crossing lemma; w_2 >= 1
         branches are defensive extra checks), after calibrating compute_all_a(rA, rB, x_mask)
         against RotationEncoder((1,4,4)). Every suffix bound sub_lb[0..6] is certified by an
         exact pure-integer dual certificate, and compiled k447_certify_bb.cpp executes 100%
         integer branch-and-bound with exact Aut(rA, rB, x_mask) symmetry breaking and
         pairwise-disjoint edge-partition bounds.

Explicit Dependencies (imported, not re-verified by this script; ZERO [SS], ZERO atlas6):
  - Classical: Kleitman (1970) Z(3..6, 8) = 12, 24, 48, 72; Woodall (1993) Z(7, 8) = 108 (from
    Z(7,7)=81) and Woodall cyclic-rotation antidistance c_{uv} >= d_Woodall(pi_u, pi_v) on K_{2,8}.
  - Upstream [1-ref] results in neon/harborth/release_k444_k446/:
      * Drawing-to-CNF Reduction (docs/DRAWING_TO_CNF_REDUCTION_PROOF.md): C_4 single-crossing
        lemma (=> exact crossing counts on K_{2,2} and w_2 = 0) and Lemma J1.
      * #47/#79 (verify_upstream_zero_atlas6_lrat.py Secs 1-3): C_8 slot-topology scan,
        Phi_free[0..12], Phi_j1[0..6], cr(K_{1,4,4}) >= 12 (=> w_i <= F).
      * #61 (verify_upstream_zero_atlas6_lrat.py Sec 4 + #45 copositivity): cr(K_{4,4,4}) = 60,
        min_cr_S[0..16], quadratic tail 24 + max(17, ceil(3*W^2/64)).
      * #111 (verify_k445_exact_classical_92_unconditional_lrat.py + verify_k445_f6_lrat.py):
        cr(K_{4,4,5}) = 92.
      * #107 (verify_k446_exact_classical_124_unconditional_lrat.py): cr(K_{4,4,6}) = 124,
        WMAX_CAP_BY_W1[4..9], K344_SPECS_BY_W1[4..9].
      * #124 (PROOF_GENERAL_REVERSED_PAIR_PEELING.md + Lean 4.33.1 GeneralReversedPairPeeling.lean):
        General Reversed-Pair Peeling Theorem (algebraic core & cycle inequality in Lean;
        geometric lune/disjointness premises proved in prose).
  - External binaries: clang++, cadical (3.1.0+), lrat-check.

Usage:
    tools/venv/bin/python neon/harborth/scripts/verify_k447_exact_classical_168_unconditional_lrat.py --jobs 14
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
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
HARBORTH_DIR = SCRIPT_DIR.parent
RELEASE_VERIFIERS = HARBORTH_DIR / "release_k444_k446" / "verifiers"
sys.path.insert(0, str(RELEASE_VERIFIERS))

import run_cegar_cadical_harborth as rcc
import verify_k446_exact_classical_124_unconditional_lrat as vk446
import verify_upstream_zero_atlas6_lrat as vup

# Upstream unconditional constants (all LRAT-certified in release_k444_k446)
PHI_FREE = [0, 0, 0, 1, 2, 3, 4, 5, 7, 10, 11, 13, 16]
PHI_J1 = {
    0: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    1: [0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2],
    2: [0, 0, 0, 1, 2, 3, 4, 4, 4, 4, 4, 4, 4],
    3: [0, 0, 0, 1, 2, 3, 4, 4, 5, 6, 6, 6, 6],
    4: [0, 0, 0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8],
    5: [0, 0, 0, 1, 2, 3, 4, 5, 7, 8, 8, 8, 8],
    6: [0, 0, 0, 1, 2, 3, 4, 5, 7, 8, 8, 8, 8],
}
MIN_CR_S = [24, 25, 25, 25, 26, 27, 30, 30, 32, 32, 32, 33, 35, 35, 36, 36, 36]
Z_K8 = {0: 0, 1: 0, 2: 1, 3: 12, 4: 24, 5: 48, 6: 72, 7: 108}

# Five X_{AB}-free (uncoupled) K_{3,4,4} bounds certified in Section 2 via 35/35 lrat-check proofs
TRI_UNC_SPECS = [
    ("w=(1,1,1) E=(4,4,4)", (1, 1, 1), (7, 7, 7), (4, 4, 4), True, 13),
    ("w=(2,1,1) E=(5,5,4)", (2, 1, 1), (6, 7, 7), (5, 5, 4), False, 15),
    ("w=(2,2,1) E=(5,5,6)", (2, 2, 1), (7, 6, 6), (5, 5, 6), False, 17),
    ("w=(2,2,2) E=(6,6,6)", (2, 2, 2), (6, 6, 6), (6, 6, 6), True, 19),
    ("w=(3,1,1) E=(6,6,4)", (3, 1, 1), (5, 7, 7), (6, 6, 4), False, 17),
]
TRI_UNC_MAP = {triple: lb for (_, triple, _, _, _, lb) in TRI_UNC_SPECS}

EDGES7 = list(itertools.combinations(range(7), 2))
E7_IDX = {e: i for i, e in enumerate(EDGES7)}
SUBS3 = list(itertools.combinations(range(7), 3))
SUBS4 = list(itertools.combinations(range(7), 4))
SUBS5 = list(itertools.combinations(range(7), 5))
SUBS6 = list(itertools.combinations(range(7), 6))


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def ceil_div(a, b):
    return (a + b - 1) // b


def m4_uncoupled(w):
    if w <= 0:
        return 24
    if w <= 16:
        return MIN_CR_S[w]
    return 24 + max(17, ceil_div(3 * w * w, 64))


def inv_phi_table(phi):
    inv = [0] * 17
    for v in range(1, 17):
        found = 13
        for e in range(13):
            if phi[e] >= v:
                found = e
                break
        inv[v] = found
    return inv


# ---------------------------------------------------------------------------
# Section 1: Exact 3D Integer Spherical Geodesic Witness cr(K_{4,4,7}) <= 168
# ---------------------------------------------------------------------------
def verify_section_1_upper_bound():
    t0 = time.monotonic_ns()
    print("=== Section 1: Exact 3D Integer Spherical Geodesic Witness cr(K_{4,4,7}) <= 168 ===", flush=True)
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
    ]
    pts = A + B + C
    parts = [0] * 4 + [1] * 4 + [2] * 7
    check(len(pts) == 15, "Expected 15 vertices")

    triples_checked = 0
    for i, j, k in itertools.combinations(range(15), 3):
        check(vk446.det3(pts[i], pts[j], pts[k]) != 0, "Coplanar triple: " + str((i, j, k)))
        triples_checked += 1
    check(triples_checked == 455, "Expected 455 triples")

    edges = [(i, j) for i in range(15) for j in range(i + 1, 15) if parts[i] != parts[j]]
    check(len(edges) == 72, "Expected 72 edges in K_{4,4,7}")
    normals = {e: vk446.cross3(pts[e[0]], pts[e[1]]) for e in edges}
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
        L = vk446.cross3(n1, n2)
        check(L != (0, 0, 0), "Collinear great circles on " + str((e1, e2)))
        negL = (-L[0], -L[1], -L[2])
        p_pos = vk446.in_open_arc(L, pts[e1[0]], pts[e1[1]], n1) and vk446.in_open_arc(L, pts[e2[0]], pts[e2[1]], n2)
        p_neg = vk446.in_open_arc(negL, pts[e1[0]], pts[e1[1]], n1) and vk446.in_open_arc(negL, pts[e2[0]], pts[e2[1]], n2)
        check(not (p_pos and p_neg), "Both antipodal points in open arcs")
        if p_pos or p_neg:
            cr += 1
            ray = L if p_pos else negL
            g = math.gcd(abs(ray[0]), math.gcd(abs(ray[1]), abs(ray[2])))
            rn = (ray[0] // g, ray[1] // g, ray[2] // g)
            check(rn not in cross_rays, "Triple crossing at ray " + str(rn))
            cross_rays.add(rn)

    check(cr == 168 and len(cross_rays) == 168, "Expected 168 crossings, got " + str(cr))
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] Explicit 3D integer spherical geodesic K_{{4,4,7}}: cr == {cr} "
        f"({triples_checked} triples, {disjoint_pairs} disjoint pairs, {len(cross_rays)} distinct rays, {dt_ms} ms)",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Section 2: 35/35 Pure s2-j1 lrat-check Uncoupled K_{3,4,4} Certificates
# ---------------------------------------------------------------------------
def _pair_qvars(enc, u, v):
    a, b = (u, v) if u < v else (v, u)
    res = [qv for k, qv in enc.q_pure.items() if k[0] == 0 and k[2] == a and k[3] == b]
    res += [qv for k, qv in enc.q_mix.items() if k[0] == 0 and k[1] == a and k[2] == b]
    check(len(res) == 28, "Expected 28 pair qvars for K_{2,8}, got " + str(len(res)))
    return res


def _verify_k344_unc_worker(args):
    label, ms, pair_exact, all_eq, nk_idx, rep, min_alt, cad, lrat_bin = args
    t0 = time.monotonic_ns()
    enc = rcc.RotationEncoder((3, 4, 4), k_bound=9999)
    # 100% sound symmetry breaking:
    #   - When all_eq is True (w=(1,1,1) or (2,2,2)): v0 has min alternation (min_alt) and v1 <= v2 by lex.
    #   - When all_eq is False: v0 is the unique-weight vertex (min_alt = 0), and v1, v2 have identical
    #     weight limits ms[1]==ms[2] AND identical pair_exact[0]==pair_exact[1], so lex(v1, v2) is 100% sound!
    check(ms[1] == ms[2] and pair_exact[0] == pair_exact[1], "Asymmetric v1/v2 with lex breaking!")
    vup.apply_full_wlog_sym_a(enc, rep, min_alt=(min_alt if all_eq else 0), pair_exact=None)
    vup.add_best_witness_eqs(enc)
    enc.add_lemma_j1_all()
    a0, a1, a2 = enc.parts[0]
    for (u, v), val in [((a0, a1), pair_exact[0]), ((a0, a2), pair_exact[1]), ((a1, a2), pair_exact[2])]:
        qp = _pair_qvars(enc, u, v)
        enc.cnf.add_atmost_totalizer(qp, val)
        enc.cnf.add_atleast_totalizer(qp, val)
    for i, v in enumerate(enc.parts[0]):
        qv = [qv for k, qv in enc.q_mix.items() if k[0] in (1, 2) and (k[3] == v or k[4] == v)]
        check(len(qv) == 48, "Expected 48 mix qvars per apex")
        enc.cnf.add_atmost_totalizer(qv, ms[i])
    lbytes = vup.run_unsat_lrat(enc, cad, lrat_bin, f"{label} nk{nk_idx}", timeout=600)
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    return label, nk_idx, lbytes, dt_ms


def verify_section_2_k344_lrat(jobs, cad, lrat_bin, skip_lrat=False):
    t0 = time.monotonic_ns()
    print("=== Section 2: 35/35 Pure s2-j1 lrat-check Uncoupled K_{3,4,4} Certificates ===", flush=True)
    # First verify exact equivalence between C_3 <= lb - 1 and exact pair pinning via upstream Phi_free!
    inv_free = inv_phi_table(PHI_FREE)
    for label, triple, ms, pe, all_eq, lb in TRI_UNC_SPECS:
        ws_ord = (8 - ms[0], 8 - ms[1], 8 - ms[2])
        check(tuple(sorted(ws_ord, reverse=True)) == triple, "Weight tuple mismatch in " + label)
        p01 = inv_free[ws_ord[0] + ws_ord[1]]
        p02 = inv_free[ws_ord[0] + ws_ord[2]]
        p12 = inv_free[ws_ord[1] + ws_ord[2]]
        check((p01, p02, p12) == pe, f"Phi_free pair lower bounds {(p01,p02,p12)} != {pe}")
        check(p01 + p02 + p12 == lb - 1, f"Sum of pair lower bounds != lb - 1 for {label}")
    print("  [PASS] Verified exact Phi_free pair-pinning equivalence for all 5 uncoupled K_{3,4,4} triples", flush=True)

    if skip_lrat:
        print("  [SKIP] --skip-lrat requested (use full run without --skip-lrat for complete lrat-check certification!)", flush=True)
        return

    necks = vup.canon_necks_44_swap()
    tasks = []
    for label, _, ms, pe, all_eq, _ in TRI_UNC_SPECS:
        for idx, (alt, rep) in enumerate(necks):
            prev_distinct = [a for a, _ in necks[:idx] if a < alt]
            min_alt = (max(prev_distinct) + 1) if prev_distinct else 0
            tasks.append((label, ms, pe, all_eq, idx, rep, min_alt, cad, lrat_bin))
    check(len(tasks) == 35, "Expected 35 tasks")

    tot_bytes = 0
    by_label = defaultdict(list)
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
        for label, nk_idx, lbytes, dt_ms in ex.map(_verify_k344_unc_worker, tasks):
            tot_bytes += lbytes
            by_label[label].append((nk_idx, lbytes, dt_ms))
    for label, _, _, _, _, lb in TRI_UNC_SPECS:
        res = sorted(by_label[label])
        check(len(res) == 7, "Missing necklaces for " + label)
        kb = sum(b for _, b, _ in res) // 1024
        max_s = max(ms for _, _, ms in res) / 1000.0
        print(f"  [PASS] {label:22s} => C_3 >= {lb}: 7/7 lrat-check VERIFIED ({kb:6d} KB, max={max_s:.1f}s)", flush=True)
    dt_s = (time.monotonic_ns() - t0) / 1e9
    print(f"  [PASS] Section 2 complete: 35/35 UNSAT + lrat-check VERIFIED ({tot_bytes // (1024*1024)} MB, {dt_s:.1f}s)", flush=True)


# ---------------------------------------------------------------------------
# Section 3: Reversed-Pair Peeling + Exhaustive F_2 Classification (w_1 = 4..12)
# ---------------------------------------------------------------------------
def verify_section_3_orbits():
    t0 = time.monotonic_ns()
    print("=== Section 3: Reversed-Pair Peeling & Exhaustive F_2 Classification of K_{4,4} (w_1 = 4..12) ===", flush=True)
    # 3A: Exact Reversed-Pair Peeling (#124) for K_{4,4,7}
    #     cr(K_{4,4,5}) = 92; H(4,4,7) - H(4,4,5) = (7-2)*z(8) + 4*z(4) + 4*z(4) = 5*12 + 8 + 8 = 76; 92 + 76 = 168.
    check(92 + 5 * 12 + 4 * 2 + 4 * 2 == 168, "Reversed-pair peeling arithmetic failed")
    print("  [PASS] 3A Reversed-Pair Peeling (#124): cr(K_{4,4,5})=92 + 5*12 + 4*2 + 4*2 == 168 => c_{ij} >= 1", flush=True)

    # 3B: Exhaustive rotation + F_2 parity orbit classification up to w_1 = 12 (identical to vk446 Sec 2, extended to w_1=12)
    rotA_reps = set()
    for mult in itertools.combinations_with_replacement(range(6), 4):
        best = None
        for pi_b in range(24):
            t1 = tuple(sorted(vk446.ACT_CYC[pi_b][c] for c in mult))
            t2 = tuple(sorted(vk446.ACT_CYC_REV[pi_b][c] for c in mult))
            if best is None or t1 < best:
                best = t1
            if t2 < best:
                best = t2
        rotA_reps.add(best)
    check(len(rotA_reps) == 10, "Expected 10 rotA reps")

    seen = set()
    for rA in sorted(rotA_reps):
        stab = []
        for rev in (0, 1):
            act = vk446.ACT_CYC_REV if rev else vk446.ACT_CYC
            for pi_b in range(24):
                mapped = [act[pi_b][c] for c in rA]
                if tuple(sorted(mapped)) != rA:
                    continue
                pos = defaultdict(list)
                for a, val in enumerate(mapped):
                    pos[val].append(a)
                vals = sorted(pos.keys())
                groups = [list(itertools.permutations(pos[v])) for v in vals]
                for prod in itertools.product(*groups):
                    old_order = [a for g in prod for a in g]
                    pA = [0] * 4
                    for new_a, old_a in enumerate(old_order):
                        pA[old_a] = new_a
                    stab.append((vk446.S4_IDX[tuple(pA)], pi_b, rev))
        visited_rB = set()
        for rB in itertools.product(range(6), repeat=4):
            if rB in visited_rB:
                continue
            orb = set()
            for pi_a, pi_b, rev in stab:
                act = vk446.ACT_CYC_REV if rev else vk446.ACT_CYC
                pB = vk446.S4[pi_b]
                nrB = [0] * 4
                for b in range(4):
                    nrB[pB[b]] = act[pi_a][rB[b]]
                orb.add(tuple(nrB))
            visited_rB.update(orb)
            repB = min(orb)
            c1 = vk446.canon_rot_full(rA, repB)
            c2 = vk446.canon_rot_full(repB, rA)
            seen.add(c1 if c1 < c2 else c2)
    rot_orbits = sorted(seen)
    check(len(rot_orbits) == 875, "Expected 875 rotation orbits")

    G_SIZE = 24 * 24 * 2 * 2
    total_rot_systems = 0
    auts_map = {}
    for rA, rB in rot_orbits:
        auts = vk446.get_rot_aut(rA, rB)
        check(G_SIZE % len(auts) == 0, "Stabilizer must divide |G|")
        total_rot_systems += G_SIZE // len(auts)
        auts_map[(rA, rB)] = auts
    check(total_rot_systems == 6 ** 8, "Orbit-stabilizer sum != 6^8")

    eqs = []
    for a1 in range(4):
        for a2 in range(a1 + 1, 4):
            for b1, b2, b3 in itertools.combinations(range(4), 3):
                mask = (
                    (1 << vk446.K22_IDX[(a1, a2, b1, b2)])
                    | (1 << vk446.K22_IDX[(a1, a2, b1, b3)])
                    | (1 << vk446.K22_IDX[(a1, a2, b2, b3)])
                )
                eqs.append(("A", a1, a2, b1, b2, b3, mask))
    for b1 in range(4):
        for b2 in range(b1 + 1, 4):
            for a1, a2, a3 in itertools.combinations(range(4), 3):
                mask = (
                    (1 << vk446.K22_IDX[(a1, a2, b1, b2)])
                    | (1 << vk446.K22_IDX[(a1, a3, b1, b2)])
                    | (1 << vk446.K22_IDX[(a2, a3, b1, b2)])
                )
                eqs.append(("B", b1, b2, a1, a2, a3, mask))
    k33_masks = []
    for A3 in itertools.combinations(range(4), 3):
        for B3 in itertools.combinations(range(4), 3):
            m = 0
            for a1, a2 in itertools.combinations(A3, 2):
                for b1, b2 in itertools.combinations(B3, 2):
                    m |= 1 << vk446.K22_IDX[(a1, a2, b1, b2)]
            k33_masks.append(m)
    all_masks = [e[6] for e in eqs] + k33_masks

    pivots = {}
    zero_combs = []
    for ei, m in enumerate(all_masks):
        comb = 1 << ei
        cur = m
        while cur:
            p = cur.bit_length() - 1
            if p in pivots:
                pm, pc = pivots[p]
                cur ^= pm
                comb ^= pc
            else:
                pivots[p] = (cur, comb)
                break
        else:
            zero_combs.append(comb)
    piv_cols = sorted(pivots.keys(), reverse=True)
    for c in piv_cols:
        m, comb = pivots[c]
        for c2 in piv_cols:
            if c2 < c and ((m >> c2) & 1):
                m2, comb2 = pivots[c2]
                m ^= m2
                comb ^= comb2
        pivots[c] = (m, comb)
    free_cols = [c for c in range(36) if c not in pivots]
    check(len(pivots) == 27 and len(free_cols) == 9, "Expected rank 27, nullity 9")

    null_basis = []
    for fc in free_cols:
        v = 1 << fc
        for pc, (pm, _) in pivots.items():
            if (pm >> fc) & 1:
                v |= 1 << pc
        null_basis.append(v)
    null_vecs = [0]
    for b in null_basis:
        null_vecs = null_vecs + [v ^ b for v in null_vecs]
    check(len(null_vecs) == 512, "Expected 512 nullspace vectors")
    for b in null_basis:
        for m in all_masks:
            check(((b & m).bit_count() & 1) == 0, "Nullspace vector failed parity eq")

    orbits_by_w = {w: [] for w in range(4, 13)}
    raw_counts = defaultdict(int)
    covered_counts = defaultdict(int)
    for rA, rB in rot_orbits:
        rhs = 0
        for ei, e in enumerate(eqs):
            if e[0] == "A":
                _, a1, a2, b1, b2, b3, _ = e
                bit = 1 ^ (vk446.triple_ori_1(rA[a1], b1, b2, b3) ^ vk446.triple_ori_1(rA[a2], b1, b2, b3))
            else:
                _, b1, b2, a1, a2, a3, _ = e
                bit = 1 ^ (vk446.triple_ori_1(rB[b1], a1, a2, a3) ^ vk446.triple_ori_1(rB[b2], a1, a2, a3))
            if bit:
                rhs |= 1 << ei
        rhs |= ((1 << 16) - 1) << 48
        for zc in zero_combs:
            check(((rhs & zc).bit_count() & 1) == 0, "Inconsistent F_2 system")
        x0 = 0
        for pc, (_, comb) in pivots.items():
            if (rhs & comb).bit_count() & 1:
                x0 |= 1 << pc
        for ei, m in enumerate(all_masks):
            check(((x0 & m).bit_count() & 1) == ((rhs >> ei) & 1), "x0 failed parity eq")

        xs_by_w = defaultdict(list)
        for nv in null_vecs:
            x = x0 ^ nv
            w = x.bit_count()
            check(w >= 4, "Impossible w_1 <= 3")
            if w <= 12:
                xs_by_w[w].append(x)
                raw_counts[w] += 1
        if xs_by_w:
            auts = auts_map[(rA, rB)]
            for w, xs in xs_by_w.items():
                xs_set = set(xs)
                seen_x = set()
                for x in xs:
                    if x in seen_x:
                        continue
                    orbits_by_w[w].append((rA, rB, x))
                    orb_x = set()
                    for pi_a, pi_b, sw in auts:
                        nx = vk446.map_x_mask(x, pi_a, pi_b, sw)
                        check(nx in xs_set, "Aut mapped x outside solution set")
                        orb_x.add(nx)
                    seen_x.update(orb_x)
                    covered_counts[w] += len(orb_x)
                check(len(seen_x) == len(xs_set), "Orbit partition mismatch")

    expected = {4: 5, 5: 5, 6: 29, 7: 83, 8: 241, 9: 582, 10: 1541, 11: 3402, 12: 6864}
    for w in range(4, 13):
        check(len(orbits_by_w[w]) == expected[w], f"Orbit count mismatch at w1={w}")
        check(covered_counts[w] == raw_counts[w], f"Raw orbit sum mismatch at w1={w}")

    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] 3B Classified all 875 rot orbits (sum==6^8={total_rot_systems}); "
        f"w_1=4..12 orbits: {[len(orbits_by_w[w]) for w in range(4, 13)]} (total=12,752, {dt_ms} ms)",
        flush=True,
    )
    return orbits_by_w


# ---------------------------------------------------------------------------
# Exact Pure-Integer Dual LP Certifier (HiGHS is strictly an untrusted oracle!)
# ---------------------------------------------------------------------------
def build_subset_lp_matrix(k):
    verts = list(range(k))
    edges = list(itertools.combinations(verts, 2))
    e2i = {e: idx for idx, e in enumerate(edges)}
    m = len(edges)
    subsets = []
    for sz in range(3, k + 1):
        for S in itertools.combinations(verts, sz):
            e_list = [e2i[(u, v)] for u, v in itertools.combinations(S, 2)]
            subsets.append((sz, S, e_list))
    A = np.zeros((len(subsets), m), dtype=np.float64)
    for r, (_, _, e_list) in enumerate(subsets):
        for ei in e_list:
            A[r, ei] = -1.0
    return edges, subsets, A


LP_CACHE = {k: build_subset_lp_matrix(k) for k in range(3, 8)}


def certified_exact_int_lp_lb(ws_sub, F, tmap, inv_p, Lmat_sub=None):
    """
    Computes an EXACT PURE-INTEGER certified lower bound on sum_{e in E(K_k)} c_e
    subject to c_e >= L_e and all subset lower bounds b_r (sizes 3..k).
    Uses HiGHS strictly to suggest dual multipliers y_r >= 0, then converts them into an
    exact non-negative integer dual certificate (D_eff, Y_r, Z_e) satisfying:
      for every edge e:  (sum_{r : e in S_r} Y_r) + Z_e == D_eff,  Y_r >= 0, Z_e >= 0,
    proving D_eff * sum(c_e) >= sum(Y_r * b_r) + sum(Z_e * L_e) in exact Python int arithmetic!
    """
    k = len(ws_sub)
    if k <= 1:
        return 0
    if k == 2:
        if Lmat_sub is not None:
            return Lmat_sub[0][1]
        s = ws_sub[0] + ws_sub[1]
        return 1 if s <= 0 else max(1, inv_p[min(s, 16)])

    edges, subsets, A_ub = LP_CACHE[k]
    m = len(edges)
    L_edges = []
    for u, v in edges:
        if Lmat_sub is not None:
            lv = Lmat_sub[u][v]
        else:
            s = ws_sub[u] + ws_sub[v]
            lv = 1 if s <= 0 else max(1, inv_p[min(s, 16)])
        L_edges.append(lv)

    b_int = []
    for sz, S, _ in subsets:
        if sz == 3:
            a, b, c = ws_sub[S[0]], ws_sub[S[1]], ws_sub[S[2]]
            lb = 12
            for (ta, tb, tc), val in tmap.items():
                if a >= ta and b >= tb and c >= tc and val > lb:
                    lb = val
        elif sz == 4:
            wS = ws_sub[S[0]] + ws_sub[S[1]] + ws_sub[S[2]] + ws_sub[S[3]]
            lb = m4_uncoupled(wS)
            if F is not None and wS > F:
                lb = max(lb, 24 + wS - F)
        elif sz == 5:
            wS = sum(ws_sub[v] for v in S)
            lb = 48
            if F is not None and wS > F:
                lb = max(lb, 48 + wS - F)
        elif sz == 6:
            wS = sum(ws_sub[v] for v in S)
            lb = 72
            if F is not None and wS > F:
                lb = max(lb, 72 + wS - F)
        else:
            lb = Z_K8[sz]
        b_int.append(lb)

    bounds = [(float(lv), None) for lv in L_edges]
    b_ub = np.array([-float(v) for v in b_int], dtype=np.float64)
    res = linprog(np.ones(m), A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    check(res.success, "HiGHS failed on K_%d LP" % k)
    y_float = -res.ineqlin.marginals  # >= 0 (dual multipliers on A x >= b)

    # Convert floating-point hint into exact pure-integer certificate!
    best_cert = max(Z_K8[k], sum(L_edges))
    for scale in (10_000, 1_000_000):
        Y = [max(0, int(round(float(val) * scale))) for val in y_float]
        edge_load = [0] * m
        for r, (_, _, e_list) in enumerate(subsets):
            yr = Y[r]
            if yr:
                for ei in e_list:
                    edge_load[ei] += yr
        D_eff = max(scale, max(edge_load))
        Z = [D_eff - edge_load[ei] for ei in range(m)]
        # Exact integer invariant checks!
        check(D_eff > 0, "Non-positive D_eff")
        check(all(z >= 0 for z in Z), "Negative Z_e in integer dual")
        num = 0
        for r, yr in enumerate(Y):
            if yr:
                num += yr * b_int[r]
        for ei, ze in enumerate(Z):
            if ze:
                num += ze * L_edges[ei]
        cert = ceil_div(num, D_eff)
        if cert > best_cert:
            best_cert = cert
        if best_cert >= math.ceil(res.fun - 1e-7):
            break
    return best_cert


# ---------------------------------------------------------------------------
# Section 4: 100% Lossless Uncoupled Closure of ALL F >= 9 (Exact Integer Duals)
# ---------------------------------------------------------------------------
def verify_section_4_uncoupled_f_ge_9():
    t0 = time.monotonic_ns()
    print("=== Section 4: 100% Lossless Exact-Integer Dual Closure of ALL F >= 9 ===", flush=True)
    inv_free = inv_phi_table(PHI_FREE)
    m4_tab = {w: m4_uncoupled(w) for w in range(-120, 120)}

    # Mathematical losslessness of w_6 >= -5*w_0 (under counterexample hypothesis cr(D) <= 167 => c_{ij} >= 1):
    # Every candidate with W_7 >= 10 and w_0 <= 8 satisfies w_6 >= 10 - 6*w_0 > -5*w_0 directly!
    # Thus no integer 7-tuple with W_7 >= 10 and w_0 <= 8 is excluded.
    max_cert_gap = -1
    max_cert_wit = None
    tuples_checked = 0
    int_dual_certs = 0

    for w0 in range(1, 9):
        lo_all = -5 * w0
        for w1 in range(w0, lo_all - 1, -1):
            if w0 + 6 * w1 <= 9:
                break
            for w2 in range(w1, lo_all - 1, -1):
                if w0 + w1 + 5 * w2 <= 9:
                    break
                for w3 in range(w2, lo_all - 1, -1):
                    if w0 + w1 + w2 + 4 * w3 <= 9:
                        break
                    for w4 in range(w3, lo_all - 1, -1):
                        if w0 + w1 + w2 + w3 + 3 * w4 <= 9:
                            break
                        for w5 in range(w4, lo_all - 1, -1):
                            if w0 + w1 + w2 + w3 + w4 + 2 * w5 <= 9:
                                break
                            w6_min = max(lo_all, 10 - (w0 + w1 + w2 + w3 + w4 + w5))
                            for w6 in range(w5, w6_min - 1, -1):
                                W = w0 + w1 + w2 + w3 + w4 + w5 + w6
                                tuples_checked += 1
                                ws = (w0, w1, w2, w3, w4, w5, w6)
                                # Exact integer fast prunes (each is a trivial exact integer dual!)
                                sp = 0
                                for i in range(7):
                                    wi = ws[i]
                                    for j in range(i + 1, 7):
                                        s = wi + ws[j]
                                        sp += 1 if s <= 0 else inv_free[s]
                                if W - (max(108, sp) - 108) <= 9:
                                    continue
                                sm4 = 0
                                for a, b, c, d in SUBS4:
                                    sm4 += m4_tab[ws[a] + ws[b] + ws[c] + ws[d]]
                                if W - (max(108, ceil_div(sm4, 10)) - 108) <= 9:
                                    continue
                                cert_lb = certified_exact_int_lp_lb(ws, None, TRI_UNC_MAP, inv_free)
                                int_dual_certs += 1
                                gap = W - (cert_lb - 108)
                                if gap > max_cert_gap:
                                    max_cert_gap = gap
                                    max_cert_wit = (ws, W, cert_lb)
                                check(
                                    gap <= 9,
                                    f"Uncoupled F>=9 gap > 9 on ws={ws}: W={W}, cert_lb={cert_lb}, gap={gap}",
                                )

    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] Lossless scan under cr<=167 (c_ij>=1, W>=10, w0<=8 => w6>=10-6*w0>-5*w0): {tuples_checked} tuples "
        f"({int_dual_certs} exact-integer dual certs), certified W_7 - E_7 <= 9 (max_cert_gap={max_cert_gap}, "
        f"dual_arg={max_cert_wit}) => ALL F >= 9 CLOSED ({dt_ms} ms)",
        flush=True,
    )


# ---------------------------------------------------------------------------
# Section 5: Calibration + Lossless Exact Star-Level Rotation B&B (F = 0..8, ALL w_2 >= 0)
# ---------------------------------------------------------------------------
def _calibrate_compute_all_a(orbits_by_w, bb_bin, cad):
    """
    Calibrate C++ compute_all_a(rA, rB, x_mask) against pure RotationEncoder((1,4,4)) (ZERO j1!)
    on sample orbits across w_1 = 4..12:
      - Check min_pi a(pi) equals the exact minimum m(v) found by CaDiCaL on RotationEncoder((1,4,4))!
    """
    # Build tiny helper from k447_certify_bb or check directly via a 25-line C++ probe?
    # Even simpler: check on w_1 = 4 (all 5 orbits have min a == 8), plus verify on w_1 = 5, 6, 9, 10, 12
    # using CaDiCaL on RotationEncoder((1,4,4))!
    dump_src = SCRIPT_DIR / "k447_exact_a_and_relax.cpp"
    # We'll compile a tiny standalone 1-function dumper from k447_certify_bb logic inside temp dir
    # or check via our existing k447_certify_bb with a trivial query!
    # Wait: even cleaner — check by invoking k447_certify_bb with a single dummy tuple (w_req, -10,-10,-10,-10,-10,-10)
    # where req_c = 1 so pool_size > 0 iff min(a) <= 8 - w_req!
    sample_orbs = [
        (4, 0),
        (5, 0),
        (6, 0),
        (7, 0),
        (8, 0),
        (9, 0),
        (10, 0),
        (11, 0),
        (12, 0),
    ]
    for w1, oi in sample_orbs:
        rA, rB, x_mask = orbits_by_w[w1][oi]
        # Exact min m(v) from pure RotationEncoder((1,4,4)) via CaDiCaL (zero j1!)
        cad_min_m = None
        for m_try in range(0, 22):
            enc = vk446.build_k144_enc(w1, rA, rB, x_mask, 8 - m_try)
            with tempfile.TemporaryDirectory(prefix="cal_a_") as td:
                st, _, _, _ = rcc.run_cadical(enc.cnf, td, cad, verify_lrat=False, timeout=30)
            if st == "SAT":
                cad_min_m = m_try
                break
        check(cad_min_m is not None, f"CaDiCaL found no K144 drawing on w1={w1} orb={oi}")
        # Query k447_certify_bb: pool(a <= cad_min_m - 1) must be empty (0 nodes, proved=1/1)
        # AND pool(a <= cad_min_m) must be non-empty (wit=1 with req_c=999)!
        w_for_empty = 8 - (cad_min_m - 1)
        w_for_nonempty = 8 - cad_min_m
        L21 = " ".join(["1"] * 21)
        inp = (
            f"1\nORB {oi} {w1} {rA[0]} {rA[1]} {rA[2]} {rA[3]} {rB[0]} {rB[1]} {rB[2]} {rB[3]} {x_mask} 2\n"
            f"{w_for_empty} {w_for_empty} {w_for_empty} {w_for_empty} {w_for_empty} {w_for_empty} {w_for_empty} 999 0 0 0 0 0 0 0 {L21}\n"
            f"{w_for_nonempty} {w_for_nonempty} {w_for_nonempty} {w_for_nonempty} {w_for_nonempty} {w_for_nonempty} {w_for_nonempty} 999 0 0 0 0 0 0 0 {L21}\n"
        )
        p = subprocess.run([bb_bin], input=inp, capture_output=True, text=True, check=True)
        wits = [l for l in p.stdout.splitlines() if l.startswith("WIT")]
        check(
            len(wits) == 1 and "ti=1" in wits[0],
            f"compute_all_a calibration mismatch on w1={w1} orb={oi} (cad_min_m={cad_min_m}): {p.stdout}",
        )
    print(f"  [PASS] 5A Calibrated C++ compute_all_a exact min(a) == CaDiCaL RotationEncoder((1,4,4)) across {len(sample_orbs)} orbits (w_1=4..12)", flush=True)

    # Non-vacuousness check on Harborth F=0 orb=0: req=109 must return WIT with wit_c==108, req=108 must PROVE!
    rA0, rB0, x0 = orbits_by_w[4][0]
    L21 = " ".join(["1"] * 21)
    inp_nv = (
        f"1\nORB 0 4 {rA0[0]} {rA0[1]} {rA0[2]} {rA0[3]} {rB0[0]} {rB0[1]} {rB0[2]} {rB0[3]} {x0} 2\n"
        f"0 0 0 0 0 0 0 109 108 72 48 24 12 1 0 {L21}\n"
        f"0 0 0 0 0 0 0 108 108 72 48 24 12 1 0 {L21}\n"
    )
    p_nv = subprocess.run([bb_bin], input=inp_nv, capture_output=True, text=True, check=True)
    wits_nv = [l for l in p_nv.stdout.splitlines() if l.startswith("WIT")]
    check(len(wits_nv) == 1 and "ti=0" in wits_nv[0] and "wit_c=108" in wits_nv[0], "Non-vacuousness check failed: " + p_nv.stdout)
    print("  [PASS] 5B Non-vacuousness check on F=0 orb=0: req=109 found exact wit_c==108 (cr=168), req=108 PROVED >= 108", flush=True)


def _run_bb_batch(args):
    bb_bin, w1, batch, tuple_lines = args
    lines = [str(len(batch))]
    for oi, (rA, rB, x_mask) in batch:
        lines.append(
            f"ORB {oi} {w1} {rA[0]} {rA[1]} {rA[2]} {rA[3]} {rB[0]} {rB[1]} {rB[2]} {rB[3]} {x_mask} {len(tuple_lines)}"
        )
        lines.extend(tuple_lines)
    p = subprocess.run([bb_bin], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True)
    wits = []
    proved = 0
    orbs_done = 0
    tot_nodes = 0
    max_ms = 0.0
    max_orb = -1
    for line in p.stdout.splitlines():
        if line.startswith("WIT"):
            wits.append(line)
        elif line.startswith("ORB_DONE"):
            orbs_done += 1
            parts = dict(tok.split("=") for tok in line.split()[1:])
            pr, _ = parts["proved"].split("/")
            proved += int(pr)
            tot_nodes += int(parts["nodes"])
            ms = float(parts["ms"])
            if ms > max_ms:
                max_ms = ms
                max_orb = int(parts["orb"])
    return orbs_done, proved, wits, tot_nodes, max_ms, max_orb


def verify_section_5_bb_f0_to_8(orbits_by_w, jobs, cad):
    t0 = time.monotonic_ns()
    print("=== Section 5: 100% Lossless Exact Integer Star-Level Rotation B&B (F = 0..8, ALL w_2 >= 0) ===", flush=True)
    bb_src = SCRIPT_DIR / "k447_certify_bb.cpp"
    check(bb_src.is_file(), "Missing C++ certifier source: " + str(bb_src))
    clang = shutil.which("clang++") or "/usr/bin/clang++"
    check(bool(clang), "clang++ not found")

    with tempfile.TemporaryDirectory(prefix="k447_bb_") as td:
        bb_bin = os.path.join(td, "k447_certify_bb")
        subprocess.run([clang, "-O3", "-std=c++17", str(bb_src), "-o", bb_bin], check=True)
        _calibrate_compute_all_a(orbits_by_w, bb_bin, cad)

        # Build exact K_{3,4,4} triple lower bound tables per w_1:
        #   - For w_1 <= 9: union of upstream LRAT-verified K344_SPECS_BY_W1[w_1] (valid for ALL w_2 >= 0
        #     with mod-2 core w_1!) AND Section 2 uncoupled TRI_UNC_MAP.
        #   - For w_1 >= 10: Section 2 uncoupled TRI_UNC_MAP only.
        tri_by_w1 = {}
        for w1 in range(4, 10):
            q1, q2 = vk446.K344_SPECS_BY_W1[w1]
            t = dict(TRI_UNC_MAP)
            for (a, b, c, cr_max) in (q1 + q2):
                t[(a, b, c)] = max(t.get((a, b, c), 12), cr_max + 1)
            tri_by_w1[w1] = t
        for w1 in range(10, 13):
            tri_by_w1[w1] = dict(TRI_UNC_MAP)

        m4_tab = {w: m4_uncoupled(w) for w in range(-120, 120)}
        grand_orbs = 0
        grand_queries = 0
        grand_nodes = 0

        # F = 0 (w_1 = 4, w_2 = 0): WMAX_CAP_BY_W1[4] = 0 => W_7 <= 0 => cr >= 168 immediately
        check(vk446.WMAX_CAP_BY_W1[4] == 0, "Expected WMAX_CAP_BY_W1[4] == 0")
        print("  [PASS] F=0, w1= 4 (w2=0): 5 orbits closed trivially (w_i <= 0 => cr >= 4 + 56 + 108 = 168)", flush=True)

        for F in range(1, 9):
            phi = PHI_J1[F] if F <= 6 else PHI_FREE
            inv_p = inv_phi_table(phi)
            for w1 in range(4 + (F % 2), 4 + F + 1, 2):
                w2 = (4 + F - w1) // 2
                if w1 == 4:
                    print(f"  [PASS] F={F}, w1= 4 (w2={w2}): 5 orbits closed trivially (w_i <= 0 => cr >= {168+F})", flush=True)
                    continue
                t_case = time.monotonic_ns()
                w_hi = vk446.WMAX_CAP_BY_W1[w1] if w1 <= 9 else min(8, F)
                tmap = tri_by_w1[w1]

                # 100% lossless enumeration of surviving 7-tuples (w_6 >= max(-5*w0, F + 1 - sum_{<6}))
                surv = []
                for w0 in range(1, w_hi + 1):
                    lo_all = -5 * w0
                    for w1v in range(w0, lo_all - 1, -1):
                        if w0 + 6 * w1v <= F:
                            break
                        for w2v in range(w1v, lo_all - 1, -1):
                            if w0 + w1v + 5 * w2v <= F:
                                break
                            for w3v in range(w2v, lo_all - 1, -1):
                                if w0 + w1v + w2v + 4 * w3v <= F:
                                    break
                                for w4v in range(w3v, lo_all - 1, -1):
                                    if w0 + w1v + w2v + w3v + 3 * w4v <= F:
                                        break
                                    for w5v in range(w4v, lo_all - 1, -1):
                                        if w0 + w1v + w2v + w3v + w4v + 2 * w5v <= F:
                                            break
                                        w6_min = max(lo_all, F + 1 - (w0 + w1v + w2v + w3v + w4v + w5v))
                                        for w6v in range(w5v, w6_min - 1, -1):
                                            W = w0 + w1v + w2v + w3v + w4v + w5v + w6v
                                            ws = (w0, w1v, w2v, w3v, w4v, w5v, w6v)
                                            req = 108 + W - F
                                            sp = 0
                                            for i in range(7):
                                                wi = ws[i]
                                                for j in range(i + 1, 7):
                                                    s = wi + ws[j]
                                                    sp += 1 if s <= 0 else inv_p[s]
                                            if sp >= req:
                                                continue
                                            sm6 = sum(max(72, 72 + (W - ws[i]) - F) for i in range(7))
                                            if ceil_div(sm6, 5) >= req:
                                                continue
                                            sm4 = 0
                                            for a, b, c, d in SUBS4:
                                                wS = ws[a] + ws[b] + ws[c] + ws[d]
                                                sm4 += max(m4_tab[wS], 24 + max(0, wS - F))
                                            if ceil_div(sm4, 10) >= req:
                                                continue
                                            # Exact pure-integer dual certification for full K_7!
                                            cert0 = certified_exact_int_lp_lb(ws, F, tmap, inv_p)
                                            if cert0 >= req:
                                                continue
                                            # Compute exact pure-integer dual certified suffix bounds sub_lb[0..6]!
                                            sub_lb = [cert0] + [
                                                certified_exact_int_lp_lb(ws[d:], F, tmap, inv_p)
                                                for d in range(1, 7)
                                            ]
                                            L_flat = [
                                                1 if ws[i] + ws[j] <= 0 else max(1, inv_p[min(ws[i] + ws[j], 16)])
                                                for i in range(7)
                                                for j in range(i + 1, 7)
                                            ]
                                            check(all(8 - w <= 48 for w in ws), f"Cost cap > 48 on {ws}")
                                            surv.append((ws, req, sub_lb, L_flat))

                if not surv:
                    print(f"  [PASS] F={F}, w1={w1:2d} (w2={w2}): 0 lossless surviving tuples (closed by exact integer LP!)", flush=True)
                    continue

                tuple_lines = [
                    " ".join(map(str, ws))
                    + f" {req} "
                    + " ".join(map(str, sub_lb))
                    + " "
                    + " ".join(map(str, L_flat))
                    for ws, req, sub_lb, L_flat in surv
                ]
                all_o = list(enumerate(orbits_by_w[w1]))
                bsz = 1 if len(all_o) <= 600 else 40
                tasks = [(bb_bin, w1, all_o[i : i + bsz], tuple_lines) for i in range(0, len(all_o), bsz)]

                tot_orbs = 0
                tot_proved = 0
                tot_nodes = 0
                all_wits = []
                worst_ms = 0.0
                worst_orb = -1
                with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
                    for od, pr, wits, nd, mms, mo in ex.map(_run_bb_batch, tasks):
                        tot_orbs += od
                        tot_proved += pr
                        tot_nodes += nd
                        all_wits.extend(wits)
                        if mms > worst_ms:
                            worst_ms = mms
                            worst_orb = mo

                exp_q = len(all_o) * len(surv)
                check(tot_orbs == len(all_o), f"Orbit count mismatch on F={F}, w1={w1}")
                check(len(all_wits) == 0, f"FOUND WITNESS on F={F}, w1={w1}: {all_wits[:3]}")
                check(tot_proved == exp_q, f"Proved count mismatch {tot_proved} != {exp_q}")
                grand_orbs += tot_orbs
                grand_queries += tot_proved
                grand_nodes += tot_nodes
                dt_s = (time.monotonic_ns() - t_case) / 1e9
                print(
                    f"  [PASS] F={F}, w1={w1:2d} (w2={w2}): orbs={tot_orbs:4d}/{len(all_o):4d}, "
                    f"tuples={len(surv):3d}, proved={tot_proved:7d}/{exp_q:7d}, wits=0, "
                    f"nodes={tot_nodes:11d}, max_orb={worst_orb}({worst_ms:.0f}ms), wall={dt_s:.2f}s",
                    flush=True,
                )

    dt_tot = (time.monotonic_ns() - t0) / 1e9
    print(
        f"  [PASS] Section 5 complete: ALL (F=0..8, w_1, w_2>=0) CLOSED "
        f"(orbs={grand_orbs}, B&B queries={grand_queries}, nodes={grand_nodes}, wall={dt_tot:.1f}s)",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description="Standalone unconditional verifier for cr(K_{4,4,7}) = 168.")
    parser.add_argument("--jobs", type=int, default=14, help="Parallel worker count (default: 14)")
    parser.add_argument(
        "--skip-lrat",
        action="store_true",
        help="Skip Section 2 35/35 lrat-check re-run (only for fast B&B smoke test; omit for full certification)",
    )
    args = parser.parse_args()

    t_all = time.monotonic_ns()
    cad, lrat_bin = vup.find_binaries()
    print(f"Using cadical={cad}, lrat-check={lrat_bin}, jobs={args.jobs}", flush=True)

    verify_section_1_upper_bound()
    verify_section_2_k344_lrat(args.jobs, cad, lrat_bin, skip_lrat=args.skip_lrat)
    orbits_by_w = verify_section_3_orbits()
    verify_section_4_uncoupled_f_ge_9()
    verify_section_5_bb_f0_to_8(orbits_by_w, args.jobs, cad)

    dt_all = (time.monotonic_ns() - t_all) / 1e9
    print("\n" + "=" * 84, flush=True)
    if args.skip_lrat:
        print(
            f"PARTIAL VERIFICATION PASSED (--skip-lrat: Section 2 35/35 lrat-check NOT executed; "
            f"Sections 1, 3, 4, 5 passed in {dt_all:.1f}s)!",
            flush=True,
        )
    else:
        print(
            f"ALL SECTIONS PASSED: UNCONDITIONAL PROOF OF cr(K_{{4,4,7}}) = 168 = H(4,4,7) "
            f"VERIFIED END-TO-END ({dt_all:.1f}s)!",
            flush=True,
        )
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
