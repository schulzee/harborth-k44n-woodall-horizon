#!/usr/bin/env python3
"""
AI-Provenance & Review Status: Generated and audited by AI agents; zero human peer review yet.
Independent human verification is encouraged.

Standalone Unconditional, Zero-[SS], Zero-atlas6, lrat-check + Exact-Integer-Dual Verifier for:
  1. Explicit 3D integer spherical geodesic upper bounds:
       cr(K_{4,4,9}) <= 268 = H(4,4,9),    cr(K_{4,4,10}) <= 324 = H(4,4,10).
  2. 168/168 pure s2-j1 (ZERO atlas6) lrat-check-verified UNSAT proofs establishing eight
     X_{AB}-free (uncoupled, valid for ALL F >= 0) K_{3,4,4} lower bounds (strengthening #127):
       w >= (2,2,2)  => C_3 >= 20   (7 LRATs: E=(6,6,7), + upstream #127 C_3 >= 19)
       w >= (2,2,-1) => C_3 >= 14   (7 LRATs: 3-totalizer C_3 <= 13)
       w >= (2,2,0)  => C_3 >= 16   (7 LRATs: 3-totalizer C_3 <= 15)
       w >= (2,1,0)  => C_3 >= 14   (7 LRATs: 3-totalizer C_3 <= 13)
       w >= (3,1,1)  => C_3 >= 18   (14 LRATs: E in {(6,6,5),(7,6,4)}, + upstream #127 C_3 >= 17)
       w >= (2,2,1)  => C_3 >= 19   (42 LRATs: 6 partitions of 17,18, + upstream #127 C_3 >= 17)
       w >= (2,1,1)  => C_3 >= 17   (42 LRATs: 6 partitions of 15,16, + upstream #127 C_3 >= 15)
       w >= (1,1,1)  => C_3 >= 16   (42 LRATs: 6 partitions of 13,14,15, + upstream #127 C_3 >= 13)
  3. 100% lossless exact-integer dual (HiGHS used strictly as untrusted dual oracle; every
     lower bound and every Chvatal-Gomory subset cut certified in exact Python int arithmetic
     with D_eff > 0, Y >= 0, Z >= 0) proving under c_{ij} >= 1:
       - Uncoupled W_7 - E_7 <= 8 (0 survivors; sharpens #127's 9 to 8)
       - Uncoupled W_8 - E_8 <= 8 (0 survivors; sharpens K_{4,4,8}'s 9 to 8)
       - Uncoupled W_9 - E_9 <= 9 (0 survivors!) => ALL F >= 9 of K_{4,4,9} = 268 CLOSED
         UNCONDITIONALLY (with F >= 15 closed in 4 lines of algebra: F+1 <= W_9 <= 113 - 7F).
  4. Combining cr(K_{4,4,9}) = 268 with Sec 2 (TM8), Sec 3C (W_9 - E_9 <= 9), Reversed-Pair Peeling
     (#124 + #128), and Woodall Z(8,10)=240: COMPLETE closure of cr(K_{4,4,10}) = 324 (0 survivors
     across ALL F >= 0, ZERO new SAT, ZERO B&B):
       - 4A: ALL F <= 8 closed in 4 lines of algebra (F+1 <= W_{10} <= 2F - 8 => F >= 9).
       - 4B: ALL F >= 10 closed in 4 lines of algebra (F+1 <= W_{10} <= 82 - 8F => F <= 9).
       - 4C: At F = 9 (W_{10} = 10 ONLY), lossless exact-integer dual K_{10} LP reduces ALL 216,844
             candidate 10-tuples to ONE SINGLE survivor: (1,1,1,1,1,1,1,1,1,1) (req=241).
       - 4D: 2-line pure-integer Chvatal-Gomory 5-subset rounding closes (1^10) directly from Sec 2's
             (1,1,1) => C_3 >= 16: on every 5-subset S, 3*C_5(S) >= 10*16 = 160 => C_5(S) >= 54;
             summing over all C(10,5)=252 5-subsets gives 56*C_{10} >= 252*54 = 13608 => C_{10} >= 243 >= 241!

Usage:
    OMP_NUM_THREADS=1 tools/venv/bin/python -B -O neon/harborth/scripts/verify_k449_highF_and_k4410.py --jobs 6
"""

import argparse
import concurrent.futures
import itertools
import json
import math
import os
import sys
import time
from collections import defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPT_DIR))
import verify_k447_exact_classical_168_unconditional_lrat as v7

vup = v7.vup
rcc = v7.rcc
vk446 = v7.vk446

INV_FREE = v7.inv_phi_table(v7.PHI_FREE)
M4_TAB = {w: v7.m4_uncoupled(w) for w in range(-250, 250)}
Z_K8 = {0: 0, 1: 0, 2: 1, 3: 12, 4: 24, 5: 48, 6: 72, 7: 108, 8: 144, 9: 192, 10: 240}

SUBS4_7 = list(itertools.combinations(range(7), 4))
SUBS4_9 = list(itertools.combinations(range(9), 4))
EDGES7 = list(itertools.combinations(range(7), 2))
EDGES8 = list(itertools.combinations(range(8), 2))
EDGES9 = list(itertools.combinations(range(9), 2))
EDGES10 = list(itertools.combinations(range(10), 2))

# Eight new X_{AB}-free (uncoupled) K_{3,4,4} bounds (strengthening #127's TRI_UNC_MAP)
NEW_TRI_UNC_MAP = {
    (2, 2, 2): 20,
    (2, 2, -1): 14,
    (2, 2, 0): 16,
    (2, 1, 0): 14,
    (3, 1, 1): 18,
    (2, 2, 1): 19,
    (2, 1, 1): 17,
    (1, 1, 1): 16,
}
TRI_UNC_MAP_FULL = {**v7.TRI_UNC_MAP, **NEW_TRI_UNC_MAP}

# Exact specification of the 24 (triple, encoding) families x 7 necklaces = 168 lrat-check proofs:
# Each entry is:
#   (family_label, weight_triple_sorted, kind, ms, params, sym_v1v2, all_eq)
# where:
#   - kind == "3tot": params = (lbs, max_C3)  proving C_3 <= max_C3 UNSAT (using upstream Phi_free pair lbs)
#   - kind == "exact": params = pair_exact    proving (c01, c02, c12) == pair_exact UNSAT
K344_NEW_FAMILIES = [
    # 1. (2,2,2) >= 20 (upstream #127 proved C_3 >= 19; unique partition of 19 >= (6,6,6) is {6,6,7})
    ("w=(2,2,2) E=(6,6,7)",   (2, 2, 2),  "exact", (6, 6, 6), (6, 6, 7),        True,  False),
    # 2. (2,2,-1) >= 14 (direct 3-tot C_3 <= 13 with Phi_free lbs=(3,3,6))
    ("w=(2,2,-1) C3<=13",     (2, 2, -1), "3tot",  (9, 6, 6), ((3, 3, 6), 13),  True,  False),
    # 3. (2,2,0) >= 16 (direct 3-tot C_3 <= 15 with Phi_free lbs=(4,4,6))
    ("w=(2,2,0) C3<=15",      (2, 2, 0),  "3tot",  (8, 6, 6), ((4, 4, 6), 15),  True,  False),
    # 4. (2,1,0) >= 14 (direct 3-tot C_3 <= 13 with Phi_free lbs=(5,4,3); all 3 weights distinct => no lex)
    ("w=(2,1,0) C3<=13",      (2, 1, 0),  "3tot",  (6, 7, 8), ((5, 4, 3), 13),  False, False),
    # 5. (3,1,1) >= 18 (upstream #127 proved C_3 >= 17; partitions of 17 >= (6,6,4) mod v1<->v2)
    ("w=(3,1,1) E=(6,6,5)",   (3, 1, 1),  "exact", (5, 7, 7), (6, 6, 5),        True,  False),
    ("w=(3,1,1) E=(7,6,4)",   (3, 1, 1),  "exact", (5, 7, 7), (7, 6, 4),        False, False),
    # 6. (2,2,1) >= 19 (upstream #127 proved C_3 >= 17; partitions of 17,18 >= (5,5,6) mod v1<->v2)
    ("w=(2,2,1) E=(5,5,7)",   (2, 2, 1),  "exact", (7, 6, 6), (5, 5, 7),        True,  False),
    ("w=(2,2,1) E=(6,5,6)",   (2, 2, 1),  "exact", (7, 6, 6), (6, 5, 6),        False, False),
    ("w=(2,2,1) E=(5,5,8)",   (2, 2, 1),  "exact", (7, 6, 6), (5, 5, 8),        True,  False),
    ("w=(2,2,1) E=(6,5,7)",   (2, 2, 1),  "exact", (7, 6, 6), (6, 5, 7),        False, False),
    ("w=(2,2,1) E=(6,6,6)",   (2, 2, 1),  "exact", (7, 6, 6), (6, 6, 6),        True,  False),
    ("w=(2,2,1) E=(7,5,6)",   (2, 2, 1),  "exact", (7, 6, 6), (7, 5, 6),        False, False),
    # 7. (2,1,1) >= 17 (upstream #127 proved C_3 >= 15; partitions of 15,16 >= (5,5,4) mod v1<->v2)
    ("w=(2,1,1) E=(5,5,5)",   (2, 1, 1),  "exact", (6, 7, 7), (5, 5, 5),        True,  False),
    ("w=(2,1,1) E=(6,5,4)",   (2, 1, 1),  "exact", (6, 7, 7), (6, 5, 4),        False, False),
    ("w=(2,1,1) E=(5,5,6)",   (2, 1, 1),  "exact", (6, 7, 7), (5, 5, 6),        True,  False),
    ("w=(2,1,1) E=(6,5,5)",   (2, 1, 1),  "exact", (6, 7, 7), (6, 5, 5),        False, False),
    ("w=(2,1,1) E=(6,6,4)",   (2, 1, 1),  "exact", (6, 7, 7), (6, 6, 4),        True,  False),
    ("w=(2,1,1) E=(7,5,4)",   (2, 1, 1),  "exact", (6, 7, 7), (7, 5, 4),        False, False),
    # 8. (1,1,1) >= 16 (upstream #127 proved C_3 >= 13; partitions of 13,14,15 >= (4,4,4) mod S_3)
    ("w=(1,1,1) E=(4,4,5)",   (1, 1, 1),  "exact", (7, 7, 7), (4, 4, 5),        True,  False),
    ("w=(1,1,1) E=(4,4,6)",   (1, 1, 1),  "exact", (7, 7, 7), (4, 4, 6),        True,  False),
    ("w=(1,1,1) E=(5,5,4)",   (1, 1, 1),  "exact", (7, 7, 7), (5, 5, 4),        True,  False),
    ("w=(1,1,1) E=(4,4,7)",   (1, 1, 1),  "exact", (7, 7, 7), (4, 4, 7),        True,  False),
    ("w=(1,1,1) E=(4,5,6)",   (1, 1, 1),  "exact", (7, 7, 7), (4, 5, 6),        False, False),
    ("w=(1,1,1) E=(5,5,5)",   (1, 1, 1),  "exact", (7, 7, 7), (5, 5, 5),        True,  True),
]


def check(cond, msg):
    if not cond:
        raise RuntimeError("VERIFICATION FAILURE: " + msg)


def ceil_div(a, b):
    return (a + b - 1) // b


# ---------------------------------------------------------------------------
# Section 1: Exact 3D Integer Spherical Geodesic Witnesses for K_{4,4,9} & K_{4,4,10}
# ---------------------------------------------------------------------------
def _verify_geodesic_k44n(n, expected_cr):
    t0 = time.monotonic_ns()
    M = 100000
    A = [(M, 100, 1), (M, 300, 7), (-M, -100, 3), (-M, -300, 11)]
    B = [(2, M, 100), (13, M, 300), (5, -M, 100), (17, -M, 300)]
    c_plus = [
        (100, 3, M),
        (300, 19, M),
        (500, 31, M),
        (700, 47, M),
        (900, 71, M),
    ]
    c_minus = [
        (-100, 7, -M),
        (-300, 23, -M),
        (-500, 37, -M),
        (-700, 53, -M),
        (-900, 79, -M),
    ]
    n_plus = (n + 1) // 2
    n_minus = n // 2
    C = c_plus[:n_plus] + c_minus[:n_minus]
    pts = A + B + C
    parts = [0] * 4 + [1] * 4 + [2] * n
    N = 8 + n
    check(len(pts) == N, f"Expected {N} vertices")

    triples_checked = 0
    for i, j, k in itertools.combinations(range(N), 3):
        check(vk446.det3(pts[i], pts[j], pts[k]) != 0, f"Coplanar triple {(i, j, k)}")
        triples_checked += 1
    check(triples_checked == math.comb(N, 3), "Triple count mismatch")

    edges = [(i, j) for i in range(N) for j in range(i + 1, N) if parts[i] != parts[j]]
    check(len(edges) == 16 + 8 * n, "Edge count mismatch")
    normals = {e: vk446.cross3(pts[e[0]], pts[e[1]]) for e in edges}
    for e, nrm in normals.items():
        check(nrm != (0, 0, 0), f"Zero normal on {e}")

    cr = 0
    cross_rays = set()
    disjoint_pairs = 0
    for e1, e2 in itertools.combinations(edges, 2):
        if e1[0] in e2 or e1[1] in e2:
            continue
        disjoint_pairs += 1
        n1, n2 = normals[e1], normals[e2]
        L = vk446.cross3(n1, n2)
        check(L != (0, 0, 0), f"Collinear great circles on {(e1, e2)}")
        negL = (-L[0], -L[1], -L[2])
        p_pos = vk446.in_open_arc(L, pts[e1[0]], pts[e1[1]], n1) and vk446.in_open_arc(L, pts[e2[0]], pts[e2[1]], n2)
        p_neg = vk446.in_open_arc(negL, pts[e1[0]], pts[e1[1]], n1) and vk446.in_open_arc(negL, pts[e2[0]], pts[e2[1]], n2)
        check(not (p_pos and p_neg), "Both antipodal points in open arcs")
        if p_pos or p_neg:
            cr += 1
            ray = L if p_pos else negL
            g = math.gcd(abs(ray[0]), math.gcd(abs(ray[1]), abs(ray[2])))
            rn = (ray[0] // g, ray[1] // g, ray[2] // g)
            check(rn not in cross_rays, f"Triple crossing at ray {rn}")
            cross_rays.add(rn)

    check(cr == expected_cr and len(cross_rays) == expected_cr, f"Expected {expected_cr}, got {cr}")
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] Explicit 3D integer spherical geodesic K_{{4,4,{n}}}: cr == {cr} "
        f"({triples_checked} triples, {disjoint_pairs} disjoint pairs, {len(cross_rays)} distinct rays, {dt_ms} ms)",
        flush=True,
    )


def verify_section_1_upper_bounds_and_arithmetic():
    print("=== Section 1: Explicit 3D Geodesic Upper Bounds & Classical/Peeling Arithmetic ===", flush=True)
    _verify_geodesic_k44n(9, 268)
    _verify_geodesic_k44n(10, 324)
    # Woodall (1993): Z(7,7)=81 => Z(7,8)=108 => Z(8,8)=144; Z(7,9)=144 => Z(8,9)=192 => Z(8,10)=240
    check(ceil_div(8 * 81, 6) == 108 and ceil_div(8 * 108, 6) == 144, "Z(8,8) mismatch")
    check(ceil_div(8 * 144, 6) == 192 and ceil_div(10 * 192, 8) == 240, "Z(8,9)/Z(8,10) mismatch")
    # General Reversed-Pair Peeling (#124):
    check(168 + 7 * 12 + 4 * 2 + 4 * 2 == 268, "K_{4,4,9} peeling arithmetic mismatch")
    check(212 + 8 * 12 + 4 * 2 + 4 * 2 == 324, "K_{4,4,10} peeling arithmetic mismatch")
    print("  [PASS] Woodall (1993): Z(7,9)=144 => Z(8,9)=192 => Z(8,10)=240", flush=True)
    print("  [PASS] Reversed-Pair Peeling (#124): K_{4,4,9} (168+84+16==268) & K_{4,4,10} (212+96+16==324) => c_{ij} >= 1", flush=True)


# ---------------------------------------------------------------------------
# Section 2: 168/168 Pure s2-j1 lrat-check Uncoupled K_{3,4,4} Certificates
# ---------------------------------------------------------------------------
def _apply_sym_no_v1v2_lex(enc, rep):
    """100% sound symmetry breaking for K_{3,4,4} when v0, v1, v2 are distinguishable:
    fixes v0 rotation to rep and breaks Stab(rep) on A u B only (min_alt=0, NO lex(v1, v2))."""
    v0 = enc.parts[0][0]
    idx1 = idx2 = 0
    seq = []
    for bit in rep:
        if bit == 0:
            seq.append(enc.parts[1][idx1])
            idx1 += 1
        else:
            seq.append(enc.parts[2][idx2])
            idx2 += 1
    anc = enc.anchor[v0]
    pos0 = seq.index(anc)
    seq_rot = seq[pos0:] + seq[:pos0]
    pos = {u: i for i, u in enumerate(seq_rot)}
    L = enc.lin[v0]
    for i in range(len(L)):
        for j in range(i + 1, len(L)):
            var = enc.o_var[(v0, L[i], L[j])]
            enc.cnf.add((var,) if pos[L[i]] < pos[L[j]] else (-var,))
    d = len(seq)
    auts = []
    for swap in (False, True):
        for mirror in (0, 1):
            base = list(reversed(seq)) if mirror else list(seq)
            for shift in range(d):
                shifted = base[shift:] + base[:shift]
                ok = True
                for u_old, u_new in zip(seq, shifted):
                    c_old, c_new = enc.v_part[u_old], enc.v_part[u_new]
                    c_exp = (2 if c_old == 1 else 1) if swap else c_old
                    if c_new != c_exp:
                        ok = False
                        break
                if ok:
                    vmap = {v0: v0}
                    for u_old, u_new in zip(seq, shifted):
                        vmap[u_old] = u_new
                    if mirror == 0 and all(vmap[u] == u for u in vmap):
                        continue
                    auts.append((vmap, mirror))
    X_triples = [
        (v, x, y)
        for v in enc.parts[1] + enc.parts[2]
        for x, y in itertools.combinations(enc.parts[2 if enc.v_part[v] == 1 else 1], 2)
    ]
    if auts and X_triples:
        X_lits = [enc.ori_lit(v, v0, x, y) for (v, x, y) in X_triples]
        for vmap, mirror in auts:
            tau_lits = [
                (
                    -enc.ori_lit(vmap[v], v0, vmap[x], vmap[y])
                    if mirror
                    else enc.ori_lit(vmap[v], v0, vmap[x], vmap[y])
                )
                for (v, x, y) in X_triples
            ]
            enc.cnf.add_lex_le(X_lits, tau_lits)


def _build_atmost_root(cnf, lits, bound):
    """Upward totalizer returning unary root out[0..bound-1]:
    sum(lits) >= s => out[s-1] == True (for 1 <= s <= bound), and sum(lits) <= bound is enforced."""
    def build(sub):
        if len(sub) == 1:
            return [sub[0]]
        mid = len(sub) // 2
        left = build(sub[:mid])
        right = build(sub[mid:])
        la, lb = len(left), len(right)
        lc = min(la + lb, bound)
        out = [cnf.new_var() for _ in range(lc)]
        for i in range(la + 1):
            for j in range(lb + 1):
                s = i + j
                if s == 0:
                    continue
                if s <= bound:
                    cl = []
                    if i > 0:
                        cl.append(-left[i - 1])
                    if j > 0:
                        cl.append(-right[j - 1])
                    cl.append(out[s - 1])
                    cnf.add(cl)
                elif s == bound + 1:
                    cl = []
                    if i > 0:
                        cl.append(-left[i - 1])
                    if j > 0:
                        cl.append(-right[j - 1])
                    cnf.add(cl)
        return out
    return build(list(lits))


def verify_partition_exhaustiveness():
    """Verify mathematically that K344_NEW_FAMILIES + upstream #127 TRI_UNC_MAP + upstream Phi_free
    exhaustively cover EVERY integer pair-crossing triple (c01, c02, c12) with C_3 <= lb - 1
    for all 8 triples in NEW_TRI_UNC_MAP, and that every symmetry-breaking flag is 100% sound."""
    by_triple = defaultdict(list)
    for row in K344_NEW_FAMILIES:
        label, triple, kind, ms, params, sym_v1v2, all_eq = row
        ws_ord = (8 - ms[0], 8 - ms[1], 8 - ms[2])
        check(tuple(sorted(ws_ord, reverse=True)) == triple, f"Weight mismatch in {label}")
        # Verify Phi_free pair lower bounds for this vertex ordering
        lbs = (
            INV_FREE[max(0, ws_ord[0] + ws_ord[1])],
            INV_FREE[max(0, ws_ord[0] + ws_ord[2])],
            INV_FREE[max(0, ws_ord[1] + ws_ord[2])],
        )
        if kind == "3tot":
            p_lbs, max_C3 = params
            check(p_lbs == lbs, f"Phi_free lbs mismatch in {label}: {p_lbs} != {lbs}")
            check(max_C3 == NEW_TRI_UNC_MAP[triple] - 1, f"max_C3 mismatch in {label}")
            if sym_v1v2:
                check(ms[1] == ms[2] and lbs[0] == lbs[1], f"Unsound sym_v1v2 in {label}")
            if all_eq:
                check(ms[0] == ms[1] == ms[2] and lbs[0] == lbs[1] == lbs[2], f"Unsound all_eq in {label}")
        else:
            pe = params
            check(pe[0] >= lbs[0] and pe[1] >= lbs[1] and pe[2] >= lbs[2], f"pe below lbs in {label}")
            if sym_v1v2:
                check(ms[1] == ms[2] and pe[0] == pe[1], f"Unsound sym_v1v2 in {label}")
            if all_eq:
                check(ms[0] == ms[1] == ms[2] and pe[0] == pe[1] == pe[2], f"Unsound all_eq in {label}")
        by_triple[triple].append((label, kind, ws_ord, lbs, params))

    for triple, target_lb in NEW_TRI_UNC_MAP.items():
        rows = by_triple[triple]
        check(len(rows) >= 1, f"Missing families for {triple}")
        # Check if single 3tot covers everything up to target_lb - 1
        if len(rows) == 1 and rows[0][1] == "3tot":
            continue
        # Otherwise verify exact partition coverage from upstream #127 lower bound up to target_lb - 1!
        upstream_lb = v7.TRI_UNC_MAP.get(triple, 12)
        ws_ord = rows[0][2]
        lbs = rows[0][3]
        check(sum(lbs) == upstream_lb - 1, f"Expected upstream #127 to cover sum(lbs) for {triple}")
        # Build canonical orbit representatives under weight-preserving permutations of {0,1,2}
        aut_perms = [
            p for p in itertools.permutations(range(3))
            if (ws_ord[p[0]], ws_ord[p[1]], ws_ord[p[2]]) == ws_ord
        ]
        def canon_pe(c01, c02, c12):
            mp = {(0, 1): c01, (1, 0): c01, (0, 2): c02, (2, 0): c02, (1, 2): c12, (2, 1): c12}
            return min((mp[(p[0], p[1])], mp[(p[0], p[2])], mp[(p[1], p[2])]) for p in aut_perms)

        covered = {canon_pe(*pe) for (_, kind, _, _, pe) in rows if kind == "exact"}
        for s in range(upstream_lb, target_lb):
            for c01 in range(lbs[0], s + 1):
                for c02 in range(lbs[1], s - c01 + 1):
                    c12 = s - c01 - c02
                    if c12 >= lbs[2]:
                        key = canon_pe(c01, c02, c12)
                        check(key in covered, f"Uncovered partition {(c01, c02, c12)} for {triple} sum={s}")
    print(f"  [PASS] Exhaustive partition + symmetry-breaking soundness verified for all {len(NEW_TRI_UNC_MAP)} new triples ({len(K344_NEW_FAMILIES)} families)", flush=True)


def _verify_k344_new_worker(args):
    label, kind, ms, params, sym_v1v2, all_eq, nk_idx, rep, min_alt, cad, lrat_bin = args
    t0 = time.monotonic_ns()
    enc = rcc.RotationEncoder((3, 4, 4), k_bound=9999)
    if sym_v1v2:
        vup.apply_full_wlog_sym_a(enc, rep, min_alt=(min_alt if all_eq else 0), pair_exact=None)
    else:
        check(not all_eq, "all_eq requires sym_v1v2")
        _apply_sym_no_v1v2_lex(enc, rep)
    vup.add_best_witness_eqs(enc)
    enc.add_lemma_j1_all()
    a0, a1, a2 = enc.parts[0]
    q01 = v7._pair_qvars(enc, a0, a1)
    q02 = v7._pair_qvars(enc, a0, a2)
    q12 = v7._pair_qvars(enc, a1, a2)
    if kind == "exact":
        pe = params
        for qp, val in ((q01, pe[0]), (q02, pe[1]), (q12, pe[2])):
            enc.cnf.add_atmost_totalizer(qp, val)
            enc.cnf.add_atleast_totalizer(qp, val)
    else:
        lbs, max_C3 = params
        ub01 = max_C3 - lbs[1] - lbs[2]
        ub02 = max_C3 - lbs[0] - lbs[2]
        ub12 = max_C3 - lbs[0] - lbs[1]
        enc.cnf.add_atleast_totalizer(q01, lbs[0])
        enc.cnf.add_atleast_totalizer(q02, lbs[1])
        enc.cnf.add_atleast_totalizer(q12, lbs[2])
        r01 = _build_atmost_root(enc.cnf, q01, ub01)
        r02 = _build_atmost_root(enc.cnf, q02, ub02)
        r12 = _build_atmost_root(enc.cnf, q12, ub12)
        for a in range(lbs[0], ub01 + 1):
            for b in range(lbs[1], ub02 + 1):
                c = max_C3 + 1 - a - b
                if lbs[2] <= c <= ub12:
                    cl = []
                    if a > 0:
                        cl.append(-r01[a - 1])
                    if b > 0:
                        cl.append(-r02[b - 1])
                    if c > 0:
                        cl.append(-r12[c - 1])
                    enc.cnf.add(cl)
    for i, v in enumerate(enc.parts[0]):
        qv = [qv for k, qv in enc.q_mix.items() if k[0] in (1, 2) and (k[3] == v or k[4] == v)]
        check(len(qv) == 48, "Expected 48 mix qvars per apex")
        enc.cnf.add_atmost_totalizer(qv, ms[i])
    lbytes = vup.run_unsat_lrat(enc, cad, lrat_bin, f"{label} nk{nk_idx}", timeout=600)
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    return label, nk_idx, lbytes, dt_ms


def verify_section_2_k344_lrat(jobs, cad, lrat_bin, skip_lrat=False, lrat_log_path=None):
    t0 = time.monotonic_ns()
    print("=== Section 2: 168/168 Pure s2-j1 lrat-check Uncoupled K_{3,4,4} Certificates ===", flush=True)
    verify_partition_exhaustiveness()
    if skip_lrat:
        print("  [SKIP] --skip-lrat requested (run without --skip-lrat for complete 168/168 lrat-check certification!)", flush=True)
        return

    necks = vup.canon_necks_44_swap()
    tasks = []
    for label, _, kind, ms, params, sym_v1v2, all_eq in K344_NEW_FAMILIES:
        for idx, (alt, rep) in enumerate(necks):
            prev_distinct = [a for a, _ in necks[:idx] if a < alt]
            min_alt = (max(prev_distinct) + 1) if prev_distinct else 0
            tasks.append((label, kind, ms, params, sym_v1v2, all_eq, idx, rep, min_alt, cad, lrat_bin))
    check(len(tasks) == 168, f"Expected 168 tasks, got {len(tasks)}")

    tot_bytes = 0
    by_label = defaultdict(list)
    done = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as ex:
        futs = [ex.submit(_verify_k344_new_worker, t) for t in tasks]
        for fut in concurrent.futures.as_completed(futs):
            label, nk_idx, lbytes, dt_ms = fut.result()
            tot_bytes += lbytes
            by_label[label].append((nk_idx, lbytes, dt_ms))
            done += 1
            if len(by_label[label]) == 7:
                res = sorted(by_label[label])
                kb = sum(b for _, b, _ in res) // 1024
                max_s = max(ms for _, _, ms in res) / 1000.0
                print(
                    f"  [PASS] ({done:3d}/168) {label:22s}: 7/7 lrat-check VERIFIED ({kb:7d} KB, max={max_s:.1f}s)",
                    flush=True,
                )

    for label, *_ in K344_NEW_FAMILIES:
        check(len(by_label[label]) == 7, f"Missing necklaces for {label}")

    dt_s = (time.monotonic_ns() - t0) / 1e9
    print(
        f"  [PASS] Section 2 complete: 168/168 UNSAT + lrat-check VERIFIED "
        f"({tot_bytes // (1024 * 1024)} MB total, {dt_s:.1f}s wall)",
        flush=True,
    )
    if lrat_log_path:
        summary = {
            "total_proofs": 168,
            "total_bytes": tot_bytes,
            "wall_s": round(dt_s, 2),
            "families": {
                lbl: [{"nk": nk, "bytes": b, "ms": ms} for nk, b, ms in sorted(by_label[lbl])]
                for lbl, *_ in K344_NEW_FAMILIES
            },
        }
        with open(lrat_log_path, "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)


# ---------------------------------------------------------------------------
# Exact Pure-Integer Dual LP Certifier (HiGHS strictly untrusted oracle!)
# ---------------------------------------------------------------------------
LP_MAT_CACHE = {}


def get_lp_mat(n, sizes):
    key = (n, tuple(sizes))
    if key not in LP_MAT_CACHE:
        edges = list(itertools.combinations(range(n), 2))
        e2i = {e: idx for idx, e in enumerate(edges)}
        subsets = []
        for sz in sizes:
            for S in itertools.combinations(range(n), sz):
                e_list = [e2i[(u, v)] for u, v in itertools.combinations(S, 2)]
                subsets.append((sz, S, e_list))
        A = np.zeros((len(subsets), len(edges)), dtype=np.float64)
        for r, (_, _, e_list) in enumerate(subsets):
            for ei in e_list:
                A[r, ei] = -1.0
        LP_MAT_CACHE[key] = (edges, subsets, A)
    return LP_MAT_CACHE[key]


def certified_exact_int_lp(ws, F, tmap, sizes, uncoupled_gaps=None, sub_lb_fn=None):
    """Exact pure-integer certified lower bound on C_n = sum_{e in E(K_n)} c_e.
    HiGHS proposes floating-point dual multipliers y_r >= 0; converted to exact non-negative
    integers (D_eff, Y_r, Z_e) satisfying (sum_{r: e in S_r} Y_r) + Z_e == D_eff for every edge e."""
    n = len(ws)
    edges, subsets, A_ub = get_lp_mat(n, sizes)
    m = len(edges)
    L_edges = [1 if ws[u] + ws[v] <= 0 else max(1, INV_FREE[min(ws[u] + ws[v], 16)]) for u, v in edges]

    b_int = []
    for sz, S, _ in subsets:
        ws_sub = tuple(ws[v] for v in S)
        wS = sum(ws_sub)
        if sz == 3:
            a, b, c = ws_sub
            lb = 12
            for (ta, tb, tc), val in tmap.items():
                if a >= ta and b >= tb and c >= tc and val > lb:
                    lb = val
        elif sz == n:
            lb = Z_K8[n]
        elif sub_lb_fn is not None:
            lb = sub_lb_fn(ws_sub)
        elif sz == 4:
            lb = M4_TAB[wS]
            if F is not None and wS > F:
                lb = max(lb, 24 + wS - F)
        else:
            lb = Z_K8[sz]
            if F is not None and wS > F:
                lb = max(lb, Z_K8[sz] + wS - F)
            if uncoupled_gaps and sz in uncoupled_gaps:
                K = uncoupled_gaps[sz]
                if wS > K:
                    lb = max(lb, Z_K8[sz] + wS - K)
        b_int.append(lb)

    bounds = [(float(lv), None) for lv in L_edges]
    b_ub = np.array([-float(v) for v in b_int], dtype=np.float64)
    res = linprog(np.ones(m), A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    check(res.success, f"HiGHS failed on K_{n} LP")
    y_float = -res.ineqlin.marginals

    best_cert = max(Z_K8[n], sum(L_edges))
    target_opt = math.ceil(res.fun - 1e-7)
    for scale in (10_000, 1_000_000, 100_000_000):
        Y = [max(0, int(round(float(val) * scale))) for val in y_float]
        edge_load = [0] * m
        for r, (_, _, e_list) in enumerate(subsets):
            yr = Y[r]
            if yr:
                for ei in e_list:
                    edge_load[ei] += yr
        D_eff = max(scale, max(edge_load))
        Z = [D_eff - edge_load[ei] for ei in range(m)]
        check(D_eff > 0 and all(z >= 0 for z in Z), "Invalid integer dual certificate")
        num = sum(Y[r] * b_int[r] for r in range(len(Y)) if Y[r]) + sum(Z[ei] * L_edges[ei] for ei in range(m) if Z[ei])
        cert = ceil_div(num, D_eff)
        if cert > best_cert:
            best_cert = cert
        if best_cert >= target_opt:
            break
    return best_cert


# ---------------------------------------------------------------------------
# Section 3: Exact-Integer Dual Closure of Uncoupled W_7-E_7<=8, W_8-E_8<=8, W_9-E_9<=9 (ALL F >= 9!)
# ---------------------------------------------------------------------------
def _verify_3a_uncoupled_k7_gap8():
    t0 = time.monotonic_ns()
    # Lossless domain under c_ij >= 1 and W_7 >= 9 (since W_7 <= 8 => W_7 - E_7 <= 8 trivially):
    # w_0 <= 8 and W_7 >= 9 => w_6 = W_7 - (w_0 + ... + w_5) >= 9 - 6*w_0.
    checked = 0
    duals = 0
    max_gap = -1
    max_wit = None
    for w0 in range(1, 9):
        lo_all = 9 - 6 * w0
        for w1 in range(w0, lo_all - 1, -1):
            if w0 + 6 * w1 <= 8:
                break
            for w2 in range(w1, lo_all - 1, -1):
                if w0 + w1 + 5 * w2 <= 8:
                    break
                for w3 in range(w2, lo_all - 1, -1):
                    if w0 + w1 + w2 + 4 * w3 <= 8:
                        break
                    for w4 in range(w3, lo_all - 1, -1):
                        if w0 + w1 + w2 + w3 + 3 * w4 <= 8:
                            break
                        for w5 in range(w4, lo_all - 1, -1):
                            if w0 + w1 + w2 + w3 + w4 + 2 * w5 <= 8:
                                break
                            w6_min = max(lo_all, 9 - (w0 + w1 + w2 + w3 + w4 + w5))
                            for w6 in range(w5, w6_min - 1, -1):
                                W = w0 + w1 + w2 + w3 + w4 + w5 + w6
                                ws = (w0, w1, w2, w3, w4, w5, w6)
                                checked += 1
                                sp = 0
                                for i in range(7):
                                    wi = ws[i]
                                    for j in range(i + 1, 7):
                                        s = wi + ws[j]
                                        sp += 1 if s <= 0 else INV_FREE[s]
                                if W - (max(108, sp) - 108) <= 8:
                                    continue
                                sm4 = 0
                                for a, b, c, d in SUBS4_7:
                                    sm4 += M4_TAB[ws[a] + ws[b] + ws[c] + ws[d]]
                                if W - (max(108, ceil_div(sm4, 10)) - 108) <= 8:
                                    continue
                                cert = certified_exact_int_lp(ws, None, TRI_UNC_MAP_FULL, (3, 4, 5, 6, 7))
                                duals += 1
                                gap = W - (cert - 108)
                                if gap > max_gap:
                                    max_gap = gap
                                    max_wit = (ws, W, cert)
                                check(gap <= 8, f"Uncoupled K_7 gap > 8 on {ws}: W={W}, cert={cert}")
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] 3A Uncoupled W_7 - E_7 <= 8: checked={checked}, exact_duals={duals}, "
        f"max_gap={max_gap} ({max_wit}), 0 survivors ({dt_ms} ms)",
        flush=True,
    )


def _verify_3b_uncoupled_k8_gap8():
    t0 = time.monotonic_ns()
    # Using 3A (W_7 - E_7 <= 8): 6*(144 + E_8) >= 8*(108 - 8) + 7*W_8 => 6*E_8 >= 7*W_8 - 64.
    # If W_8 - E_8 >= 9, then E_8 <= W_8 - 9 => 6*(W_8 - 9) >= 7*W_8 - 64 => W_8 <= 10!
    # So lossless domain for W_8 - E_8 >= 9 is W_8 in {9, 10} with w_7 >= 9 - 7*w_0!
    check(8 * 100 - 6 * 144 == -64, "K_8 averaging constant mismatch")
    checked = 0
    duals = 0
    max_C8 = 144 + 10 - 9  # 145
    for w0 in range(1, 9):
        lo_all = 9 - 7 * w0
        def rec(idx, prev, cur_sum, cur, pref_sp):
            nonlocal checked, duals
            rem = 8 - idx
            if pref_sp + Z_K8[rem] + idx * rem > max_C8:
                return
            if rem == 0:
                if 9 <= cur_sum <= 10:
                    checked += 1
                    ws = tuple(cur)
                    req = 144 + cur_sum - 8
                    if pref_sp >= req:
                        return
                    sm7 = sum(108 + max(0, (cur_sum - ws[i]) - 8) for i in range(8))
                    if ceil_div(sm7, 6) >= req:
                        return
                    duals += 1
                    cert = certified_exact_int_lp(ws, None, TRI_UNC_MAP_FULL, (3, 4, 5, 6, 7, 8), uncoupled_gaps={7: 8})
                    check(cert >= req, f"Uncoupled K_8 gap > 8 on {ws}: cert={cert} < req={req}")
                return
            if cur_sum + rem * prev < 9:
                return
            v_lo = max(lo_all, ceil_div(9 - cur_sum, rem))
            v_hi = min(prev, 10 - cur_sum - (rem - 1) * lo_all)
            for v in range(v_hi, v_lo - 1, -1):
                add_sp = sum(1 if u + v <= 0 else INV_FREE[u + v] for u in cur)
                cur.append(v)
                rec(idx + 1, v, cur_sum + v, cur, pref_sp + add_sp)
                cur.pop()
        rec(1, w0, w0, [w0], 0)
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] 3B Uncoupled W_8 - E_8 <= 8 (W_8 in [9..10]): checked={checked}, exact_duals={duals}, "
        f"0 survivors ({dt_ms} ms)",
        flush=True,
    )


def _fast_prune_k9_uncoupled(ws, cur_sum, req):
    """Exact pure-integer fast prunes for uncoupled K_9 (W_9 - E_9 <= 9, using K7=8, K8=8)."""
    L = [[0] * 9 for _ in range(9)]
    sp = 0
    for i in range(9):
        wi = ws[i]
        for j in range(i + 1, 9):
            s = wi + ws[j]
            v = 1 if s <= 0 else INV_FREE[s]
            L[i][j] = v
            sp += v
    if sp >= req:
        return True

    # 2-part disjoint cuts A={0..k-1}, B={k..8}
    for k in range(1, 9):
        sA = sum(L[i][j] for i in range(k) for j in range(i + 1, k))
        sB = sum(L[i][j] for i in range(k, 9) for j in range(i + 1, 9))
        sAB = sp - sA - sB
        wA = sum(ws[:k])
        wB = cur_sum - wA
        lbA = Z_K8[k]
        if k == 4:
            lbA = max(lbA, M4_TAB[wA])
        elif k == 7 and wA > 8:
            lbA = max(lbA, 108 + wA - 8)
        elif k == 8 and wA > 8:
            lbA = max(lbA, 144 + wA - 8)
        lbB = Z_K8[9 - k] if (9 - k) != 4 else max(24, M4_TAB[wB])
        if max(lbA, sA) + max(lbB, sB) + sAB >= req:
            return True

    # 8-subset average (each edge in 7 of 9)
    sm8 = 0
    for i in range(9):
        w8 = cur_sum - ws[i]
        lb8 = 144 + (w8 - 8 if w8 > 8 else 0)
        deg_i = sum(L[min(i, j)][max(i, j)] for j in range(9) if j != i)
        if sp - deg_i > lb8:
            lb8 = sp - deg_i
        sm8 += lb8
    if ceil_div(sm8, 7) >= req:
        return True

    # 7-subset average (each edge in 21 of 36)
    sm7 = 0
    for i in range(9):
        wi = ws[i]
        for j in range(i + 1, 9):
            w7 = cur_sum - wi - ws[j]
            sm7 += 108 + (w7 - 8 if w7 > 8 else 0)
    if ceil_div(sm7, 21) >= req:
        return True

    # 4-subset average (each edge in 21 of 126)
    sm4 = 0
    for a, b, c, d in SUBS4_9:
        sm4 += M4_TAB[ws[a] + ws[b] + ws[c] + ws[d]]
    if ceil_div(sm4, 21) >= req:
        return True

    # 3-part disjoint cuts
    for a, b in ((1, 5), (2, 5), (3, 6), (1, 4), (2, 6)):
        s1 = sum(L[i][j] for i in range(0, a) for j in range(i + 1, a))
        s2 = sum(L[i][j] for i in range(a, b) for j in range(i + 1, b))
        s3 = sum(L[i][j] for i in range(b, 9) for j in range(i + 1, 9))
        cross = sp - s1 - s2 - s3
        lb1 = Z_K8[a] if a != 4 else M4_TAB[sum(ws[:a])]
        lb2 = Z_K8[b - a] if (b - a) != 4 else M4_TAB[sum(ws[a:b])]
        lb3 = Z_K8[9 - b] if (9 - b) != 4 else M4_TAB[sum(ws[b:])]
        if max(lb1, s1) + max(lb2, s2) + max(lb3, s3) + cross >= req:
            return True

    return False


def _verify_3c_uncoupled_k9_gap9():
    t0 = time.monotonic_ns()
    # Algebraic bounds for uncoupled W_9 - E_9 >= 10 (i.e. E_9 <= W_9 - 10):
    # From 3A (W_7 - E_7 <= 8): 21*(192 + E_9) >= 36*100 + 28*W_9 => 21*E_9 >= 28*W_9 - 432
    #   With E_9 <= W_9 - 10: 7*W_9 <= 432 - 210 = 222 => W_9 <= 31!
    # From 3B (W_8 - E_8 <= 8): 7*(192 + E_9) >= 9*136 + 8*W_9 => 7*E_9 >= 8*W_9 - 120
    #   With E_9 <= W_9 - 10: W_9 <= 120 - 70 = 50 (so W_9 <= 31 is tighter).
    # For general F >= 9 on K_{4,4,9} (E_9 <= W_9 - F - 1):
    #   7*(W_9 - F - 1) >= 8*W_9 - 120 => W_9 <= 113 - 7*F; with W_9 >= F + 1 => 8*F <= 112 => F <= 14!
    check(21 * 192 - 36 * 100 == 432 and (432 - 210) // 7 == 31, "K_9 W_hi arithmetic mismatch")
    check(7 * 192 - 9 * 136 == 120 and 8 * 15 > 112, "K_9 F >= 15 algebraic cutoff mismatch")

    W_lo, W_hi = 10, 31
    max_C9 = 192 + W_hi - W_lo  # 213

    # Exact-integer certified Chvatal-Gomory subset lower bound cache!
    cg_cache = {}
    cg_sub_duals = 0

    def exact_cg_sub_lb(ws_sub):
        nonlocal cg_sub_duals
        if ws_sub in cg_cache:
            return cg_cache[ws_sub]
        k = len(ws_sub)
        wS = sum(ws_sub)
        if k == 4:
            lb = max(M4_TAB[wS], certified_exact_int_lp(ws_sub, None, TRI_UNC_MAP_FULL, (3, 4)))
            cg_sub_duals += 1
        elif k == 5:
            lb = certified_exact_int_lp(ws_sub, None, TRI_UNC_MAP_FULL, (3, 4, 5))
            cg_sub_duals += 1
        elif k == 6:
            lb = certified_exact_int_lp(ws_sub, None, TRI_UNC_MAP_FULL, (3, 4, 5, 6))
            cg_sub_duals += 1
        elif k == 7:
            lb = certified_exact_int_lp(ws_sub, None, TRI_UNC_MAP_FULL, (3, 4, 5, 6, 7))
            cg_sub_duals += 1
            if wS > 8:
                lb = max(lb, 108 + wS - 8)
        elif k == 8:
            lb = certified_exact_int_lp(ws_sub, None, TRI_UNC_MAP_FULL, (3, 4, 5, 6, 7, 8), uncoupled_gaps={7: 8})
            cg_sub_duals += 1
            sm7 = sum(exact_cg_sub_lb(ws_sub[:i] + ws_sub[i + 1:]) for i in range(8))
            lb = max(lb, ceil_div(sm7, 6))
            if wS > 8:
                lb = max(lb, 144 + wS - 8)
        else:
            raise RuntimeError(f"Unexpected subset size {k}")
        cg_cache[ws_sub] = lb
        return lb

    checked = 0
    plain_duals = 0
    cg_duals = 0

    for w0 in range(1, 9):
        lo_all = W_lo - 8 * w0
        def rec(idx, prev, cur_sum, cur, pref_sp):
            nonlocal checked, plain_duals, cg_duals
            rem = 9 - idx
            if pref_sp + Z_K8[rem] + idx * rem > max_C9:
                return
            if rem == 0:
                if W_lo <= cur_sum <= W_hi:
                    checked += 1
                    ws = tuple(cur)
                    req = 192 + cur_sum - 9
                    if _fast_prune_k9_uncoupled(ws, cur_sum, req):
                        return
                    plain_duals += 1
                    cert0 = certified_exact_int_lp(ws, None, TRI_UNC_MAP_FULL, (3, 4, 7, 8, 9), uncoupled_gaps={7: 8, 8: 8})
                    if cert0 >= req:
                        return
                    cg_duals += 1
                    cert1 = certified_exact_int_lp(
                        ws, None, TRI_UNC_MAP_FULL, (3, 4, 5, 6, 7, 8, 9), sub_lb_fn=exact_cg_sub_lb
                    )
                    check(cert1 >= req, f"Uncoupled K_9 gap > 9 on {ws}: W={cur_sum}, cert={cert1} < req={req}")
                return
            if cur_sum + rem * prev < W_lo:
                return
            v_lo = max(lo_all, ceil_div(W_lo - cur_sum, rem))
            v_hi = min(prev, W_hi - cur_sum - (rem - 1) * lo_all)
            for v in range(v_hi, v_lo - 1, -1):
                add_sp = sum(1 if u + v <= 0 else INV_FREE[u + v] for u in cur)
                cur.append(v)
                rec(idx + 1, v, cur_sum + v, cur, pref_sp + add_sp)
                cur.pop()
        rec(1, w0, w0, [w0], 0)

    dt_s = (time.monotonic_ns() - t0) / 1e9
    print(
        f"  [PASS] 3C Uncoupled W_9 - E_9 <= 9 (W_9 in [10..31]): checked={checked}, "
        f"plain_duals={plain_duals}, cg_duals={cg_duals} (cached sub_duals={cg_sub_duals}), "
        f"0 survivors ({dt_s:.2f}s) => ALL F >= 9 of K_{{4,4,9}}=268 CLOSED!",
        flush=True,
    )


def verify_section_3_uncoupled_duals():
    print("=== Section 3: 100% Lossless Exact-Integer Dual Certification (W_7-E_7<=8, W_8-E_8<=8, W_9-E_9<=9) ===", flush=True)
    _verify_3a_uncoupled_k7_gap8()
    _verify_3b_uncoupled_k8_gap8()
    _verify_3c_uncoupled_k9_gap9()


# ---------------------------------------------------------------------------
# Section 4: K_{4,4,10} = 324 Closure (Combining cr(K_{4,4,9})=268 with Sec 1-3 & Upstream Peeling)
# ---------------------------------------------------------------------------
def verify_section_4_k4410_reduction():
    t0 = time.monotonic_ns()
    print("=== Section 4: K_{4,4,10} = 324 Exact Closure (Combining cr(K_{4,4,9})=268 with Sec 1-3 & Upstream Peeling) ===", flush=True)
    # 4A. Algebraic closure of ALL F <= 8 (via 10-fold cr(K_{4,4,9})=268 averaging):
    #     8*(240 + E_{10}) >= 10*192 + 9*W_{10} - 10*F => 8*E_{10} >= 9*W_{10} - 10*F.
    #     Counterexample cr <= 323 => E_{10} <= W_{10} - F - 1 => 8*E_{10} <= 8*W_{10} - 8*F - 8.
    #     Hence W_{10} <= 2*F - 8. Combined with W_{10} >= F + 1 => F >= 9!
    check(8 * 240 == 10 * 192, "K_{10}/K_9 Zarankiewicz ratio mismatch")
    for F in range(0, 9):
        check(F + 1 > 2 * F - 8, f"Expected F={F} closed for K_{{4,4,10}}")
    # 4B. Algebraic closure of ALL F >= 10 (via Sec 3C uncoupled W_9 - E_9 <= 9):
    #     8*(240 + E_{10}) >= 10*(192 - 9) + 9*W_{10} => 8*E_{10} >= 9*W_{10} - 90.
    #     Combined with 8*E_{10} <= 8*W_{10} - 8*F - 8 => W_{10} <= 82 - 8*F.
    #     Combined with W_{10} >= F + 1 => 9*F <= 81 => F <= 9!
    #     And at F = 9: 10 = F + 1 <= W_{10} <= min(2*9 - 8, 82 - 8*9) = 10 => W_{10} == 10 ONLY!
    check(9 * 10 > 81 and (9 + 1 == 2 * 9 - 8 == 82 - 8 * 9 == 10), "K_{4,4,10} F=9 pinning mismatch")
    print("  [PASS] 4A 10-fold K_{4,4,9}=268 averaging: F+1 <= W_{10} <= 2F-8 => ALL F in {0..8} CLOSED!", flush=True)
    print("  [PASS] 4B 10-fold uncoupled W_9-E_9<=9 averaging: F+1 <= W_{10} <= 82-8F => ALL F >= 10 CLOSED, F=9 pinned to W_{10}==10!", flush=True)

    # 4C. Lossless exact-integer dual K_{10} LP scan on F = 9, W_{10} = 10:
    checked = 0
    duals = 0
    surv = []
    max_C10 = 240  # req = 241
    for w0 in range(1, 9):
        lo_all = 10 - 9 * w0
        def rec(idx, prev, cur_sum, cur, pref_sp):
            nonlocal checked, duals
            rem = 10 - idx
            if pref_sp + Z_K8[rem] + idx * rem > max_C10:
                return
            if rem == 0:
                if cur_sum == 10:
                    checked += 1
                    ws = tuple(cur)
                    req = 241
                    if pref_sp >= req:
                        return
                    sm9 = sum(192 + max(0, (10 - ws[i]) - 9) for i in range(10))
                    if ceil_div(sm9, 8) >= req:
                        return
                    # 2-part disjoint cut prune
                    L = [[0] * 10 for _ in range(10)]
                    for i in range(10):
                        for j in range(i + 1, 10):
                            s = ws[i] + ws[j]
                            L[i][j] = 1 if s <= 0 else INV_FREE[s]
                    for k in range(1, 10):
                        sA = sum(L[i][j] for i in range(k) for j in range(i + 1, k))
                        sB = sum(L[i][j] for i in range(k, 10) for j in range(i + 1, 10))
                        sAB = pref_sp - sA - sB
                        if max(Z_K8[k], sA) + max(Z_K8[10 - k], sB) + sAB >= req:
                            return
                    duals += 1
                    cert = certified_exact_int_lp(
                        ws, 9, TRI_UNC_MAP_FULL, (3, 4, 8, 9, 10), uncoupled_gaps={7: 8, 8: 8, 9: 9}
                    )
                    if cert < req:
                        surv.append((ws, cert, req))
                return
            if cur_sum + rem * prev < 10:
                return
            v_lo = max(lo_all, ceil_div(10 - cur_sum, rem))
            v_hi = min(prev, 10 - cur_sum - (rem - 1) * lo_all)
            for v in range(v_hi, v_lo - 1, -1):
                add_sp = sum(1 if u + v <= 0 else INV_FREE[u + v] for u in cur)
                cur.append(v)
                rec(idx + 1, v, cur_sum + v, cur, pref_sp + add_sp)
                cur.pop()
        rec(1, w0, w0, [w0], 0)

    check(surv == [((1, 1, 1, 1, 1, 1, 1, 1, 1, 1), 240, 241)], f"Unexpected K_10 F=9 survivors: {surv}")
    print(
        f"  [PASS] 4C Lossless K_{{10}} exact-integer dual scan (F=9, W_{{10}}=10): checked={checked}, "
        f"exact_duals={duals} -> UNIQUE LP survivor across ALL F >= 0: (1^10) [req=241]",
        flush=True,
    )

    # 4D. 2-line pure-integer Chvatal-Gomory 5-subset closure of the sole survivor (1^10):
    #     From Sec 2 (42/42 lrat-check VERIFIED): every triple of (1^10) satisfies C_3 >= 16.
    #     On any 5-subset S of {0..9} (10 triples, each of its 10 edges in 3 triples):
    #       3 * C_5(S) >= 10 * 16 = 160  ==>  C_5(S) >= ceil(160 / 3) = 54.
    #     Summing over all C(10,5) = 252 5-subsets (each of the 45 edges in C(8,3) = 56 5-subsets):
    #       56 * C_{10} >= 252 * 54 = 13608  ==>  C_{10} >= ceil(13608 / 56) = 243 >= 241!
    c3_111 = TRI_UNC_MAP_FULL[(1, 1, 1)]
    check(c3_111 >= 16, "Expected (1,1,1) >= 16 from Section 2")
    c5_lb = ceil_div(math.comb(5, 3) * c3_111, 3)
    check(c5_lb == 54, f"Expected C_5 >= 54 on (1^5), got {c5_lb}")
    c10_num = math.comb(10, 5) * c5_lb
    c10_den = math.comb(8, 3)
    c10_lb = ceil_div(c10_num, c10_den)
    check(c10_num == 13608 and c10_den == 56 and c10_lb == 243 and c10_lb >= 241, "Section 4D arithmetic failed")
    dt_ms = (time.monotonic_ns() - t0) // 1_000_000
    print(
        f"  [PASS] 4D Pure-integer 5-subset CG closure of (1^10): 3*C_5 >= 10*{c3_111}=160 => C_5 >= {c5_lb} "
        f"=> {c10_den}*C_{{10}} >= 252*{c5_lb}={c10_num} => C_{{10}} >= {c10_lb} >= 241!",
        flush=True,
    )
    print(
        f"  [PASS] Section 4 complete: cr(K_{{4,4,10}}) = 324 CLOSED (0 survivors across ALL F >= 0, "
        f"given cr(K_{{4,4,9}}) = 268 + Sec 1-3 + upstream peeling; {dt_ms} ms)",
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(
        description="Standalone verifier for K_{4,4,9} F>=9 uncoupled closure & K_{4,4,10} reduction."
    )
    parser.add_argument("--jobs", type=int, default=6, help="Parallel worker count (default: 6)")
    parser.add_argument("--skip-lrat", action="store_true", help="Skip Sec 2 168 lrat-check proofs (fast dry-run)")
    parser.add_argument("--lrat-log", type=str, default=None, help="Optional JSON path to save all 168 LRAT stats")
    args = parser.parse_args()

    cad, lrat_bin = (None, None) if args.skip_lrat else vup.find_binaries()
    t_all = time.monotonic_ns()
    verify_section_1_upper_bounds_and_arithmetic()
    verify_section_2_k344_lrat(args.jobs, cad, lrat_bin, skip_lrat=args.skip_lrat, lrat_log_path=args.lrat_log)
    verify_section_3_uncoupled_duals()
    verify_section_4_k4410_reduction()
    dt_all = (time.monotonic_ns() - t_all) / 1e9
    print("\n" + "=" * 88, flush=True)
    if args.skip_lrat:
        print(f"DRY-RUN PASS (--skip-lrat): Sec 1, 2(soundness), 3 (K_{{4,4,9}} F>=9 CLOSED), 4 (K_{{4,4,10}}=324 CLOSED given K_{{4,4,9}}=268 + Sec 1-3 + peeling) in {dt_all:.2f}s", flush=True)
    else:
        print(f"ALL SECTIONS PASSED (168/168 lrat-check + 100% Exact-Integer Duals: K_{{4,4,9}} F>=9 & K_{{4,4,10}}=324 CLOSED) in {dt_all:.2f}s!", flush=True)
    print("=" * 88, flush=True)


if __name__ == "__main__":
    main()
