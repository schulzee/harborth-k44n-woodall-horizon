#!/usr/bin/env python3
"""
AI-Provenance & Review Status: Generated and audited by AI agents; zero human peer review yet. Independent human verification is encouraged.

Standalone Pure-Stdlib CaDiCaL 3.1.0 + CEGAR + LRAT Verification Engine
for Harborth's Conjecture on Complete Tripartite Rotation Systems.

Capabilities:
  1. Exact cyclic-order + opposite-rotation crossing encoding with:
     - Propagation-strong 6-clause ternary orientation links
     - Minimal-axis direct witness-equality octahedron consistency (lazy or upfront)
     - Tree Totalizer cardinality networks (atmost & backward atleast)
     - Exact WLOG 2-color necklace case split + full |G_0| necklace-automorphism
       and S_{n-1} lexicographic symmetry breaking
     - CaDiCaL 3.1.0 `--modelalllits=true` complete-model decoding + clause check
     - Optional `--lrat=true --binary=false` formal proof generation + `lrat-check`
  2. Three-Component CEGAR Refinement Oracle:
     (a) Lazy octahedron witness-consistency refinement
     (b) S^2-realizability obstructions:
         - Tier 1 (`abstract-octa`): pure octahedron-consistent abstract rotation systems
         - Tier 2 (`s2-j1`): + elementary Jordan-curve Lemma J1 (p_mix=0 => p_pure in {0,3})
         - Tier 3 (`s2-atlas6`): + full m=6 atlas6/excluded6 local S^2-realizability filter
     (c) Lazy & upfront proved subdrawing crossing-number lower bounds:
         - Pure & split K_{3,3} >= 1 (1-clause 9-literal cuts, algebraically valid on all systems)
         - Merged bipartite K_{a+b, c} >= Z(a+b, c) & pairwise K_{a, b} >= Z(a, b)
         - Proved Tier-1 tripartite subdrawing bounds:
           K_{2,2,3}>=2, K_{2,3,3}>=7, K_{2,3,4}>=12, K_{3,3,3}>=15, K_{2,4,4}>=20, K_{3,3,4}>=25
  3. Clean-Pair Existence & Antipodal-Bishellability Rigidity queries on optimal (C == H) drawings.
  4. Exact integer (zero-float, zero-assert) standalone witness verification for discovered
     R^2 straight-line & S^2 geodesic clean-pair-free and F_4-positive optimal drawings.

Safe under:
    OMP_NUM_THREADS=1 python3 -B -O -W error run_cegar_cadical_harborth.py --mode verify-witnesses
"""
import argparse
import functools
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent
ATLAS6_PATH = BASE_DIR / "release" / "atlas6.json"


def find_cadical():
    env_bin = os.environ.get("CADICAL_BIN")
    if env_bin and os.path.exists(env_bin):
        return env_bin
    found = shutil.which("cadical")
    if found:
        return found
    for cand in ("/opt/homebrew/bin/cadical", "/usr/local/bin/cadical"):
        if os.path.exists(cand):
            return cand
    raise RuntimeError("cadical binary not found (set CADICAL_BIN or install cadical)")


def find_lrat_check():
    env_bin = os.environ.get("LRAT_CHECK_BIN")
    if env_bin and os.path.exists(env_bin):
        return env_bin
    found = shutil.which("lrat-check")
    if found:
        return found
    rel = BASE_DIR.parent.parent / "tools" / "bin" / "lrat-check"
    if rel.exists():
        return str(rel)
    return None


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def z_fn(n):
    return (n // 2) * ((n - 1) // 2)


def Z_fn(a, b):
    return z_fn(a) * z_fn(b)


def H_fn(sizes):
    a, b, c = sizes
    return (
        z_fn(a) * z_fn(b) + z_fn(a) * z_fn(c) + z_fn(b) * z_fn(c)
        + z_fn(a) * ((b * c) // 2)
        + z_fn(b) * ((a * c) // 2)
        + z_fn(c) * ((a * b) // 2)
    )


# Proved Tier-1 lower bounds for ALL octahedron-consistent abstract rotation systems
PROVED_TIER1_BOUNDS = {
    (2, 2, 3): 2,
    (2, 3, 3): 7,
    (2, 3, 4): 12,
    (3, 3, 3): 15,
    (2, 4, 4): 20,
    (3, 3, 4): 25,
}

F4_OIDS = (229, 274, 297, 228)


# ---------------------------------------------------------------------------
# Cyclic-order & m=6 atlas6/excluded6 S^2-realizability tables
# ---------------------------------------------------------------------------
def build_cyc(d):
    if d <= 2:
        t = tuple(range(d))
        return [t], {t: 0}
    perms = [tuple([0] + list(p)) for p in itertools.permutations(range(1, d))]
    return perms, {p: i for i, p in enumerate(perms)}


CYC = {d: build_cyc(d) for d in range(6)}
ORI4 = [[[[0] * 4 for _ in range(4)] for _ in range(4)] for _ in range(6)]
DELTA4 = [0] * 6
for _idx, _p in enumerate(CYC[4][0]):
    _pos = {v: i for i, v in enumerate(_p)}
    for _a in range(4):
        for _b in range(4):
            for _c in range(4):
                if len({_a, _b, _c}) == 3:
                    ORI4[_idx][_a][_b][_c] = 1 if ((_pos[_b] - _pos[_a]) % 4) < ((_pos[_c] - _pos[_a]) % 4) else 0
    DELTA4[_idx] = 1 if (_pos[0] - _pos[1]) % 4 == 2 else 0


def ori_bit(pos_map, x, y, z):
    d = len(pos_map)
    return 1 if ((pos_map[y] - pos_map[x]) % d) < ((pos_map[z] - pos_map[x]) % d) else 0


def is_octa_consistent_6(a0, a1, b0, b1, c0, c1):
    as_, bs, cs = (a0, a1), (b0, b1), (c0, c1)
    mA = [[int(ORI4[bs[bi]][2 + ci][0][1] == ORI4[cs[ci]][2 + bi][0][1]) for ci in range(2)] for bi in range(2)]
    mB = [[int(ORI4[as_[ai]][2 + ci][0][1] == ORI4[cs[ci]][ai][2][3]) for ci in range(2)] for ai in range(2)]
    mC = [[int(ORI4[as_[ai]][bi][2][3] == ORI4[bs[bi]][ai][2][3]) for bi in range(2)] for ai in range(2)]
    pAB0 = int(ORI4[a0][0][1][2] == ORI4[a1][0][1][2]) ^ mA[0][0] ^ mA[1][0]
    if pAB0 != (int(ORI4[a0][0][1][3] == ORI4[a1][0][1][3]) ^ mA[0][1] ^ mA[1][1]):
        return False
    if pAB0 != (int(ORI4[b0][0][1][2] == ORI4[b1][0][1][2]) ^ mB[0][0] ^ mB[1][0]):
        return False
    if pAB0 != (int(ORI4[b0][0][1][3] == ORI4[b1][0][1][3]) ^ mB[0][1] ^ mB[1][1]):
        return False
    pAC0 = int(ORI4[a0][2][3][0] == ORI4[a1][2][3][0]) ^ mA[0][0] ^ mA[0][1]
    if pAC0 != (int(ORI4[a0][2][3][1] == ORI4[a1][2][3][1]) ^ mA[1][0] ^ mA[1][1]):
        return False
    if pAC0 != (int(ORI4[c0][0][1][2] == ORI4[c1][0][1][2]) ^ mC[0][0] ^ mC[1][0]):
        return False
    if pAC0 != (int(ORI4[c0][0][1][3] == ORI4[c1][0][1][3]) ^ mC[0][1] ^ mC[1][1]):
        return False
    pBC0 = int(ORI4[b0][2][3][0] == ORI4[b1][2][3][0]) ^ mB[0][0] ^ mB[0][1]
    if pBC0 != (int(ORI4[b0][2][3][1] == ORI4[b1][2][3][1]) ^ mB[1][0] ^ mB[1][1]):
        return False
    if pBC0 != (int(ORI4[c0][2][3][0] == ORI4[c1][2][3][0]) ^ mC[0][0] ^ mC[0][1]):
        return False
    if pBC0 != (int(ORI4[c0][2][3][1] == ORI4[c1][2][3][1]) ^ mC[1][0] ^ mC[1][1]):
        return False
    return True


def stats_222(s):
    a0, a1, b0, b1, c0, c1 = s
    as_, bs, cs = (a0, a1), (b0, b1), (c0, c1)
    mA = [[int(ORI4[bs[bi]][2 + ci][0][1] == ORI4[cs[ci]][2 + bi][0][1]) for ci in range(2)] for bi in range(2)]
    mB = [[int(ORI4[as_[ai]][2 + ci][0][1] == ORI4[cs[ci]][ai][2][3]) for ci in range(2)] for ai in range(2)]
    mC = [[int(ORI4[as_[ai]][bi][2][3] == ORI4[bs[bi]][ai][2][3]) for bi in range(2)] for ai in range(2)]
    mix = sum(mA[i][j] + mB[i][j] + mC[i][j] for i in range(2) for j in range(2))
    pAB = int(ORI4[a0][0][1][2] == ORI4[a1][0][1][2]) ^ mA[0][0] ^ mA[1][0]
    pAC = int(ORI4[a0][2][3][0] == ORI4[a1][2][3][0]) ^ mA[0][0] ^ mA[0][1]
    pBC = int(ORI4[b0][2][3][0] == ORI4[b1][2][3][0]) ^ mB[0][0] ^ mB[0][1]
    deltas = (DELTA4[a0], DELTA4[a1], DELTA4[b0], DELTA4[b1], DELTA4[c0], DELTA4[c1])
    dsq = (deltas[0] ^ deltas[1]) + (deltas[2] ^ deltas[3]) + (deltas[4] ^ deltas[5])
    return pAB + pAC + pBC, mix, sum(deltas), dsq


def induced_cyc_idx(pos_map, ordered_nbrs):
    d = len(ordered_nbrs)
    if d <= 2:
        return 0
    seq = sorted(range(d), key=lambda k: pos_map[ordered_nbrs[k]])
    z = seq.index(0)
    seq = tuple(seq[z:] + seq[:z])
    return CYC[d][1][seq]


def build_m6_tables():
    def enum_sh(sh):
        a, b, c = sh
        cols = [0] * a + [1] * b + [2] * c
        nbrs = [[u for u in range(6) if cols[u] != cols[v]] for v in range(6)]
        degs = [len(nbrs[v]) for v in range(6)]
        by_c = [[v for v in range(6) if cols[v] == cc] for cc in range(3)]
        acts = []
        for cp_ in itertools.permutations(range(3)):
            if any(len(by_c[cp_[cc]]) != len(by_c[cc]) for cc in range(3)):
                continue
            for vp_parts in itertools.product(*(itertools.permutations(by_c[cp_[cc]]) for cc in range(3))):
                vmap = [0] * 6
                for cc in range(3):
                    for u_new, u_old in zip(by_c[cc], vp_parts[cc]):
                        vmap[u_new] = u_old
                inv = [0] * 6
                for u_new, u_old in enumerate(vmap):
                    inv[u_old] = u_new
                for mirror in (0, 1):
                    tr_list = []
                    for v_new in range(6):
                        v_old = vmap[v_new]
                        d = degs[v_new]
                        if d <= 2:
                            tr_list.append((v_old, (0,)))
                        else:
                            old_n, new_n = nbrs[v_old], nbrs[v_new]
                            pos_new = {u: i for i, u in enumerate(new_n)}
                            loc_map = [pos_new[inv[u]] for u in old_n]
                            perms, p2i = CYC[d]
                            tr = []
                            for p in perms:
                                seq = [loc_map[k] for k in p]
                                if mirror:
                                    seq = list(reversed(seq))
                                z = seq.index(0)
                                tr.append(p2i[tuple(seq[z:] + seq[:z])])
                            tr_list.append((v_old, tuple(tr)))
                    acts.append(tuple(tr_list))
        if sh == (2, 2, 2):
            states = [s for s in itertools.product(range(6), repeat=6) if is_octa_consistent_6(*s)]
        else:
            states = list(itertools.product(*(range(len(CYC[d][0])) for d in degs)))
        s2o, reps = {}, []
        for s in states:
            if s in s2o:
                continue
            oid = len(reps)
            orb = set()
            for act in acts:
                orb.add(tuple(tr[s[ov]] for ov, tr in act))
            for t in orb:
                s2o[t] = oid
            reps.append(min(orb))
        return cols, nbrs, degs, reps, s2o

    d222 = enum_sh((2, 2, 2))
    d321 = enum_sh((3, 2, 1))
    check(len(d222[3]) == 333 and len(d321[3]) == 312, "Unexpected m=6 orbit counts")
    atl = json.loads(ATLAS6_PATH.read_text())
    real_222, real_321 = set(), set()
    for cl in atl["classes"]:
        sh = tuple(cl["part"])
        if sh not in ((2, 2, 2), (3, 2, 1)):
            continue
        cols, nbrs, degs, reps, s2o = d222 if sh == (2, 2, 2) else d321
        c_in, r_in = cl["cols"], cl["rots"]
        by_c = [[v for v in range(6) if c_in[v] == p] for p in range(3)]
        order_c = sorted(range(3), key=lambda p: -len(by_c[p]))
        v_order = [v for p in order_c for v in by_c[p]]
        v2n = {v: i for i, v in enumerate(v_order)}
        s_state = []
        for i_new, v_old in enumerate(v_order):
            d_v = degs[i_new]
            if d_v <= 2:
                s_state.append(0)
            else:
                pos_n = {u: k for k, u in enumerate(nbrs[i_new])}
                seq = tuple(pos_n[v2n[u]] for u in r_in[v_old])
                s_state.append(CYC[d_v][1][seq])
        oid = s2o[tuple(s_state)]
        if not cl["excluded_41"]:
            if sh == (2, 2, 2):
                real_222.add(oid)
            else:
                real_321.add(oid)
    check(len(real_222) == 305 and len(real_321) == 292, "Unexpected atlas6 S^2-realizable counts")
    return d222, d321, real_222, real_321


def canonical_necklaces(m1, m2):
    """All inequivalent 2-color necklaces of m1 0s and m2 1s up to shift & reflection, sorted by (alt, rep)."""
    n = m1 + m2
    seen = set()
    res = []
    for comb in itertools.combinations(range(n), m1):
        s = tuple(0 if i in comb else 1 for i in range(n))
        cands = [t[k:] + t[:k] for t in (s, s[::-1]) for k in range(n)]
        rep = min(cands)
        if rep not in seen:
            seen.add(rep)
            zeros = [i for i, x in enumerate(rep) if x == 0]
            ones = [i for i, x in enumerate(rep) if x == 1]
            alt = sum(
                1
                for i0, i1 in itertools.combinations(zeros, 2)
                for j0, j1 in itertools.combinations(ones, 2)
                if (i0 < j0 < i1 < j1) or (j0 < i0 < j1 < i1)
            )
            res.append((alt, rep))
    res.sort()
    return res


# ---------------------------------------------------------------------------
# CNF Builder & Tree Totalizers
# ---------------------------------------------------------------------------
class CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, clause):
        self.clauses.append(tuple(clause))

    def add_xor2(self, out, a, b):
        self.add((-out, -a, -b))
        self.add((-out, a, b))
        self.add((out, -a, b))
        self.add((out, a, -b))

    def add_xnor2(self, out, a, b):
        self.add((-out, -a, b))
        self.add((-out, a, -b))
        self.add((out, -a, -b))
        self.add((out, a, b))

    def add_atmost_totalizer(self, lits, bound):
        n = len(lits)
        if bound < 0:
            v = self.new_var()
            self.add((v,))
            self.add((-v,))
            return
        if bound >= n:
            return
        if bound == 0:
            for x in lits:
                self.add((-x,))
            return

        def build(sub):
            if len(sub) == 1:
                return [sub[0]]
            mid = len(sub) // 2
            left = build(sub[:mid])
            right = build(sub[mid:])
            la, lb = len(left), len(right)
            lc = min(la + lb, bound)
            out = [self.new_var() for _ in range(lc)]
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
                        self.add(cl)
                    elif s == bound + 1:
                        cl = []
                        if i > 0:
                            cl.append(-left[i - 1])
                        if j > 0:
                            cl.append(-right[j - 1])
                        self.add(cl)
            return out

        build(list(lits))

    def add_atleast_totalizer(self, lits, bound):
        n = len(lits)
        if bound <= 0:
            return
        if bound > n:
            v = self.new_var()
            self.add((v,))
            self.add((-v,))
            return
        if bound == 1:
            self.add(list(lits))
            return
        if bound == n:
            for x in lits:
                self.add((x,))
            return

        def build(sub):
            if len(sub) == 1:
                return [sub[0]]
            mid = len(sub) // 2
            left = build(sub[:mid])
            right = build(sub[mid:])
            la, lb = len(left), len(right)
            lc = min(la + lb, bound)
            out = [self.new_var() for _ in range(lc)]
            for i in range(la + 1):
                for j in range(lb + 1):
                    k = i + j
                    if k >= lc:
                        continue
                    cl = [-out[k]]
                    if i < la:
                        cl.append(left[i])
                    if j < lb:
                        cl.append(right[j])
                    self.add(cl)
            return out

        root = build(list(lits))
        self.add((root[bound - 1],))

    def add_lex_le(self, xs, ys):
        check(len(xs) == len(ys), "Lex bitvectors must have equal length")
        if not xs:
            return
        prev_eq = None
        for i, (x, y) in enumerate(zip(xs, ys)):
            if prev_eq is None:
                self.add((-x, y))
            else:
                self.add((-prev_eq, -x, y))
            if i + 1 < len(xs):
                eq = self.new_var()
                if prev_eq is None:
                    self.add((-x, -y, eq))
                    self.add((x, y, eq))
                else:
                    self.add((-prev_eq, -x, -y, eq))
                    self.add((-prev_eq, x, y, eq))
                prev_eq = eq


# ---------------------------------------------------------------------------
# Rotation-System & Crossing-Number SAT Encoder
# ---------------------------------------------------------------------------
class RotationEncoder:
    def __init__(self, sizes, k_bound):
        self.sizes = tuple(sizes)
        self.k_bound = k_bound
        self.cnf = CNF()
        self.parts = []
        self.v_part = []
        v = 0
        for p, sz in enumerate(sizes):
            self.parts.append(list(range(v, v + sz)))
            self.v_part.extend([p] * sz)
            v += sz
        self.V = v
        self.nbrs = [[u for u in range(self.V) if self.v_part[u] != self.v_part[w]] for w in range(self.V)]
        self.anchor = [self.nbrs[w][0] for w in range(self.V)]
        self.lin = [self.nbrs[w][1:] for w in range(self.V)]

        self.o_var = {}
        self.v_ovars = [[] for _ in range(self.V)]
        for w in range(self.V):
            L = self.lin[w]
            for i in range(len(L)):
                for j in range(i + 1, len(L)):
                    var = self.cnf.new_var()
                    self.o_var[(w, L[i], L[j])] = var
                    self.v_ovars[w].append(var)
            for i in range(len(L)):
                for j in range(i + 1, len(L)):
                    for k in range(j + 1, len(L)):
                        ab = self.o_var[(w, L[i], L[j])]
                        ac = self.o_var[(w, L[i], L[k])]
                        bc = self.o_var[(w, L[j], L[k])]
                        self.cnf.add((-ab, -bc, ac))
                        self.cnf.add((ab, bc, -ac))

        self.t_var = {}
        self.delta_var = {}
        self.q_mix = {}
        self.q_pure = {}
        self.all_q = []
        self.q_verts = {}
        self._encode_crossings()
        self.cnf.add_atmost_totalizer(self.all_q, k_bound)

    def ori_lit(self, v, x, y, z):
        a, b, c = x, y, z
        flip = False
        if a > b:
            a, b = b, a
            flip = not flip
        if b > c:
            b, c = c, b
            flip = not flip
        if a > b:
            a, b = b, a
            flip = not flip
        if a == self.anchor[v]:
            lit = self.o_var[(v, b, c)]
        else:
            key = (v, a, b, c)
            lit = self.t_var.get(key)
            if lit is None:
                lit = self.cnf.new_var()
                self.t_var[key] = lit
                ab = self.o_var[(v, a, b)]
                ac = self.o_var[(v, a, c)]
                bc = self.o_var[(v, b, c)]
                self.cnf.add((-ab, -bc, lit))
                self.cnf.add((ab, bc, -lit))
                self.cnf.add((-ac, bc, -lit))
                self.cnf.add((ac, -bc, lit))
                self.cnf.add((-ab, ac, lit))
                self.cnf.add((ab, -ac, -lit))
        return -lit if flip else lit

    def get_delta_var(self, v, x1, x2, y1, y2):
        if x1 > x2:
            x1, x2 = x2, x1
        if y1 > y2:
            y1, y2 = y2, y1
        if x1 > y1:
            x1, x2, y1, y2 = y1, y2, x1, x2
        key = (v, x1, x2, y1, y2)
        dv = self.delta_var.get(key)
        if dv is None:
            dv = self.cnf.new_var()
            self.delta_var[key] = dv
            self.cnf.add_xor2(dv, self.ori_lit(v, x1, x2, y1), self.ori_lit(v, x1, x2, y2))
        return dv

    def _encode_crossings(self):
        for p in range(3):
            q_p, r_p = (p + 1) % 3, (p + 2) % 3
            for x1, x2 in itertools.combinations(self.parts[p], 2):
                for y in self.parts[q_p]:
                    for z in self.parts[r_p]:
                        qv = self.cnf.new_var()
                        self.cnf.add_xnor2(qv, self.ori_lit(y, z, x1, x2), self.ori_lit(z, y, x1, x2))
                        self.q_mix[(p, x1, x2, y, z)] = qv
                        self.all_q.append(qv)
                        self.q_verts[qv] = frozenset((x1, x2, y, z))

        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                p3 = 3 - p1 - p2
                w0 = self.parts[p3][0]
                for x1, x2 in itertools.combinations(self.parts[p1], 2):
                    for y1, y2 in itertools.combinations(self.parts[p2], 2):
                        e_var = self.cnf.new_var()
                        self.cnf.add_xnor2(e_var, self.ori_lit(x1, y1, y2, w0), self.ori_lit(x2, y1, y2, w0))
                        if p2 == (p1 + 1) % 3:
                            qm1 = self.q_mix[(p1, x1, x2, y1, w0)]
                            qm2 = self.q_mix[(p1, x1, x2, y2, w0)]
                        else:
                            qm1 = self.q_mix[(p1, x1, x2, w0, y1)]
                            qm2 = self.q_mix[(p1, x1, x2, w0, y2)]
                        m_var = self.cnf.new_var()
                        self.cnf.add_xor2(m_var, qm1, qm2)
                        qp = self.cnf.new_var()
                        self.cnf.add_xor2(qp, e_var, m_var)
                        self.q_pure[(p1, p2, x1, x2, y1, y2)] = qp
                        self.all_q.append(qp)
                        self.q_verts[qp] = frozenset((x1, x2, y1, y2))

    def best_witness_axis(self):
        return min(
            [(0, 1, 2), (0, 2, 1), (1, 2, 0)],
            key=lambda ax: (self.sizes[ax[0]] * (self.sizes[ax[0]] - 1) // 2)
            * (self.sizes[ax[1]] * (self.sizes[ax[1]] - 1) // 2)
            * (self.sizes[ax[2]] - 1),
        )

    def add_witness_eq(self, p1, p2, x1, x2, y1, y2, w):
        qp = self.q_pure[(p1, p2, x1, x2, y1, y2)]
        e_var = self.cnf.new_var()
        self.cnf.add_xnor2(e_var, self.ori_lit(x1, y1, y2, w), self.ori_lit(x2, y1, y2, w))
        if p2 == (p1 + 1) % 3:
            qm1 = self.q_mix[(p1, x1, x2, y1, w)]
            qm2 = self.q_mix[(p1, x1, x2, y2, w)]
        else:
            qm1 = self.q_mix[(p1, x1, x2, w, y1)]
            qm2 = self.q_mix[(p1, x1, x2, w, y2)]
        m_var = self.cnf.new_var()
        self.cnf.add_xor2(m_var, qm1, qm2)
        self.cnf.add_xor2(qp, e_var, m_var)

    def add_lemma_j1_all(self):
        cnt = 0
        for a1, a2 in itertools.combinations(self.parts[0], 2):
            for b1, b2 in itertools.combinations(self.parts[1], 2):
                for c1, c2 in itertools.combinations(self.parts[2], 2):
                    mix12 = [
                        self.q_mix[(0, a1, a2, b1, c1)], self.q_mix[(0, a1, a2, b1, c2)],
                        self.q_mix[(0, a1, a2, b2, c1)], self.q_mix[(0, a1, a2, b2, c2)],
                        self.q_mix[(1, b1, b2, c1, a1)], self.q_mix[(1, b1, b2, c1, a2)],
                        self.q_mix[(1, b1, b2, c2, a1)], self.q_mix[(1, b1, b2, c2, a2)],
                        self.q_mix[(2, c1, c2, a1, b1)], self.q_mix[(2, c1, c2, a1, b2)],
                        self.q_mix[(2, c1, c2, a2, b1)], self.q_mix[(2, c1, c2, a2, b2)],
                    ]
                    pAB = self.q_pure[(0, 1, a1, a2, b1, b2)]
                    pAC = self.q_pure[(0, 2, a1, a2, c1, c2)]
                    pBC = self.q_pure[(1, 2, b1, b2, c1, c2)]
                    m_nz = self.cnf.new_var()
                    self.cnf.add([-m_nz] + mix12)
                    self.cnf.add((-pAB, pAC, m_nz))
                    self.cnf.add((pAB, -pAC, m_nz))
                    self.cnf.add((-pAC, pBC, m_nz))
                    self.cnf.add((pAC, -pBC, m_nz))
                    cnt += 1
        return cnt

    def fix_vertex_necklace_and_sym(self, p_star, rep, min_alt=0, use_aut_sym=True, break_rest_lex=True):
        other_parts = [p for p in range(3) if p != p_star]
        p_o1, p_o2 = other_parts[0], other_parts[1]
        v0 = self.parts[p_star][0]
        idx1 = idx2 = 0
        seq = []
        for bit in rep:
            if bit == 0:
                seq.append(self.parts[p_o1][idx1])
                idx1 += 1
            else:
                seq.append(self.parts[p_o2][idx2])
                idx2 += 1
        anc = self.anchor[v0]
        pos0 = seq.index(anc)
        seq_rot = seq[pos0:] + seq[:pos0]
        pos = {u: i for i, u in enumerate(seq_rot)}
        L = self.lin[v0]
        for i in range(len(L)):
            for j in range(i + 1, len(L)):
                var = self.o_var[(v0, L[i], L[j])]
                self.cnf.add((var,) if pos[L[i]] < pos[L[j]] else (-var,))

        if min_alt > 0:
            target_opp = tuple(sorted((self.sizes[p_o1], self.sizes[p_o2])))
            for p in range(3):
                ops = [q for q in range(3) if q != p]
                if tuple(sorted((self.sizes[ops[0]], self.sizes[ops[1]]))) != target_opp:
                    continue
                for v in self.parts[p]:
                    if v == v0:
                        continue
                    dvars = [
                        self.get_delta_var(v, x1, x2, y1, y2)
                        for x1, x2 in itertools.combinations(self.parts[ops[0]], 2)
                        for y1, y2 in itertools.combinations(self.parts[ops[1]], 2)
                    ]
                    self.cnf.add_atleast_totalizer(dvars, min_alt)

        n_aut = 0
        if use_aut_sym:
            d = len(seq)
            n1, n2 = self.sizes[p_o1], self.sizes[p_o2]
            auts = []
            for swap in ([False, True] if n1 == n2 else [False]):
                for mirror in (0, 1):
                    base = list(reversed(seq)) if mirror else list(seq)
                    for shift in range(d):
                        shifted = base[shift:] + base[:shift]
                        ok = True
                        for u_old, u_new in zip(seq, shifted):
                            c_old, c_new = self.v_part[u_old], self.v_part[u_new]
                            c_exp = (p_o2 if c_old == p_o1 else p_o1) if swap else c_old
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
            X_triples = []
            for v in self.parts[p_o1] + self.parts[p_o2]:
                opp_p = p_o2 if self.v_part[v] == p_o1 else p_o1
                for x, y in itertools.combinations(self.parts[opp_p], 2):
                    X_triples.append((v, x, y))
            if auts and X_triples:
                X_lits = [self.ori_lit(v, v0, x, y) for (v, x, y) in X_triples]
                for vmap, mirror in auts:
                    tau_lits = [
                        (-self.ori_lit(vmap[v], v0, vmap[x], vmap[y]) if mirror else self.ori_lit(vmap[v], v0, vmap[x], vmap[y]))
                        for (v, x, y) in X_triples
                    ]
                    self.cnf.add_lex_le(X_lits, tau_lits)
                n_aut = len(auts)

        if break_rest_lex and len(self.parts[p_star]) >= 3:
            rest = self.parts[p_star][1:]
            for i in range(len(rest) - 1):
                self.cnf.add_lex_le(self.v_ovars[rest[i]], self.v_ovars[rest[i + 1]])
        return n_aut + 1

    def star_pair_qvars(self, p, u, v):
        if u > v:
            u, v = v, u
        q1, q2 = (p + 1) % 3, (p + 2) % 3
        qlist = [self.q_mix[(p, u, v, y, z)] for y in self.parts[q1] for z in self.parts[q2]]
        for other_p in (q1, q2):
            p_lo, p_hi = (p, other_p) if p < other_p else (other_p, p)
            for w1, w2 in itertools.combinations(self.parts[other_p], 2):
                if p < other_p:
                    qlist.append(self.q_pure[(p_lo, p_hi, u, v, w1, w2)])
                else:
                    qlist.append(self.q_pure[(p_lo, p_hi, w1, w2, u, v)])
        return qlist

    def decode_model(self, pos_set):
        # Verify every clause is satisfied (catches partial-model quirks!)
        for cl in self.cnf.clauses:
            if not any((l > 0 and l in pos_set) or (l < 0 and (-l) not in pos_set) for l in cl):
                raise RuntimeError(f"Decoded model violates clause {cl}!")
        rots = {}
        for v in range(self.V):
            L = self.lin[v]
            ranks = {}
            for x in L:
                r = 0
                for y in L:
                    if y == x:
                        continue
                    if y < x:
                        if self.o_var[(v, y, x)] in pos_set:
                            r += 1
                    else:
                        if self.o_var[(v, x, y)] not in pos_set:
                            r += 1
                ranks[x] = r + 1
            ranks[self.anchor[v]] = 0
            check(len(set(ranks.values())) == len(self.nbrs[v]), f"Non-linear order at vertex {v}")
            rots[v] = ranks
        return rots


def block_sub6_clause(enc, v6, nbrs_local_list, state6):
    lits = []
    for v, nloc, s_idx in zip(v6, nbrs_local_list, state6):
        d = len(nloc)
        if d <= 2:
            continue
        ws = [nloc[k] for k in CYC[d][0][s_idx]]
        for j in range(1, d - 1):
            lits.append(-enc.ori_lit(v, ws[0], ws[j], ws[j + 1]))
    enc.cnf.add(lits)


def run_cadical(cnf, scratch_dir, cadical_bin, lrat_bin=None, verify_lrat=False, timeout=300):
    fd, cnf_path = tempfile.mkstemp(suffix=".cnf", dir=scratch_dir)
    lrat_path = cnf_path + ".lrat" if verify_lrat else None
    try:
        with os.fdopen(fd, "w") as f:
            f.write(f"p cnf {cnf.nvars} {len(cnf.clauses)}\n")
            for cl in cnf.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = "1"
        cmd = [cadical_bin, "-q", "--modelalllits=true"]
        if verify_lrat:
            cmd += ["--lrat=true", "--binary=false", cnf_path, lrat_path]
        else:
            cmd += [cnf_path]
        t0 = time.time()
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, env=env)
        dt = time.time() - t0
        if proc.returncode == 20:
            lrat_ok, lrat_dt, lrat_bytes = None, 0.0, 0
            if verify_lrat:
                check(lrat_bin is not None, "verify_lrat requested but lrat-check binary not found")
                lrat_bytes = os.path.getsize(lrat_path)
                t1 = time.time()
                chk = subprocess.run([lrat_bin, cnf_path, lrat_path], capture_output=True, text=True, timeout=300)
                lrat_dt = time.time() - t1
                lrat_ok = (
                    chk.returncode == 0
                    and any(line.strip() in ("c VERIFIED", "s VERIFIED") for line in chk.stdout.splitlines())
                    and "NOT VERIFIED" not in chk.stdout
                )
                check(lrat_ok, f"lrat-check FAILED: {chk.stdout} {chk.stderr}")
            return "UNSAT", None, dt, (lrat_ok, lrat_dt, lrat_bytes)
        elif proc.returncode == 10:
            pos = set()
            for line in proc.stdout.splitlines():
                if line.startswith("v "):
                    for tok in line.split()[1:]:
                        val = int(tok)
                        if val > 0:
                            pos.add(val)
            return "SAT", pos, dt, (None, 0.0, 0)
        return f"ERR({proc.returncode})", None, dt, (None, 0.0, 0)
    except subprocess.TimeoutExpired:
        return "TIMEOUT", None, timeout, (None, 0.0, 0)
    finally:
        if os.path.exists(cnf_path):
            os.remove(cnf_path)
        if lrat_path and os.path.exists(lrat_path):
            os.remove(lrat_path)


# ---------------------------------------------------------------------------
# CEGAR Crossing-Number Lower Bound Engine
# ---------------------------------------------------------------------------
def solve_crossing_bound(
    sizes,
    k_bound=None,
    tier="abstract-octa",
    octa_mode="upfront",
    upfront_vdel=True,
    upfront_mbip=True,
    verify_lrat=False,
    timeout_per_case=300,
    case_indices=None,
    sub_bounds=None,
):
    sizes = tuple(sizes)
    H = H_fn(sizes)
    if k_bound is None:
        k_bound = H - 1
    cadical_bin = find_cadical()
    lrat_bin = find_lrat_check() if verify_lrat else None
    sb = dict(PROVED_TIER1_BOUNDS if sub_bounds is None else sub_bounds)
    m6_tables = build_m6_tables() if tier == "s2-atlas6" else None

    # Pick part p_star minimizing number of 2-color necklaces of the opposite two parts
    p_star = min(range(3), key=lambda p: len(canonical_necklaces(sizes[(p + 1) % 3], sizes[(p + 2) % 3])))
    ops = [p for p in range(3) if p != p_star]
    necks = canonical_necklaces(sizes[ops[0]], sizes[ops[1]])

    print(
        f"\n=== Crossing Bound K_{sizes} (H={H}, testing C <= {k_bound}) | tier={tier}, octa={octa_mode}, "
        f"vdel={upfront_vdel}, mbip={upfront_mbip}, lrat={verify_lrat} | p*={p_star}, {len(necks)} WLOG necklaces ===",
        flush=True,
    )
    scratch = tempfile.mkdtemp()
    t_all = time.time()
    all_unsat = True
    case_reports = []
    try:
        for idx, (alt, rep) in enumerate(necks):
            if case_indices is not None and idx not in case_indices:
                continue
            prev_distinct = [a for a, _ in necks[:idx] if a < alt]
            min_alt_lb = (max(prev_distinct) + 1) if prev_distinct else 0
            label = "".join("A" if x == 0 else "B" for x in rep)
            t_case = time.time()

            enc = RotationEncoder(sizes, k_bound)
            g0_sz = enc.fix_vertex_necklace_and_sym(p_star, rep, min_alt=min_alt_lb, use_aut_sym=True, break_rest_lex=True)
            ax_p1, ax_p2, ax_p3 = enc.best_witness_axis()
            added_wit = set()
            if octa_mode == "upfront":
                for w in enc.parts[ax_p3][1:]:
                    for x1, x2 in itertools.combinations(enc.parts[ax_p1], 2):
                        for y1, y2 in itertools.combinations(enc.parts[ax_p2], 2):
                            enc.add_witness_eq(ax_p1, ax_p2, x1, x2, y1, y2, w)
                            added_wit.add((x1, x2, y1, y2, w))

            if tier in ("s2-j1", "s2-atlas6"):
                enc.add_lemma_j1_all()

            added_cuts = set()
            if upfront_vdel:
                for p in range(3):
                    ns = list(sizes)
                    ns[p] -= 1
                    sh = tuple(sorted(ns))
                    if sh in sb:
                        lb = sb[sh]
                        for v in enc.parts[p]:
                            touch = [qv for qv in enc.all_q if v in enc.q_verts[qv]]
                            enc.cnf.add_atmost_totalizer(touch, k_bound - lb)
                            added_cuts.add(("sub", frozenset(range(enc.V)) - {v}))
            if upfront_mbip:
                for p in range(3):
                    zb = Z_fn(sum(sizes) - sizes[p], sizes[p])
                    if zb > 0:
                        inside = set(qv for key, qv in enc.q_pure.items() if p in (key[0], key[1]))
                        inside |= set(qv for key, qv in enc.q_mix.items() if key[0] == p)
                        outside = [qv for qv in enc.all_q if qv not in inside]
                        enc.cnf.add_atmost_totalizer(outside, k_bound - zb)
                        added_cuts.add(("merged_bip", p))

            # Precompute lazy subdrawing checks
            sub_checks = []
            for sh, lb in sorted(sb.items(), key=lambda kv: -sum(kv[0])):
                for perm_sh in set(itertools.permutations(sh)):
                    if all(perm_sh[p] <= sizes[p] for p in range(3)) and sum(perm_sh) < sum(sizes):
                        for s0 in itertools.combinations(enc.parts[0], perm_sh[0]):
                            for s1 in itertools.combinations(enc.parts[1], perm_sh[1]):
                                for s2 in itertools.combinations(enc.parts[2], perm_sh[2]):
                                    vset = frozenset(s0 + s1 + s2)
                                    sub_checks.append((("sub", vset), vset, lb, sum(perm_sh)))

            init_v, init_c = enc.cnf.nvars, len(enc.cnf.clauses)
            rounds = 0
            cuts = {"wit_octa": 0, "merged_bip": 0, "vdel": 0, "sub": 0, "s2": 0}
            status = None
            lrat_info = (None, 0.0, 0)

            while True:
                rounds += 1
                rem = timeout_per_case - (time.time() - t_case)
                if rem <= 0.2:
                    status = "TIMEOUT"
                    break
                # Generate LRAT directly if we expect 1-round UNSAT (upfront), otherwise verify on UNSAT!
                want_lrat_now = verify_lrat and (octa_mode == "upfront" and tier != "s2-atlas6" and rounds == 1)
                st, pos, dt, linfo = run_cadical(
                    enc.cnf, scratch, cadical_bin, lrat_bin=lrat_bin, verify_lrat=want_lrat_now, timeout=rem
                )
                if st == "UNSAT":
                    if verify_lrat and not want_lrat_now:
                        st2, _, _, linfo = run_cadical(
                            enc.cnf, scratch, cadical_bin, lrat_bin=lrat_bin, verify_lrat=True, timeout=max(rem, 120)
                        )
                        check(st2 == "UNSAT", "Re-run UNSAT mismatch")
                    status = "UNSAT"
                    lrat_info = linfo
                    break
                elif st != "SAT":
                    status = st
                    break

                rots = enc.decode_model(pos)
                q_val = {qv: (1 if qv in pos else 0) for qv in enc.all_q}
                added_round = 0

                # (a) Lazy witness octahedra
                if octa_mode == "lazy":
                    for w in enc.parts[ax_p3][1:]:
                        for x1, x2 in itertools.combinations(enc.parts[ax_p1], 2):
                            for y1, y2 in itertools.combinations(enc.parts[ax_p2], 2):
                                key = (x1, x2, y1, y2, w)
                                if key in added_wit:
                                    continue
                                qp_v = q_val[enc.q_pure[(ax_p1, ax_p2, x1, x2, y1, y2)]]
                                e_v = int(ori_bit(rots[x1], y1, y2, w) == ori_bit(rots[x2], y1, y2, w))
                                if ax_p2 == (ax_p1 + 1) % 3:
                                    qm1_v = q_val[enc.q_mix[(ax_p1, x1, x2, y1, w)]]
                                    qm2_v = q_val[enc.q_mix[(ax_p1, x1, x2, y2, w)]]
                                else:
                                    qm1_v = q_val[enc.q_mix[(ax_p1, x1, x2, w, y1)]]
                                    qm2_v = q_val[enc.q_mix[(ax_p1, x1, x2, w, y2)]]
                                if qp_v != (e_v ^ qm1_v ^ qm2_v):
                                    enc.add_witness_eq(ax_p1, ax_p2, *key)
                                    added_wit.add(key)
                                    cuts["wit_octa"] += 1
                                    added_round += 1

                # (c) Lazy merged bipartite + subdrawing bounds
                for p in range(3):
                    tag = ("merged_bip", p)
                    if tag in added_cuts:
                        continue
                    zb = Z_fn(sum(sizes) - sizes[p], sizes[p])
                    if zb <= 0:
                        continue
                    inside = [qv for key, qv in enc.q_pure.items() if p in (key[0], key[1])]
                    inside += [qv for key, qv in enc.q_mix.items() if key[0] == p]
                    if sum(q_val[q] for q in inside) < zb:
                        inside_set = set(inside)
                        outside = [qv for qv in enc.all_q if qv not in inside_set]
                        enc.cnf.add_atmost_totalizer(outside, k_bound - zb)
                        added_cuts.add(tag)
                        cuts["merged_bip"] += 1
                        added_round += 1

                viol_subs = []
                for tag, vset, lb, sz in sub_checks:
                    if tag in added_cuts:
                        continue
                    c_in = sum(q_val[qv] for qv in enc.all_q if enc.q_verts[qv].issubset(vset))
                    if c_in < lb:
                        viol_subs.append((sz, lb - c_in, tag, vset, lb))
                if viol_subs:
                    viol_subs.sort(key=lambda x: (-x[0], -x[1]))
                    small_added = 0
                    for sz, deficit, tag, vset, lb in viol_subs:
                        is_vdel = (sz == enc.V - 1)
                        if not is_vdel and small_added >= 2:
                            continue
                        inside = [qv for qv in enc.all_q if enc.q_verts[qv].issubset(vset)]
                        outside = [qv for qv in enc.all_q if not enc.q_verts[qv].issubset(vset)]
                        if len(outside) * (k_bound - lb) <= len(inside) * lb:
                            enc.cnf.add_atmost_totalizer(outside, k_bound - lb)
                        else:
                            enc.cnf.add_atleast_totalizer(inside, lb)
                        added_cuts.add(tag)
                        cuts["vdel" if is_vdel else "sub"] += 1
                        added_round += 1
                        if not is_vdel:
                            small_added += 1

                # (b) Lazy S^2 atlas6 check when octahedron-consistent
                if tier == "s2-atlas6" and added_round == 0:
                    d222, d321, real_222, real_321 = m6_tables
                    s2o222, s2o321 = d222[4], d321[4]
                    for a0, a1 in itertools.combinations(enc.parts[0], 2):
                        for b0, b1 in itertools.combinations(enc.parts[1], 2):
                            for c0, c1 in itertools.combinations(enc.parts[2], 2):
                                v6 = (a0, a1, b0, b1, c0, c1)
                                nloc = [(b0, b1, c0, c1)] * 2 + [(a0, a1, c0, c1)] * 2 + [(a0, a1, b0, b1)] * 2
                                st6 = tuple(induced_cyc_idx(rots[v], nl) for v, nl in zip(v6, nloc))
                                if s2o222[st6] not in real_222:
                                    block_sub6_clause(enc, v6, nloc, st6)
                                    cuts["s2"] += 1
                                    added_round += 1

                if added_round == 0:
                    status = "SAT_COUNTEREXAMPLE"
                    break

            dt_case = time.time() - t_case
            lrat_str = f"lrat=VERIFIED({lrat_info[1]:.2f}s, {lrat_info[2]//1024}KB)" if lrat_info[0] else "lrat=off"
            print(
                f"  Case {idx+1}/{len(necks)} [{label:8s}] (alt={alt:2d}, lb={min_alt_lb:2d}, |G0|={g0_sz:2d}): "
                f"{status:7s} in {dt_case:7.3f}s | rounds={rounds}, cuts={cuts}, "
                f"cnf={init_v}v/{init_c}c->{enc.cnf.nvars}v/{len(enc.cnf.clauses)}c | {lrat_str}",
                flush=True,
            )
            if status != "UNSAT":
                all_unsat = False
            case_reports.append({
                "case": idx + 1, "label": label, "status": status, "time": dt_case,
                "rounds": rounds, "cuts": cuts, "lrat_verified": lrat_info[0],
                "lrat_time": lrat_info[1], "lrat_bytes": lrat_info[2],
                "final_vars": enc.cnf.nvars, "final_clauses": len(enc.cnf.clauses),
            })
    finally:
        if os.path.exists(scratch):
            for fn in os.listdir(scratch):
                os.remove(os.path.join(scratch, fn))
            os.rmdir(scratch)
    tot_dt = time.time() - t_all
    print(f"=== SUMMARY K_{sizes} (C <= {k_bound}, tier={tier}): {'ALL UNSAT!' if all_unsat else 'INCOMPLETE'} in {tot_dt:.3f}s ===", flush=True)
    return all_unsat, tot_dt, case_reports


# ---------------------------------------------------------------------------
# Exact Integer Geometry Witness Verifier (Zero Floats, Zero Assert!)
# ---------------------------------------------------------------------------
WITNESS_K333_CPF_R2 = [
    (10999, 14758), (-1516, 785), (8981, -15274),
    (4592, 5960), (4483, -9112), (-18505, -3098),
    (5203, -2339), (-12134, -968), (13181, 21228),
]

WITNESS_K334_CPF_R2 = [
    (26116, -6607), (3122, -2424), (2765, -9112),
    (-1622, 1196), (8479, -4193), (-6727, 6046),
    (3040, -5374), (11857, -4554), (-2614, 2426), (8928, -25333),
]

WITNESS_K344_MINCLEAN_S2 = [
    (-1271, -128, -770), (1162, -437, 702), (1230, 1403, 1191),
    (783, 958, -1611), (-1150, -1472, -654), (-2486, 1373, 449), (1760, 872, 394),
    (-916, 971, 299), (988, 560, 116), (379, -911, -569), (-2150, -1595, 806),
]

WITNESS_K344_F4ALL4_R2 = [
    (83447, -40469), (630837, 313571), (26049, 70900),
    (114647, 55178), (-398182, 256079), (-81682, 111683), (109078, 34556),
    (10566, 82185), (146678, 89026), (83501, -30855), (164819, -814651),
]


def _det2(x, y):
    return x[0] * y[1] - x[1] * y[0]


def _diff2(x, y):
    return (x[0] - y[0], x[1] - y[1])


def _crosses2(p, q, r, s):
    d1 = _det2(_diff2(q, p), _diff2(r, p))
    d2 = _det2(_diff2(q, p), _diff2(s, p))
    if d1 == 0 or d2 == 0 or (d1 > 0) == (d2 > 0):
        return 0
    d3 = _det2(_diff2(s, r), _diff2(p, r))
    d4 = _det2(_diff2(s, r), _diff2(q, r))
    if d3 == 0 or d4 == 0 or (d3 > 0) == (d4 > 0):
        return 0
    return 1


def _cross3(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def _dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _crosses3(a, b, c, d):
    n1 = _cross3(a, b)
    n2 = _cross3(c, d)
    w = _cross3(n1, n2)
    if w == (0, 0, 0):
        return 0
    s1 = _dot3(_cross3(a, w), n1)
    s2 = _dot3(_cross3(w, b), n1)
    if s1 == 0 or s2 == 0 or (s1 > 0) != (s2 > 0):
        return 0
    s3 = _dot3(_cross3(c, w), n2)
    s4 = _dot3(_cross3(w, d), n2)
    if s3 == 0 or s4 == 0 or (s3 > 0) != (s4 > 0):
        return 0
    return 1 if (s1 > 0) == (s3 > 0) else 0


def verify_embedded_witnesses():
    t0 = time.time()
    d222, _, _, _ = build_m6_tables()
    s2o = d222[4]

    def audit_2d(name, sizes, pts, exp_cr, exp_clean, exp_min_c, check_f4=False):
        n = len(pts)
        check(n == sum(sizes), f"{name}: wrong vertex count")
        for i in range(n):
            for j in range(i + 1, n):
                check(pts[i] != pts[j], f"{name}: duplicate point")
                for k in range(j + 1, n):
                    check(_det2(_diff2(pts[j], pts[i]), _diff2(pts[k], pts[i])) != 0, f"{name}: collinear triple")
        parts = []
        idx = 0
        for sz in sizes:
            parts.append(list(range(idx, idx + sz)))
            idx += sz
        pair_c = {(p, u, v): 0 for p in range(3) for u, v in itertools.combinations(parts[p], 2)}
        cr = 0
        for p in range(3):
            q, r = (p + 1) % 3, (p + 2) % 3
            for u, v in itertools.combinations(parts[p], 2):
                for y in parts[q]:
                    for z in parts[r]:
                        k = _crosses2(pts[u], pts[y], pts[v], pts[z]) + _crosses2(pts[u], pts[z], pts[v], pts[y])
                        check(k <= 1, f"{name}: non-good mixed C4")
                        cr += k
                        pair_c[(p, u, v)] += k
        for p1 in range(3):
            for p2 in range(p1 + 1, 3):
                for u, v in itertools.combinations(parts[p1], 2):
                    for y, z in itertools.combinations(parts[p2], 2):
                        k = _crosses2(pts[u], pts[y], pts[v], pts[z]) + _crosses2(pts[u], pts[z], pts[v], pts[y])
                        check(k <= 1, f"{name}: non-good pure C4")
                        cr += k
                        pair_c[(p1, u, v)] += k
                        pair_c[(p2, y, z)] += k
        clean = [sum(1 for (pp, u, v), val in pair_c.items() if pp == p and val == 0) for p in range(3)]
        min_c = [min(val for (pp, u, v), val in pair_c.items() if pp == p) for p in range(3)]
        check(cr == exp_cr and cr == H_fn(sizes), f"{name}: cr={cr} != {exp_cr}")
        if exp_clean is not None:
            check(clean == exp_clean, f"{name}: clean={clean} != {exp_clean}")
        if exp_min_c is not None:
            check(min_c == exp_min_c, f"{name}: min_c={min_c} != {exp_min_c}")
        extra = ""
        if check_f4:
            v_part = [p for p, sz in enumerate(sizes) for _ in range(sz)]
            rots = {}
            for v in range(n):
                nbrs = [u for u in range(n) if v_part[u] != v_part[v]]
                o = pts[v]
                def half(pt):
                    return 0 if (pt[1] > 0 or (pt[1] == 0 and pt[0] > 0)) else 1
                def cmp(u1, u2):
                    d1, d2 = _diff2(pts[u1], o), _diff2(pts[u2], o)
                    h1, h2 = half(d1), half(d2)
                    if h1 != h2:
                        return -1 if h1 < h2 else 1
                    c = _det2(d1, d2)
                    check(c != 0, "collinear rays")
                    return -1 if c > 0 else 1
                ordered = sorted(nbrs, key=functools.cmp_to_key(cmp))
                rots[v] = {u: i for i, u in enumerate(ordered)}
            f4 = {oid: 0 for oid in F4_OIDS}
            dsq_pos = 0
            for a0, a1 in itertools.combinations(parts[0], 2):
                for b0, b1 in itertools.combinations(parts[1], 2):
                    for c0, c1 in itertools.combinations(parts[2], 2):
                        v6 = (a0, a1, b0, b1, c0, c1)
                        nloc = [(b0, b1, c0, c1)] * 2 + [(a0, a1, c0, c1)] * 2 + [(a0, a1, b0, b1)] * 2
                        st6 = tuple(induced_cyc_idx(rots[v], nl) for v, nl in zip(v6, nloc))
                        oid = s2o[st6]
                        if oid in f4:
                            f4[oid] += 1
                        if stats_222(st6)[3] > 0:
                            dsq_pos += 1
            check(all(f4[oid] >= 1 for oid in F4_OIDS) and dsq_pos > 0, f"{name}: missing F4 or dsq>0")
            extra = f", F4={f4}, dsq>0={dsq_pos}"
        print(f"[PASS] {name}: exact R^2 general-position straight-line cr={cr}=H, clean={clean}, min_c={min_c}{extra}")

    audit_2d("K_{3,3,3} clean-pair-free", (3, 3, 3), WITNESS_K333_CPF_R2, 15, [0, 0, 0], [1, 1, 1])
    audit_2d("K_{3,3,4} clean-pair-free", (3, 3, 4), WITNESS_K334_CPF_R2, 25, [0, 0, 0], [2, 1, 1])
    audit_2d("K_{3,4,4} all-4 F_4", (3, 4, 4), WITNESS_K344_F4ALL4_R2, 40, None, None, check_f4=True)

    # Audit S^2 geodesic K_{3,4,4} witness
    pts3 = WITNESS_K344_MINCLEAN_S2
    n3 = len(pts3)
    for i in range(n3):
        check(pts3[i] != (0, 0, 0), "zero vector")
        for j in range(i + 1, n3):
            check(_cross3(pts3[i], pts3[j]) != (0, 0, 0), "antipodal/collinear 3D pair")
            for k in range(j + 1, n3):
                check(_dot3(pts3[i], _cross3(pts3[j], pts3[k])) != 0, "coplanar 3D triple")
    parts3 = [list(range(0, 3)), list(range(3, 7)), list(range(7, 11))]
    pair_c3 = {(p, u, v): 0 for p in range(3) for u, v in itertools.combinations(parts3[p], 2)}
    cr3 = 0
    for p in range(3):
        q, r = (p + 1) % 3, (p + 2) % 3
        for u, v in itertools.combinations(parts3[p], 2):
            for y in parts3[q]:
                for z in parts3[r]:
                    k = _crosses3(pts3[u], pts3[y], pts3[v], pts3[z]) + _crosses3(pts3[u], pts3[z], pts3[v], pts3[y])
                    check(k <= 1, "non-good S^2 mixed C4")
                    cr3 += k
                    pair_c3[(p, u, v)] += k
    for p1 in range(3):
        for p2 in range(p1 + 1, 3):
            for u, v in itertools.combinations(parts3[p1], 2):
                for y, z in itertools.combinations(parts3[p2], 2):
                    k = _crosses3(pts3[u], pts3[y], pts3[v], pts3[z]) + _crosses3(pts3[u], pts3[z], pts3[v], pts3[y])
                    check(k <= 1, "non-good S^2 pure C4")
                    cr3 += k
                    pair_c3[(p1, u, v)] += k
                    pair_c3[(p2, y, z)] += k
    clean3 = [sum(1 for (pp, u, v), val in pair_c3.items() if pp == p and val == 0) for p in range(3)]
    min_c3 = [min(val for (pp, u, v), val in pair_c3.items() if pp == p) for p in range(3)]
    check(cr3 == 40 and clean3 == [1, 0, 1] and min_c3 == [0, 1, 0], f"S2 K344 mismatch: {cr3}, {clean3}, {min_c3}")
    print(f"[PASS] K_{{3,4,4}} S^2-geodesic low-clean: exact 3D general-position cr={cr3}=H, clean={clean3}, min_c={min_c3}")

    # Verify exact 1-line arithmetic lifting: C(K_{3,4,4}) >= 40 => C(K_{4,4,4}) >= 60
    check(12 * 40 == 8 * 60 and H_fn((4, 4, 4)) == 60, "K_{3,4,4}->K_{4,4,4} deletion lifting identity failed")
    print(f"[PASS] Deletion lifting identity: 12 * 40 / 8 == 60 == H(4, 4, 4)")
    print(f"ALL EMBEDDED WITNESS CHECKS PASSED in {time.time() - t0:.2f}s (stdlib only, zero floats, -O safe).")


def main():
    parser = argparse.ArgumentParser(description="CaDiCaL 3.1.0 + CEGAR + LRAT Engine for Harborth Rotation Systems")
    parser.add_argument("--mode", choices=["verify-witnesses", "crossing", "lrat-suite", "k344-push"], default="verify-witnesses")
    parser.add_argument("--sizes", type=str, default="3,3,3", help="Comma-separated tripartite sizes, e.g. 3,3,4")
    parser.add_argument("--k", type=int, default=None, help="Crossing upper bound (default H-1)")
    parser.add_argument("--tier", choices=["abstract-octa", "s2-j1", "s2-atlas6"], default="abstract-octa")
    parser.add_argument("--octa", choices=["lazy", "upfront"], default="upfront")
    parser.add_argument("--no-vdel", action="store_true")
    parser.add_argument("--no-mbip", action="store_true")
    parser.add_argument("--lrat", action="store_true", help="Emit LRAT proofs and verify with lrat-check")
    parser.add_argument("--timeout", type=int, default=300, help="Per-case timeout in seconds")
    parser.add_argument("--cases", type=str, default=None, help="Optional comma-separated 0-based case indices")
    args = parser.parse_args()

    if args.mode == "verify-witnesses":
        verify_embedded_witnesses()
    elif args.mode == "crossing":
        sizes = tuple(int(x) for x in args.sizes.split(","))
        cidx = [int(x) for x in args.cases.split(",")] if args.cases else None
        ok, _, _ = solve_crossing_bound(
            sizes, k_bound=args.k, tier=args.tier, octa_mode=args.octa,
            upfront_vdel=not args.no_vdel, upfront_mbip=not args.no_mbip,
            verify_lrat=args.lrat, timeout_per_case=args.timeout, case_indices=cidx,
        )
        if not ok:
            sys.exit(2)
    elif args.mode == "lrat-suite":
        verify_embedded_witnesses()
        for sz, octa, mb in [((2, 2, 3), "upfront", False), ((2, 3, 3), "upfront", True), ((3, 3, 3), "lazy", True), ((2, 3, 4), "upfront", True), ((3, 3, 4), "upfront", True)]:
            ok, _, _ = solve_crossing_bound(sz, tier="abstract-octa", octa_mode=octa, upfront_mbip=mb, verify_lrat=True, timeout_per_case=args.timeout)
            check(ok, f"LRAT suite failed on K_{sz}")
    elif args.mode == "k344-push":
        ok, _, _ = solve_crossing_bound(
            (3, 4, 4), tier=args.tier, octa_mode=args.octa,
            upfront_vdel=not args.no_vdel, upfront_mbip=not args.no_mbip,
            verify_lrat=args.lrat, timeout_per_case=args.timeout,
            case_indices=[int(x) for x in args.cases.split(",")] if args.cases else None,
        )
        if not ok:
            sys.exit(2)


if __name__ == "__main__":
    main()
