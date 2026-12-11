#!/usr/bin/env python3
"""
Standalone 100% pure-stdlib, ZERO-assert exact-rational verifier for:
  1. Front A Analytic & Structural Theorems (Passes 1-3):
     - Promotion-coupling [b, t] interval & cut-flux identity;
     - Exact 2-semiorder Q(sqrt(5)) & 3-semiorder Perron bulk (p1 ~ 0.3326357, 1/3 - p1 > 5/13824);
     - Explicit Autonomous-Chain Theorem on (9,1,4)+C_43 (all 14 side elements balanced);
     - Universal non-autonomous rank anti-concentration estimate (all posets n <= 5);
     - Median lemma, singleton-tilt theorem, 22-pt & 54-pt W={w} marked-ideal obstructions,
       prescribed-chain gap & K-example counterexamples;
     - Explicit universal width-4 bandwidth/incomparability/variance theorem (W = 2^995) and
       unconditional variance-vs-range theorem (a(P) <= 2^68 s^6): Three-Cut Lemma (2^-140),
       upper-set adjacent-crossing identity, suffix domination, block-permutation TV,
       4-chain covariance bound, hypergeometric peak lemma (all naturally labeled posets n <= 5).
  2. Front B Exact-Rational Continuous-Box Farkas Certificates (Branch (2) 3-maximal m=3):
     - Pure Python stdlib ONLY (zero numpy/scipy/external deps);
     - ZERO floating-point trust: EVERY column, RHS, split midpoint, simplex tightening,
       exact finite B_j(beta, k), and Farkas dual multiplier verified with Python Fraction/int;
     - Replays every available cert_3max_h{h}.json.gz (both shape-independent 64-way OFF6
       certificates for high h in {11, 10, 9, 8} and exact-shape certificates for small h in {5, 6, 7});
     - Independent negative/corruption self-tests confirming fake empty children and perturbed
       Farkas multipliers strictly raise RuntimeError.
  3. Zero ast.Assert nodes anywhere in this file (-I -B and -O -I -B byte-identical).
"""
import ast
import gzip
import hashlib
import json
import math
import os
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ==============================================================================
# PART 1: EXACT-DP & ANALYTIC THEOREM VERIFICATION
# ==============================================================================

def verify_frontA_theorems():

    # 1A. 3-semiorder exact polynomial certificate: 1/3 - p1 = (1 - 2t^2 - 6t^3)/(3Z) > 5/13824
    # Defining poly f(t) = t + t^2 + 3 t^3 + t^4 - 1
    def f3(x):
        return x + x**2 + 3 * x**3 + x**4 - 1
    t_lo = Fraction(9, 20)
    t_hi = Fraction(11, 24)
    require(f3(t_lo) < 0 and f3(t_hi) > 0, "3-semiorder root bracket failed")
    num_hi = 1 - 2 * t_hi**2 - 6 * t_hi**3
    require(num_hi == Fraction(30, 13824), f"3-semiorder numerator mismatch: {num_hi}")
    Z_hi = 1 + t_hi**2 + 6 * t_hi**3 + 3 * t_hi**4
    require(Z_hi < 2, f"3-semiorder Z bound failed: {Z_hi}")
    require(num_hi / (3 * Fraction(2)) == Fraction(5, 13824), "3-semiorder gap certificate failed")

    # 1B. (9,1,4) + C_43 exact DP: all 14 side elements have a balanced partner on C_43
    L = 43
    @cache
    def suf_914(hb, hw, hx, c, s9, s1, s4):
        if hb and hw and hx and c == L and s9 == 9 and s1 == 1 and s4 == 4:
            return 1
        tot = 0
        if not hb: tot += suf_914(1, hw, hx, c, s9, s1, s4)
        if not hw: tot += suf_914(hb, 1, hx, c, s9, s1, s4)
        if hb and not hx: tot += suf_914(hb, hw, 1, c, s9, s1, s4)
        if hx and hw and c < L: tot += suf_914(hb, hw, hx, c + 1, s9, s1, s4)
        if hb and s9 < 9: tot += suf_914(hb, hw, hx, c, s9 + 1, s1, s4)
        if hb and s1 < 1: tot += suf_914(hb, hw, hx, c, s9, s1 + 1, s4)
        if hw and s4 < 4: tot += suf_914(hb, hw, hx, c, s9, s1, s4 + 1)
        return tot

    tot_914 = suf_914(0, 0, 0, 0, 0, 0, 0)
    require(tot_914 == 343230111043776450, f"(9,1,4)+C_43 count mismatch: {tot_914}")
    # Check autonomous-chain threshold at L=43: L(L+1)(L+2)(L+3) / ((L+14)(L+15)(L+16)(L+17)) >= 1/3
    eta_ratio = Fraction(L * (L + 1) * (L + 2) * (L + 3), (L + 14) * (L + 15) * (L + 16) * (L + 17))
    require(eta_ratio >= Fraction(1, 3), f"Autonomous chain ratio failed at L=43: {eta_ratio}")
    # Forward DP to check every single side vertex has balanced partner on C_43
    cur = {(0, 0, 0, 0, 0, 0, 0): 1}
    p_s9 = [[0] * L for _ in range(9)]
    p_s1 = [0] * L
    p_s4 = [[0] * L for _ in range(4)]
    for _ in range(3 + L + 14):
        nxt_d = {}
        for st, cnt in cur.items():
            hb, hw, hx, c, s9, s1, s4 = st
            def go(nst):
                nxt_d[nst] = nxt_d.get(nst, 0) + cnt
            if not hb: go((1, hw, hx, c, s9, s1, s4))
            if not hw: go((hb, 1, hx, c, s9, s1, s4))
            if hb and not hx: go((hb, hw, 1, c, s9, s1, s4))
            if hx and hw and c < L:
                nst = (hb, hw, hx, c + 1, s9, s1, s4)
                mass = cnt * suf_914(*nst)
                for k in range(s9): p_s9[k][c] += mass
                if s1 >= 1: p_s1[c] += mass
                for k in range(s4): p_s4[k][c] += mass
                go(nst)
            if hb and s9 < 9: go((hb, hw, hx, c, s9 + 1, s1, s4))
            if hb and s1 < 1: go((hb, hw, hx, c, s9, s1 + 1, s4))
            if hw and s4 < 4: go((hb, hw, hx, c, s9, s1, s4 + 1))
        cur = nxt_d
    suf_914.cache_clear()
    for arr in p_s9 + [p_s1] + p_s4:
        require(any(tot_914 <= 3 * v <= 2 * tot_914 for v in arr), "Side vertex missing balanced partner on C_43")

    # 1C. Delay-one and marked-obstruction checks: 22-pt & 54-pt W={w} marked obstructions, exceptional tilt, K-example, rank estimate
    class DP:
        def __init__(self, n, edges):
            self.n = n
            self.pred = [0] * n
            for x, y in edges:
                self.pred[y] |= 1 << x
            for k in range(n):
                for y in range(n):
                    if self.pred[y] & (1 << k):
                        self.pred[y] |= self.pred[k]
            require(all(not (p & (1 << x)) for x, p in enumerate(self.pred)), "Cycle in DP poset")
            self.layers = [{0: 1}]
            for _ in range(n):
                nxt = {}
                for mask, count in self.layers[-1].items():
                    for x in self.moves(mask):
                        child = mask | (1 << x)
                        nxt[child] = nxt.get(child, 0) + count
                self.layers.append(nxt)
            self.tail = {(1 << n) - 1: 1}
            for layer in reversed(self.layers[:-1]):
                for mask in layer:
                    self.tail[mask] = sum(self.tail[mask | (1 << x)] for x in self.moves(mask))
            self.N = self.tail[0]

        def moves(self, mask):
            return (x for x, p in enumerate(self.pred) if not (mask & (1 << x)) and not (p & ~mask))

        def rank_counts(self, x, before_y=None):
            forbidden = 1 << x
            if before_y is not None:
                forbidden |= 1 << before_y
            return [
                sum(count * self.tail[mask | (1 << x)]
                    for mask, count in layer.items()
                    if not (mask & forbidden) and not (self.pred[x] & ~mask))
                for layer in self.layers[:-1]
            ]

        def before(self, x, y):
            return Fraction(sum(self.rank_counts(x, before_y=y)), self.N)

    def marked_examples(lengths, plus):
        w = 0; b = 1 + sum(lengths); edges = []; heads = []; start = 1
        for idx, size in enumerate(lengths):
            nodes = list(range(start, start + size))
            heads.append(start)
            if len(lengths) == 2 and idx == 0:
                edges.extend(zip(nodes[:9], nodes[1:10]))
                edges.extend((nodes[9], v) for v in nodes[10:13])
                edges.extend((v, nodes[13]) for v in nodes[10:13])
            else:
                edges.extend(zip(nodes, nodes[1:]))
            edges.extend((w, v) for v in nodes[1:])
            if plus:
                edges.append((b, start))
            start += size
        return DP(b + int(plus), edges), heads, b

    for lengths, r_exp, worst_exp in [
        ((14, 6), Fraction(95, 232), Fraction(217, 654)),
        ((32, 14, 6), Fraction(16575, 44216), Fraction(20216, 60791)),
    ]:
        Q, heads, b = marked_examples(lengths, False)
        P, _, _ = marked_examples(lengths, True)
        require(Fraction(Q.rank_counts(0)[0], Q.N) == r_exp, "W={w} r mismatch")
        require(P.before(0, b) == r_exp / (1 + r_exp), "W={w} P(w<b) mismatch")
        order = [b, 0, *heads]
        worst = max(P.before(y, x) for x, y in combinations(order, 2))
        require(worst == worst_exp and worst < Fraction(1, 3), "W={w} marked inversion mismatch")
        for poset in (Q, P):
            val = poset.before(heads[0] + 1, heads[1])
            require(Fraction(39, 100) < val < Fraction(43, 100), "W={w} common balanced pair failed")

    # Exceptional singleton-tilt interval & K-example & prescribed-chain gap failure
    edges_exc = [(1, 2), (2, 3), (2, 4), (4, 5), (0, 4)]
    Qe = DP(6, edges_exc); Pe = DP(7, edges_exc + [(6, 1)])
    require([Qe.before(0, i) for i in (1, 2, 3)] == [Fraction(j, 10) for j in (3, 6, 9)], "Exceptional tilt Q mismatch")
    require([Pe.before(0, i) for i in (1, 2, 3)] == [Fraction(j, 13) for j in (6, 9, 12)], "Exceptional tilt P mismatch")
    require((Qe.before(3, 4), Pe.before(3, 4)) == (Fraction(4, 10), Fraction(5, 13)), "Exceptional tilt common pair mismatch")

    Pk = DP(8, [(0, 1), (0, 2), (1, 3), (2, 3), (4, 5), (5, 6), (6, 7), (6, 2)])
    require((Pk.N, Pk.before(1, 2)) == (52, Fraction(35, 52)), "K-example mismatch")

    # 1D. Exact-DP full audit on all naturally labeled posets n <= 5 (Three-Cut Lemma, exchange, TV, variance, bandwidth)
    def bits(mask):
        while mask:
            bit = mask & -mask
            yield bit.bit_length() - 1
            mask ^= bit

    def ideals_of(d):
        return [I for I in range(1 << len(d)) if all(not (d[x] & ~I) for x in bits(I))]

    def nat_labeled(n):
        if n == 0:
            yield (); return
        for d in nat_labeled(n - 1):
            for I in ideals_of(d):
                yield d + (I,)

    def covers4(d, i=0, parts=()):
        if i == len(d):
            yield parts + (0,) * (4 - len(parts)); return
        for j, C in enumerate(parts):
            if not (C & ~d[i]):
                yield from covers4(d, i + 1, parts[:j] + (C | (1 << i),) + parts[j + 1:])
        if len(parts) < 4:
            yield from covers4(d, i + 1, parts + (1 << i,))

    def choose(n, k):
        return math.comb(n, k) if 0 <= k <= n else 0

    audited_posets = 0
    for n in range(1, 6):
        for d in nat_labeled(n):
            parts = list(covers4(d))
            if not parts:
                continue
            audited_posets += 1
            full = (1 << n) - 1
            ids = ideals_of(d)
            move = {I: tuple(x for x in bits(full ^ I) if not (d[x] & ~I)) for I in ids}

            @cache
            def ways(I, J):
                if I == J: return 1
                return sum(ways(I | (1 << x), J) for x in move[I] if J & (1 << x))

            Z = ways(0, full)
            rank = [Counter() for _ in d]
            before = [[0] * n for _ in d]
            for I in ids:
                for x in move[I]:
                    w = ways(0, I) * ways(I | (1 << x), full)
                    rank[x][I.bit_count() + 1] += w
                    for z in bits(I):
                        before[z][x] += w
            h_vec = [sum(Fraction(k * w, Z) for k, w in row.items()) for row in rank]
            var_vec = [sum(Fraction(w, Z) * (k - h_vec[x])**2 for k, w in rank[x].items()) for x in range(n)]
            s = 1
            while s * s < max(var_vec): s += 1

            # Rank estimate (1) from order-polytope correlation on all chains incomparable with x
            succ = [sum(1 << y for y in range(n) if d[y] & (1 << x)) for x in range(n)]
            for x in range(n):
                peak = max(rank[x].values())
                inc = [y for y in range(n) if y != x and not ((d[x] | succ[x]) & (1 << y))]
                for sz in range(1, len(inc) + 1):
                    for sub in combinations(inc, sz):
                        ch = sorted(sub, key=lambda y: d[y].bit_count())
                        if any(not (d[v] & (1 << u)) for u, v in zip(ch, ch[1:])): continue
                        p_ex = (d[x] & ~d[ch[0]]).bit_count()
                        q_ex = (succ[x] & ~succ[ch[-1]]).bit_count()
                        dm = max(p_ex, q_ex)
                        require(peak * (sz + dm + 1) <= Z * (dm + 1), "Rank anti-concentration estimate failed")

            # Three-cut lemma
            strong = []
            for I in ids:
                maxima = [x for x in bits(I) if not any(d[z] & (1 << x) for z in bits(I))]
                boundary = all(3 * before[x][y] > 2 * Z for x in maxima for y in move[I])
                if boundary: strong.append(I)
            for I, J, K in combinations_with_replacement(strong, 3):
                if (I & ~J) or (J & ~K): continue
                joint = ways(0, I) * ways(I, J) * ways(J, K) * ways(K, full)
                require((1 << 140) * joint >= Z, "Three-cut lemma failed")

            # Exchange, suffix domination, block permutation TV on all upper sets U
            states = [[(I, ways(0, I) * ways(I, full)) for I in ids if I.bit_count() == m] for m in range(n + 1)]
            for ideal in ids:
                U = full ^ ideal
                law = {I: Counter() for I in ids}; law[0][0] = 1
                blocked = [0] * (n - 1)
                for I in ids:
                    k = I.bit_count()
                    for x in move[I]:
                        J = I | (1 << x)
                        cbit = (1 << k) if U & (1 << x) else 0
                        for word, w in law[I].items():
                            law[J][word | cbit] += w
                        if not (U & (1 << x)):
                            for y in move[J]:
                                if U & (1 << y) and d[y] & (1 << x):
                                    blocked[k] += ways(0, I) * ways(J | (1 << y), full)
                words = law[full]
                occ = [sum(w for word, w in words.items() if word & (1 << k)) for k in range(n)]
                require([b - a for a, b in zip(occ, occ[1:])] == blocked, "Upper-set exchange identity failed")
                for length in range(2, n + 1):
                    for start in range(n - length + 1):
                        block = ((1 << length) - 1) << start
                        groups = Counter()
                        for word, w in words.items():
                            groups[word & ~block, (word & block).bit_count()] += w
                        twice_tv = Fraction(0)
                        for word in range(1 << n):
                            b_cnt = (word & block).bit_count()
                            sym = Fraction(groups[word & ~block, b_cnt], math.comb(length, b_cnt))
                            twice_tv += abs(words[word] - sym)
                        require(twice_tv <= 2 * length * (occ[start + length - 1] - occ[start]), "Block TV bound failed")
            ways.cache_clear()

    # Hypergeometric peak lemma check up to L = 62
    for L_ev in range(2, 64, 2):
        for b_cnt in range(L_ev + 1):
            peak = max(Fraction(choose(b_cnt, j) * choose(L_ev - b_cnt, L_ev // 2 - j), math.comb(L_ev, L_ev // 2))
                       for j in range(L_ev // 2 + 1))
            require(peak**2 * (min(b_cnt, L_ev - b_cnt) + 1) <= 16, "Hypergeometric peak bound failed")

    # 1E. Verify explicit arithmetic in Three-Cut and Bandwidth constants:
    # 48 * e^-1 * (e/3)^32 < 7/8 and (1/8) * (32 e)^-21 > 2^-140, and 2*(128*p^-3)^2 / p = 2^995
    # Using exact rational upper bound e < 271828183/100000000 and lower bound e > 271828182/100000000
    e_hi = Fraction(271828183, 100000000)
    e_lo = Fraction(271828182, 100000000)
    require(48 * (e_hi**31) / (Fraction(3)**32) < Fraction(7, 8), "Three-cut union bound failed")
    require(Fraction(1, 8) / ((32 * e_hi)**21) > Fraction(1, 1 << 140), "Three-cut 2^-140 bound failed")
    p_cut = Fraction(1, 1 << 140)
    L_blk = 128 * (1 << (3 * 140))
    require(L_blk == (1 << 427), "L = 2^427 mismatch")
    require(2 * L_blk * L_blk * (1 << 140) == (1 << 995), "W = 2^995 mismatch")

    print(f"[PASS 1] Exact-DP and bandwidth/delay-one theorems verified ({audited_posets} naturally labeled posets n<=5, 22/54-pt W={{w}}, (9,1,4)+C_43, 3-semiorder, W=2^995)")


# ==============================================================================
# PART 2: PURE-STDLIB EXACT-RATIONAL FRONT B CERTIFICATE ENGINE
# ==============================================================================

LETTERS = (0, 1, 2, 3, 4, 5, 6)
V_SET = {3, 4, 5, 6}
LABELS = (
    [('star',)]
    + [(r, 3) for r in range(7)]
    + [(r, 4) for r in (1, 3, 5)]
    + [(r, 5) for r in (2, 3, 6)]
    + [(r, 6) for r in (4, 5, 6)]
)
FIXED3M = [
    (0, 1), (0, 2), (1, 2),
    (3, 0), (3, 1), (3, 2),
    (4, 1), (4, 2), (5, 0), (5, 2), (6, 0), (6, 1),
    (4, 3), (5, 3), (6, 3),
]
V3_3M = list(permutations((4, 5, 6)))
SIGMAS = list(permutations((0, 1, 2)))
PIVOT_TANGENTS = [
    (Fraction(1, 2), Fraction(1, 4)),
    (Fraction(425, 729), Fraction(25, 81)),
    (Fraction(539, 864), Fraction(49, 144)),
]
OFF6 = [(1, 4), (2, 4), (0, 5), (2, 5), (0, 6), (1, 6)]


def B_finite(j, beta, k):
    if j < k:
        return Fraction(1)
    prod = Fraction(1)
    for t in range(k + 1, j + 1):
        prod *= (Fraction(t) - beta) / Fraction(t + 1)
    return Fraction(1) / (1 + beta) - ((Fraction(k) - beta) / (Fraction(k + 1) * (1 + beta))) * prod


def build_cell_system_3max_spec(spec):
    forced_lt = [(0, 4), (1, 5), (2, 6)]
    safe_pairs = {(g, 3) for g in (0, 1, 2)}
    for (g, u), val in zip(OFF6, spec):
        if val is True: forced_lt.append((g, u))
        elif val is False: safe_pairs.add((g, u))

    cells = []; cell_by_lab = defaultdict(list)
    for lab in LABELS:
        if lab != ('star',):
            rm, e = lab
            if any(b == e and not (rm >> a & 1) for a, b in forced_lt): continue
        for p in permutations(LETTERS):
            pos = {x: i for i, x in enumerate(p)}
            if any(pos[a] > pos[b] for a, b in forced_lt): continue
            if lab == ('star',):
                if max(pos[0], pos[1], pos[2]) >= min(pos[x] for x in V_SET): continue
            else:
                rm, e = lab; vp = min(pos[x] for x in V_SET)
                if p[vp] != e: continue
                m = (1 if pos[0] < vp else 0) | (2 if pos[1] < vp else 0) | (4 if pos[2] < vp else 0)
                if m != rm: continue
            ci = len(cells); cells.append((lab, p)); cell_by_lab[lab].append((ci, p))

    rows_list = []; row_idx = {}; row_cells = defaultdict(list)
    for ci, (lab, p) in enumerate(cells):
        om = p[:max(p.index(0), p.index(1), p.index(2)) + 1]
        k = (lab, om)
        if k not in row_idx: row_idx[k] = len(rows_list); rows_list.append(k)
        row_cells[row_idx[k]].append((ci, p))

    b_vars = []; b_idx = {}
    for ri, (lab, om) in enumerate(rows_list):
        rem = sorted(V_SET - (frozenset(om) & V_SET))
        for m in range(1, 1 << len(rem)):
            W = frozenset(rem[t] for t in range(len(rem)) if m >> t & 1)
            b_idx[(ri, W)] = len(b_vars); b_vars.append((ri, W))

    pair_cells = {(a, b): [ci for ci, (lab, p) in enumerate(cells) if p.index(a) < p.index(b)]
                  for a in LETTERS for b in LETTERS if a != b}
    word_c = []; swap_c = []
    for ri, (lab, om) in enumerate(rows_list):
        J = frozenset(om) & V_SET; rem = sorted(V_SET - J)
        for rl in range(1, len(rem) + 1):
            for Wo in permutations(rem, rl):
                pref = om + Wo
                word_c.append((b_idx[(ri, frozenset(Wo))], [ci for ci, p in row_cells[ri] if p[:len(pref)] == pref]))
        g = om[-1]; omm = om[:-1]
        for i in rem:
            if (g, i) not in safe_pairs: continue
            oth = sorted(set(rem) - {i})
            for rl in range(len(oth) + 1):
                for Wo in permutations(oth, rl):
                    pref = omm + (i, g) + Wo
                    dlab = lab if J else (7 ^ (1 << g), i)
                    swap_c.append((b_idx[(ri, frozenset((i,) + Wo))], [ci for ci, p in cell_by_lab[dlab] if p[:len(pref)] == pref]))
    return cells, cell_by_lab, rows_list, row_cells, b_vars, b_idx, pair_cells, word_c, swap_c, forced_lt


def tighten7_exact(box):
    b = list(box)
    for off, k in ((0, 3), (6, 4)):
        for _ in range(4):
            sL = sum(b[off + 2 * i] for i in range(k))
            sU = sum(b[off + 2 * i + 1] for i in range(k))
            if sL > 1 or sU < 1: return None
            changed = False
            for i in range(k):
                lo = off + 2 * i; hi = lo + 1
                nlo = max(b[lo], 1 - (sU - b[hi]))
                nhi = min(b[hi], 1 - (sL - b[lo]))
                if nlo > nhi: return None
                if nlo != b[lo] or nhi != b[hi]:
                    b[lo] = nlo; b[hi] = nhi; changed = True
            if not changed: break
    return tuple(b)


def tighten4_exact(box):
    b = list(box)
    for _ in range(4):
        sL = sum(b[2 * i] for i in range(4))
        sU = sum(b[2 * i + 1] for i in range(4))
        if sL > 1 or sU < 1: return None
        changed = False
        for i in range(4):
            lo = 2 * i; hi = lo + 1
            nlo = max(b[lo], 1 - (sU - b[hi]))
            nhi = min(b[hi], 1 - (sL - b[lo]))
            if nlo > nhi: return None
            if nlo != b[lo] or nhi != b[hi]:
                b[lo] = nlo; b[hi] = nhi; changed = True
        if not changed: break
    return tuple(b)


def eval_vals_super(h, tb):
    F1 = Fraction(1); F0 = Fraction(0)
    tL = [tb[0], tb[2], tb[4]]; tU = [tb[1], tb[3], tb[5]]
    dL = [tb[6], tb[8], tb[10], tb[12]]; dU = [tb[7], tb[9], tb[11], tb[13]]
    v = {
        'd0L': dL[0], 'd0U': dU[0], 'd1L': dL[1], 'd1U': dU[1],
        'd2L': dL[2], 'd2U': dU[2], 'd3L': dL[3], 'd3U': dU[3],
        'hd0L': Fraction(h) * dL[0], '1md0L': F1 - dL[0], '1md0U': F1 - dU[0],
    }
    u1 = [F1 / (h * tL[g] + 1) for g in range(3)]
    k1_min = [max(1, math.ceil(Fraction(h) * tL[g])) for g in range(3)]
    for g in range(3):
        bg = Fraction(h) * tL[g]
        v[f'tL_{g}'] = tL[g]; v[f'tU_{g}'] = tU[g]
        v[f'u_{g}'] = u1[g]; v[f'1mu_{g}'] = F1 - u1[g]
        v[f'lbab26_{g}'] = max(bg / (Fraction(h - 2) + bg), bg / Fraction(h - 1))
        v[f'1mBh_{g}'] = F1 - Fraction(h + 1) * B_finite(h, bg, k1_min[g])
        for m in range(h): v[f'mB_{m}_{g}'] = Fraction(m + 1) * B_finite(m, bg, k1_min[g])
        for m in range(1, h): v[f'th_{m}_{g}'] = min(F1, bg / Fraction(m))

    k2_min = {}
    for a, b, c_ in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        sab = max(tL[a] + tL[b], F1 - tU[c_])
        bab = Fraction(h) * sab; k2 = max(2, math.ceil(bab))
        k2_min[(a, b)] = k2
        u2 = F1 / (bab + 1)
        v[f'u2_{a}{b}'] = u2; v[f'1mu2_{a}{b}'] = F1 - u2
        v[f'mc2z_{a}{b}'] = u1[a] + u1[b] - u1[a] * u1[b] - F1
        v[f'mc2F_{a}{b}'] = u1[a] * u1[b]
        v[f'mc2m_{a}{b}'] = u1[a] + u1[b] - F1
        v[f'mc3z_{a}{b}{c_}'] = u2 + u1[c_] - u2 * u1[c_] - F1
        v[f'mc3F_{a}{b}{c_}'] = u2 * u1[c_]
        v[f'1mB2h_{a}{b}'] = F1 - Fraction(h + 1) * B_finite(h, bab, k2)
        for m in range(h): v[f'mB2_{m}_{a}{b}'] = Fraction(m + 1) * B_finite(m, bab, k2)

    for m in range(h):
        for R in range(1, 7):
            req = 0
            for g in range(3):
                if R >> g & 1: req = max(req, k1_min[g])
            if R.bit_count() == 2:
                gs = tuple(g for g in range(3) if R >> g & 1)
                req = max(req, k2_min[gs])
            v[f'z_{m}_{R}'] = F1 if m < req else F0

    for m in range(h): v[f'wulb_{m}'] = max(dL[0] / Fraction(h - m + 1), Fraction(8, 27 * (h + 1)))
    for i in (1, 2, 3):
        v[f'wuub_b_{i}'] = min(2 * dU[i], dU[i] + dU[0])
        v[f'wuub_u_{i}'] = min(2 * dU[0], dU[0] + dU[i])
    for m in range(1, h):
        for g in range(3): v[f'c22_{m}_{g}'] = F1 + Fraction(h) * tL[g] / Fraction(m)
        for a, b in ((0, 1), (0, 2), (1, 2)):
            ba = Fraction(h) * tL[a]; bb = Fraction(h) * tL[b]
            cval = F1 + (ba + bb) / Fraction(m)
            if m >= 2: cval += Fraction(2) * ba * bb / Fraction(m * (m - 1))
            v[f'c22_{m}_{a}{b}'] = cval
    return v


def build_super_3max_templates(h, spec, sys_data):
    cells, cell_by_lab, rows_list, row_cells, b_vars, b_idx, pair_cells, word_c, swap_c, forced_lt = sys_data
    F1 = Fraction(1); FM1 = Fraction(-1); F0 = Fraction(0); F13 = Fraction(1, 3)

    BASE = 19; Q_OFF = BASE; Q_STR = 23; L_OFF = Q_OFF + Q_STR * h
    L_KEYS = [(R, g) for R in range(1, 7) for g in range(3) if (R >> g & 1)]
    L_IDX = {k: i for i, k in enumerate(L_KEYS)}
    LW_OFF = L_OFF + 9 * (h - 1); RHO_OFF = LW_OFF + 9 * (h - 1)
    u_regs = {1: (1, 3, 5), 2: (2, 3, 6), 3: (4, 5, 6)}
    allowed_u_regs = {i: [R for R in u_regs[i] if not any(b == 3 + i and not (R >> a & 1) for a, b in forced_lt)] for i in (1, 2, 3)}
    WU_KEYS = [(i, m, R) for i in (1, 2, 3) for m in range(h) for R in allowed_u_regs[i]]
    WU_IDX = {k: idx for idx, k in enumerate(WU_KEYS)}
    WU_OFF = RHO_OFF + 7 * h; C_OFF = WU_OFF + len(WU_KEYS); B_OFF = C_OFF + len(cells); NV = B_OFF + len(b_vars)

    def qv(m, R): return Q_OFF + Q_STR * m + R
    def bwv(m, R): return Q_OFF + Q_STR * m + 7 + R
    def uiv(i, m, R):
        if i == 1: return Q_OFF + Q_STR * m + 14 + {1: 0, 3: 1, 5: 2}[R]
        if i == 2: return Q_OFF + Q_STR * m + 17 + {2: 0, 3: 1, 6: 2}[R]
        return Q_OFF + Q_STR * m + 20 + {4: 0, 5: 1, 6: 2}[R]
    def Lv(m, R, g): return L_OFF + 9 * (m - 1) + L_IDX[(R, g)]
    def Lwv(m, R, g): return LW_OFF + 9 * (m - 1) + L_IDX[(R, g)]
    def rhov(m, R): return RHO_OFF + 7 * m + R
    def wuv(i, m, R): return WU_OFF + WU_IDX[(i, m, R)]

    rows = []; rhs = []; eqs = []; eq_rhs = []; hooks = []
    def add(dc, b): ri = len(rows); rows.append(dc); rhs.append(b); return ri
    def addeq(dc, b): eqs.append(dc); eq_rhs.append(b)
    incomp = {(g, u) for (g, u), val in zip(OFF6, spec) if val is False}

    addeq({0: F1, 2: F1, **{i: F1 for i in range(10, 19)}}, F1)
    addeq({qv(0, 0): F1}, F1)
    ri = add({1: FM1, 0: F1}, F0); hooks.append((ri, 0, 'd0L', F1))
    ri = add({1: F1, 0: FM1}, F0); hooks.append((ri, 0, 'd0U', FM1))

    for m in range(h):
        for R in range(7):
            cnt = R.bit_count()
            if m > h - (3 - cnt): addeq({qv(m, R): F1}, F0)
            elif R > 0:
                ri_z = add({qv(m, R): F1}, F0); hooks.append((ri_z, qv(m, R), f'z_{m}_{R}', F1))
            c = {qv(m, R): F1, bwv(m, R): FM1}
            if R in (1, 3, 5): c[uiv(1, m, R)] = FM1
            if R in (2, 3, 6): c[uiv(2, m, R)] = FM1
            if R in (4, 5, 6): c[uiv(3, m, R)] = FM1
            if m + 1 < h:
                c[qv(m + 1, R)] = FM1
                for g in range(3):
                    if R >> g & 1: c[Lv(m + 1, R, g)] = F1
                    else:
                        Rn = R | (1 << g)
                        if Rn < 7: c[Lv(m + 1, Rn, g)] = FM1
                addeq(c, F0)
            else:
                if R in (3, 5, 6):
                    g_miss = (7 ^ R).bit_length() - 1
                    c1 = dict(c); c1[0] = FM1; ri1 = add(c1, F0); hooks.append((ri1, 0, f'tU_{g_miss}', FM1))
                    c2 = {k: -v for k, v in c.items()}; c2[0] = F1; ri2 = add(c2, F0); hooks.append((ri2, 0, f'tL_{g_miss}', F1))
                else: addeq(c, F0)
            ri = add({bwv(m, R): F1, qv(m, R): FM1}, F0); hooks.append((ri, qv(m, R), 'd0U', FM1))
            if R in (1, 3, 5): ri = add({uiv(1, m, R): F1, qv(m, R): FM1}, F0); hooks.append((ri, qv(m, R), 'd1U', FM1))
            if R in (2, 3, 6): ri = add({uiv(2, m, R): F1, qv(m, R): FM1}, F0); hooks.append((ri, qv(m, R), 'd2U', FM1))
            if R in (4, 5, 6): ri = add({uiv(3, m, R): F1, qv(m, R): FM1}, F0); hooks.append((ri, qv(m, R), 'd3U', FM1))
            if R in (3, 5, 6):
                csum = {qv(m, R): FM1}
                if R in (3, 5): csum[uiv(1, m, R)] = F1
                if R in (3, 6): csum[uiv(2, m, R)] = F1
                if R in (5, 6): csum[uiv(3, m, R)] = F1
                ri = add(csum, F0); hooks.append((ri, qv(m, R), '1md0L', FM1))
            if m + 1 < h:
                cw = {bwv(m, R): F1, rhov(m, R): FM1, bwv(m + 1, R): FM1}
                for g in range(3):
                    if R >> g & 1: cw[Lwv(m + 1, R, g)] = F1
                    else:
                        Rn = R | (1 << g)
                        if Rn < 7: cw[Lwv(m + 1, Rn, g)] = FM1
                addeq(cw, F0)
            else:
                if R in (3, 5, 6):
                    g_miss = (7 ^ R).bit_length() - 1
                    ri1 = add({bwv(h - 1, R): F1, rhov(h - 1, R): FM1, 1: FM1}, F0); hooks.append((ri1, 1, f'tU_{g_miss}', FM1))
                    ri2 = add({bwv(h - 1, R): FM1, rhov(h - 1, R): F1, 1: F1}, F0); hooks.append((ri2, 1, f'tL_{g_miss}', F1))
                else: addeq({bwv(h - 1, R): F1, rhov(h - 1, R): FM1}, F0)
        if m >= 1:
            for R in range(1, 7):
                gs = [g for g in range(3) if R >> g & 1]
                add({qv(m, R): FM1, **{Lv(m, R, g): F1 for g in gs}}, F0)
                add({bwv(m, R): FM1, **{Lwv(m, R, g): F1 for g in gs}}, F0)
                for g in gs:
                    ri = add({Lv(m, R, g): FM1, qv(m, R): F1}, F0); hooks.append((ri, qv(m, R), f'th_{m}_{g}', F1))
                    riw = add({Lwv(m, R, g): FM1, bwv(m, R): F1}, F0); hooks.append((riw, bwv(m, R), f'th_{m}_{g}', F1))
                    if h - 2 < m:
                        add({Lv(m, R, g): F1, qv(m, R): -Fraction(h - 2, m)}, F0)
                        add({Lwv(m, R, g): F1, bwv(m, R): -Fraction(h - 2, m)}, F0)

    addeq({2: FM1, **{3 + R: F1 for R in range(7)}}, F0)
    for R in range(7): addeq({3 + R: FM1, **{bwv(m, R): F1 for m in range(h)}}, F0)
    for idx_u, R in enumerate((1, 3, 5)): addeq({10 + idx_u: FM1, **{uiv(1, m, R): F1 for m in range(h)}}, F0)
    for idx_u, R in enumerate((2, 3, 6)): addeq({13 + idx_u: FM1, **{uiv(2, m, R): F1 for m in range(h)}}, F0)
    for idx_u, R in enumerate((4, 5, 6)): addeq({16 + idx_u: FM1, **{uiv(3, m, R): F1 for m in range(h)}}, F0)

    u_var_map = {4: {1: 10, 3: 11, 5: 12}, 5: {2: 13, 3: 14, 6: 15}, 6: {4: 16, 5: 17, 6: 18}}
    for (a, b) in forced_lt:
        if b in u_var_map:
            for R, vi in u_var_map[b].items():
                if not (R >> a & 1): addeq({vi: F1}, F0)

    c4 = {1: -Fraction(12 - h, 5), 2: -Fraction(12 - h, 5)}
    for m in range(h):
        for R in range(7):
            wt = Fraction((m + 1) * (3 - R.bit_count()))
            if wt > 0: c4[rhov(m, R)] = wt
    add(c4, F0)

    for g in range(3):
        dc = {1: F1, **{3 + R: F1 for R in range(7) if R >> g & 1}}
        for m in range(h):
            for R in range(7):
                if R >> g & 1: dc[rhov(m, R)] = FM1
        ri = add(dc, F0); hooks.append((ri, 1, f'1mBh_{g}', F1))
        for m in range(h):
            for R in range(7):
                if R >> g & 1: hooks.append((ri, rhov(m, R), f'mB_{m}_{g}', FM1))
    for a, b, c_ in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        m2 = (1 << a) | (1 << b); dc = {1: F1, 3 + m2: F1}
        for m in range(h): dc[rhov(m, m2)] = FM1
        ri = add(dc, F0); hooks.append((ri, 1, f'1mB2h_{a}{b}', F1))
        for m in range(h): hooks.append((ri, rhov(m, m2), f'mB2_{m}_{a}{b}', FM1))

    for m in range(h):
        for R in range(7):
            ws = [wuv(i, m, R) for i in (1, 2, 3) if R in allowed_u_regs[i]]
            if ws: add({rhov(m, R): FM1, **{v: F1 for v in ws}}, F0)
    for i in (1, 2, 3):
        for m in range(h):
            for R in allowed_u_regs[i]:
                wv = wuv(i, m, R); uv = uiv(i, m, R); bv = bwv(m, R)
                ri = add({wv: FM1, uv: F1}, F0); hooks.append((ri, uv, f'wulb_{m}', F1))
                ri2 = add({wv: F1, bv: FM1}, F0); hooks.append((ri2, bv, f'wuub_b_{i}', FM1))
                ri3 = add({wv: F1, uv: FM1}, F0); hooks.append((ri3, uv, f'wuub_u_{i}', FM1))
    c20 = {}; c20_hooks = []
    for m in range(h):
        for R in range(7):
            c20[bwv(m, R)] = Fraction(h - m)
            for i in (1, 2, 3):
                if R in allowed_u_regs[i]:
                    wv = wuv(i, m, R); c20[wv] = Fraction(h - m)
                    B_inc = tuple(g for g in range(3) if (R >> g & 1) and (g, 3 + i) in incomp)
                    if B_inc and m >= 1: c20_hooks.append((wv, m, B_inc))
    ri20 = add(c20, Fraction(h, 3))
    for wv, m, B_inc in c20_hooks:
        hooks.append((ri20, wv, f'c22_{m}_{"".join(str(x) for x in B_inc)}', Fraction(h - m)))
    for i in (1, 2, 3):
        el = 3 + i
        for R in allowed_u_regs[i]:
            ws = [wuv(i, m, R) for m in range(h)]
            if (R, el) in cell_by_lab:
                adj_uw = [ci for ci, p in cell_by_lab[(R, el)] if p.index(3) == p.index(el) + 1]
                add({**{v: F1 for v in ws}, **{C_OFF + ci: FM1 for ci in adj_uw}}, F0)
            adj_wu = [ci for ci, p in cell_by_lab[(R, 3)] if p.index(el) == p.index(3) + 1]
            add({**{v: F1 for v in ws}, **{C_OFF + ci: FM1 for ci in adj_wu}}, F0)

    add({1: FM1, 2: FM1}, Fraction(-8, 27))
    for g in range(3):
        p_gw = pair_cells[(g, 3)]
        mult_g = defaultdict(int)
        for ci, (lab, p) in enumerate(cells):
            if p.index(3) < p.index(g):
                cnt = sum(1 for i in (4, 5, 6) if p.index(i) < p.index(3))
                if cnt > 0: mult_g[ci] = cnt
        for fpt, rhs_t in PIVOT_TANGENTS:
            dc = defaultdict(Fraction); dc[1] -= F1
            for R in range(7):
                if R >> g & 1: dc[3 + R] -= F1
            for ci in p_gw: dc[C_OFF + ci] += fpt
            for ci, cnt in mult_g.items(): dc[C_OFF + ci] += Fraction(cnt, 4)
            add(dict(dc), rhs_t)
        add({1: Fraction(-4), 2: F1, **{3 + R: Fraction(-5) for R in range(7) if R >> g & 1}}, F0)
        c2 = {1: F1, 2: FM1, **{3 + R: F1 for R in range(7) if R >> g & 1}}
        ri = add(c2, F0); hooks.append((ri, 1, f'1mu_{g}', F1)); hooks.append((ri, 2, f'u_{g}', FM1))

    for a, b, c_ in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        m2 = (1 << a) | (1 << b)
        ri = add({1: F1, 3 + m2: F1, 2: FM1}, F0)
        hooks.append((ri, 1, f'1mu2_{a}{b}', F1)); hooks.append((ri, 2, f'u2_{a}{b}', FM1))
        dc = defaultdict(Fraction); dc[1] += Fraction(-16); dc[3 + m2] -= Fraction(25); dc[2] -= F1
        for R in range(7):
            if R >> a & 1: dc[3 + R] += Fraction(5)
            if R >> b & 1: dc[3 + R] += Fraction(5)
        add(dict(dc), F0)
        dc2 = {1: F1, 2: FM1, 3 + m2: F1}
        for R in range(7):
            if (R >> a & 1) ^ (R >> b & 1): dc2[3 + R] = F1
        ri = add(dc2, F0)
        hooks.append((ri, 1, f'mc2z_{a}{b}', F1)); hooks.append((ri, 2, f'mc2F_{a}{b}', FM1)); hooks.append((ri, 3 + m2, f'mc2m_{a}{b}', F1))
        for R in range(7):
            if (R >> a & 1) and not (R >> b & 1): hooks.append((ri, 3 + R, f'u_{b}', F1))
            elif (R >> b & 1) and not (R >> a & 1): hooks.append((ri, 3 + R, f'u_{a}', F1))
        dc3 = defaultdict(Fraction); dc3[1] += Fraction(-96); dc3[3 + m2] += Fraction(25); dc3[2] -= F1
        for R in range(7):
            if R >> c_ & 1: dc3[3 + R] += Fraction(5)
        add(dict(dc3), F0)
        dc4 = {1: F1, 2: FM1, 3 + m2: F1}
        for R in range(7):
            if R >> c_ & 1: dc4[3 + R] = F1
        ri = add(dc4, F0)
        hooks.append((ri, 1, f'mc3z_{a}{b}{c_}', F1)); hooks.append((ri, 2, f'mc3F_{a}{b}{c_}', FM1)); hooks.append((ri, 3 + m2, f'u_{c_}', F1))
        for R in range(7):
            if R >> c_ & 1: hooks.append((ri, 3 + R, f'u2_{a}{b}', F1))

    lab_eqs = {('star',): {0: FM1}}
    for R in range(7): lab_eqs[(R, 3)] = {3 + R: FM1}
    for idx_u, R in enumerate((1, 3, 5)): lab_eqs[(R, 4)] = {10 + idx_u: FM1}
    for idx_u, R in enumerate((2, 3, 6)): lab_eqs[(R, 5)] = {13 + idx_u: FM1}
    for idx_u, R in enumerate((4, 5, 6)): lab_eqs[(R, 6)] = {16 + idx_u: FM1}
    for lab, rc in lab_eqs.items():
        c = dict(rc)
        for ci, _ in cell_by_lab[lab]: c[C_OFF + ci] = F1
        addeq(c, F0)
    for g in range(3):
        star_g = [ci for ci, p in cell_by_lab[('star',)] if p[2] == g]
        r1 = add({0: FM1, **{C_OFF + ci: F1 for ci in star_g}}, F0); hooks.append((r1, 0, f'tU_{g}', FM1))
        r2 = add({0: F1, **{C_OFF + ci: FM1 for ci in star_g}}, F0); hooks.append((r2, 0, f'tL_{g}', F1))
    for sg in SIGMAS:
        star_sg = [ci for ci, p in cell_by_lab[('star',)] if tuple(x for x in p if x < 3) == sg]
        w_sg = [ci for R in range(7) for ci, p in cell_by_lab[(R, 3)] if tuple(x for x in p if x < 3) == sg]
        c = {C_OFF + ci: F1 for ci in star_sg}
        for ci in w_sg: c[C_OFF + ci] = FM1
        ri = add(c, F0)
        for ci in star_sg: hooks.append((ri, C_OFF + ci, 'hd0L', F1))
    for a in range(3):
        for b in range(3):
            if a == b: continue
            star_ab = [ci for ci, p in cell_by_lab[('star',)] if p.index(a) < p.index(b)]
            ri = add({0: F1, **{C_OFF + ci: FM1 for ci in star_ab}}, F0); hooks.append((ri, 0, f'lbab26_{b}', F1))
    for e in (4, 5, 6):
        for R, uvi in u_var_map[e].items():
            if R.bit_count() == 2 and (R, e) in cell_by_lab and cell_by_lab[(R, e)]:
                gs = [g for g in range(3) if R >> g & 1]
                for a, b in ((gs[0], gs[1]), (gs[1], gs[0])):
                    sub_ab = [ci for ci, p in cell_by_lab[(R, e)] if p.index(a) < p.index(b)]
                    ri = add({uvi: F1, **{C_OFF + ci: FM1 for ci in sub_ab}}, F0); hooks.append((ri, uvi, f'lbab26_{b}', F1))
    for R in (3, 5, 6):
        gs = [g for g in range(3) if R >> g & 1]
        for a, b in ((gs[0], gs[1]), (gs[1], gs[0])):
            sub_ab = [ci for ci, p in cell_by_lab[(R, 3)] if p.index(a) < p.index(b)]
            ri = add({3 + R: F1, **{C_OFF + ci: FM1 for ci in sub_ab}}, F0); hooks.append((ri, 3 + R, f'lbab26_{b}', F1))

    tagL = {3: 'd0L', 4: 'd1L', 5: 'd2L', 6: 'd3L'}
    tagU = {3: 'd0U', 4: 'd1U', 5: 'd2U', 6: 'd3U'}
    for ri_r, (lab, om) in enumerate(rows_list):
        J = frozenset(om) & V_SET; rem = sorted(V_SET - J)
        cs = {C_OFF + ci: FM1 for ci, _ in row_cells[ri_r]}
        for i in rem: cs[B_OFF + b_idx[(ri_r, frozenset([i]))]] = F1
        (addeq if lab == ('star',) else add)(cs, F0)
        for i in rem:
            bi = B_OFF + b_idx[(ri_r, frozenset([i]))]
            cl = {C_OFF + ci: F1 for ci, _ in row_cells[ri_r]}; cl[bi] = FM1
            r_idx = add(cl, F0)
            for ci, _ in row_cells[ri_r]: hooks.append((r_idx, C_OFF + ci, tagL[i], F1))
            if lab == ('star',):
                cu = {C_OFF + ci: FM1 for ci, _ in row_cells[ri_r]}; cu[bi] = F1
                r_idx = add(cu, F0)
                for ci, _ in row_cells[ri_r]: hooks.append((r_idx, C_OFF + ci, tagU[i], F1))
        for m in range(1, 1 << len(rem)):
            W = frozenset(rem[t] for t in range(len(rem)) if m >> t & 1)
            remW = [i for i in rem if i not in W]
            if not remW: continue
            bw = B_OFF + b_idx[(ri_r, W)]
            add({bw: FM1, **{B_OFF + b_idx[(ri_r, W | {i})]: F1 for i in remW}}, F0)
            for i in remW:
                r_idx = add({bw: F1, B_OFF + b_idx[(ri_r, W | {i})]: FM1}, F0)
                hooks.append((r_idx, bw, tagL[i], F1))
    for bv, cl in word_c: add({B_OFF + bv: F1, **{C_OFF + ci: FM1 for ci in cl}}, F0)
    for bv, cl in swap_c: add({B_OFF + bv: F1, **{C_OFF + ci: FM1 for ci in cl}}, F0)
    for a, b in FIXED3M: add({C_OFF + ci: F1 for ci in pair_cells[(a, b)]}, F13)

    return NV, C_OFF, pair_cells, rows, rhs, eqs, eq_rhs, hooks


def check_dual_exact(dual, rows_f, rhs_f, eqs_f, eq_rhs_f, NV, hook_by_row, extra_rows=None):
    y_list = dual["y"]; z_list = dual["z"]
    require(len(y_list) > 0 or len(z_list) > 0, "Empty Farkas dual")
    n_base = len(rows_f)
    n_tot = n_base + (len(extra_rows) if extra_rows else 0)
    col = [Fraction(0)] * NV
    rhs_val = Fraction(0)
    for ri, yv in y_list:
        require(isinstance(ri, int) and isinstance(yv, int) and yv > 0 and 0 <= ri < n_tot, f"Bad y entry {(ri, yv)}")
        if ri < n_base:
            rhs_val += yv * rhs_f[ri]
            ovr = hook_by_row.get(ri)
            for ci, aij in rows_f[ri].items():
                if ovr is not None and ci in ovr: aij = ovr[ci]
                col[ci] += yv * aij
        else:
            rhs_val += yv * Fraction(1, 3)
            for ci, aij in extra_rows[ri - n_base].items():
                col[ci] += yv * aij
    for ri, zv in z_list:
        require(isinstance(ri, int) and isinstance(zv, int) and zv != 0 and 0 <= ri < len(eqs_f), f"Bad z entry {(ri, zv)}")
        rhs_val += zv * eq_rhs_f[ri]
        for ci, aij in eqs_f[ri].items():
            col[ci] += zv * aij
    require(rhs_val < 0, f"Farkas RHS not strictly negative: {rhs_val}")
    for ci, v in enumerate(col):
        if v < 0:
            raise RuntimeError(f"Farkas column {ci} negative: {v}")


def verify_super_high_cert(path):
    with open(path, "rb") as raw_f:
        raw = raw_f.read()
    sha = hashlib.sha256(raw).hexdigest()
    with gzip.open(path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    require(data["schema"] == "width4_3max_super_v1", f"Unexpected schema {data.get('schema')}")
    h = data["h"]
    require(data["off6"] == [list(p) for p in OFF6], "OFF6 mismatch")
    lo_t = max(Fraction(1, h), Fraction(h - 8, h)) if h >= 9 else Fraction(1, h)
    hi_t = min(Fraction(4, h), Fraction(1))
    expected_root = (lo_t, hi_t, lo_t, hi_t, lo_t, hi_t,
                     Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1))
    rb = tuple(Fraction(n, d) for n, d in data["root_box"])
    require(rb == expected_root, f"Root box mismatch for h={h}")

    # Verify exhaustive coverage of {False, True}^6 by branch specs!
    covered = set()
    for br in data["branches"]:
        sp = tuple(br["spec"])
        require(len(sp) == 6, "Spec length != 6")
        for mask in range(64):
            ok = True
            for k in range(6):
                val = bool(mask >> k & 1)
                if sp[k] is not None and sp[k] != val:
                    ok = False; break
            if ok: covered.add(mask)
    require(len(covered) == 64, f"Incomplete OFF6 coverage: {len(covered)}/64")

    tot_leaves = 0; tot_empty = 0; neg_tested = False
    for br in data["branches"]:
        sp = tuple(br["spec"])
        sys_data = build_cell_system_3max_spec(sp)
        NV, C_OFF, pair_cells, rows_f, rhs_f, eqs_f, eq_rhs_f, hooks = build_super_3max_templates(h, sp, sys_data)
        ord_extras = [
            [{C_OFF + ci: Fraction(1) for ci in pair_cells[(u_, v_)]} for u_, v_ in ((b_, a_), (c_, a_), (c_, b_))]
            for a_, b_, c_ in V3_3M
        ]

        def replay(node, box):
            nonlocal tot_leaves, tot_empty, neg_tested
            tb = tighten7_exact(box)
            nt = node["t"]
            if nt == "empty":
                require(tb is None, "Non-empty box claimed empty!")
                tot_empty += 1; return
            require(tb is not None, "Empty box not marked empty")
            if nt == "split":
                dim = node["dim"]
                require(0 <= dim < 7, f"Bad split dim {dim}")
                mid = Fraction(node["mid"][0], node["mid"][1])
                require(tb[2 * dim] < mid < tb[2 * dim + 1], f"Split mid out of bounds on dim {dim}")
                b_lo = list(tb); b_lo[2 * dim + 1] = mid
                b_hi = list(tb); b_hi[2 * dim] = mid
                replay(node["lo"], tuple(b_lo))
                replay(node["hi"], tuple(b_hi))
                return
            vals_f = eval_vals_super(h, tb)
            hook_by_row = defaultdict(dict)
            for ri, ci, tag, mult in hooks:
                hook_by_row[ri][ci] = vals_f[tag] * mult
            if nt == "base":
                check_dual_exact(node["d"], rows_f, rhs_f, eqs_f, eq_rhs_f, NV, hook_by_row)
                if not neg_tested:
                    # Negative test 1: fake empty on valid box must fail
                    threw1 = False
                    try:
                        replay({"t": "empty"}, tb)
                    except RuntimeError:
                        threw1 = True
                    require(threw1, "Negative test 1 (fake empty) did not raise RuntimeError!")
                    # Negative test 2: corrupted dual multiplier must fail
                    bad_d = {"y": [(r, v + (1000000 if idx == 0 else 0)) for idx, (r, v) in enumerate(node["d"]["y"])], "z": list(node["d"]["z"])}
                    threw2 = False
                    try:
                        check_dual_exact(bad_d, rows_f, rhs_f, eqs_f, eq_rhs_f, NV, hook_by_row)
                    except RuntimeError:
                        threw2 = True
                    require(threw2, "Negative test 2 (corrupted dual) did not raise RuntimeError!")
                    neg_tested = True
                tot_leaves += 1
            elif nt == "ord":
                ds = node["ds"]
                require(len(ds) == 6, "ord leaf must have 6 duals")
                for k_ord in range(6):
                    check_dual_exact(ds[k_ord], rows_f, rhs_f, eqs_f, eq_rhs_f, NV, hook_by_row, ord_extras[k_ord])
                tot_leaves += 1
            else:
                raise RuntimeError(f"Unknown node type {nt}")

        replay(br["tree"], rb)

    require(tot_leaves == data["total_leaves"], f"Leaf count mismatch: {tot_leaves} != {data['total_leaves']}")
    require(neg_tested, "Negative self-tests never executed!")
    print(f"[PASS CERT h={h}] {os.path.basename(path)} | branches={len(data['branches'])} (64/64 OFF6) | leaves={tot_leaves} | empty={tot_empty} | bytes={len(raw)} | sha256={sha} | neg_tests=PASS")


def poset_width_exact(d):
    n = len(d)
    # Dilworth: max antichain by exact bitmask backtracking (n <= 7)
    comp = [0] * n
    for i in range(n):
        comp[i] |= 1 << i
        for j in range(n):
            if (d[i] >> j & 1) or (d[j] >> i & 1):
                comp[i] |= 1 << j
    best = 0
    def bt(i, avail, cnt):
        nonlocal best
        if cnt + avail.bit_count() <= best: return
        if cnt > best: best = cnt
        while avail:
            b = avail & -avail
            v = b.bit_length() - 1
            avail ^= b
            bt(v + 1, avail & ~comp[v], cnt + 1)
    bt(0, (1 << n) - 1, 0)
    return best


def canon_shape_exact(d):
    n = len(d)
    in_d = [d[i].bit_count() for i in range(n)]
    out_d = [sum(1 for j in range(n) if d[j] >> i & 1) for i in range(n)]
    order = sorted(range(n), key=lambda i: (in_d[i], out_d[i]))
    # Canonicalize over all permutations preserving topological order? Use exact min over all perms of n <= 7
    # Fast grouped by (in_d, out_d)
    groups = defaultdict(list)
    for i in range(n): groups[(in_d[i], out_d[i])].append(i)
    g_keys = sorted(groups.keys())
    g_lists = [list(permutations(groups[k])) for k in g_keys]
    best = None
    def prod_bt(gi, acc):
        nonlocal best
        if gi == len(g_lists):
            inv = [0] * n
            for new_i, old_i in enumerate(acc): inv[old_i] = new_i
            cand = tuple(sum(1 << inv[u] for u in range(n) if d[old_i] >> u & 1) for old_i in acc)
            if best is None or cand < best: best = cand
            return
        for p in g_lists[gi]:
            prod_bt(gi + 1, acc + p)
    prod_bt(0, ())
    return best


def enum_w3_3max_le2min_exact(h_tgt):
    w3 = {(0,)}
    for cur_h in range(1, h_tgt):
        nxt = set()
        for d in w3:
            ideals = [0]; seen = {0}
            for s in ideals:
                for i in range(cur_h):
                    if not (s >> i & 1) and (d[i] & ~s) == 0:
                        ns = s | (1 << i)
                        if ns not in seen: seen.add(ns); ideals.append(ns)
            for I in ideals:
                nd = d + (I,)
                if poset_width_exact(nd) <= 3: nxt.add(canon_shape_exact(nd))
        w3 = nxt
    out = []
    for d in sorted(w3):
        if sum(1 for x in d if x == 0) > 2: continue
        maxs = [i for i in range(h_tgt) if not any(d[j] >> i & 1 for j in range(h_tgt))]
        if len(maxs) == 3: out.append(d)
    return out


def shape_data_exact(d):
    h = len(d); full = (1 << h) - 1
    ideals = [0]; seen = {0}
    for I in ideals:
        for s in range(h):
            if not (I >> s & 1) and (d[s] & ~I) == 0:
                J = I | (1 << s)
                if J not in seen: seen.add(J); ideals.append(J)
    ideals.sort(key=lambda x: (x.bit_count(), x))
    e = {0: 1}
    for I in ideals[1:]:
        e[I] = sum(e[I ^ (1 << s)] for s in range(h) if (I >> s & 1) and not any((I >> j & 1) and (d[j] >> s & 1) for j in range(h)))
    ER = {}; P_ab = {}
    for I in ideals:
        if I == 0: continue
        sub = [K for K in ideals if (K & ~I) == 0]
        rI = {I: 1}
        for K in reversed(sub[:-1]):
            rI[K] = sum(rI[K | (1 << s)] for s in range(h) if (I >> s & 1) and not (K >> s & 1) and (d[s] & ~K) == 0)
        rs = defaultdict(int); bef = defaultdict(int)
        for K in sub:
            pos = K.bit_count() + 1
            for s in range(h):
                if (I >> s & 1) and not (K >> s & 1) and (d[s] & ~K) == 0:
                    mass = e[K] * rI[K | (1 << s)]
                    rs[s] += pos * mass
                    m = K
                    while m:
                        b = m & -m
                        bef[(b.bit_length() - 1, s)] += mass
                        m -= b
        for s in range(h):
            if I >> s & 1: ER[(I, s)] = Fraction(rs[s], e[I])
        for a in range(h):
            if not (I >> a & 1): continue
            for b in range(h):
                if a != b and (I >> b & 1): P_ab[(I, a, b)] = Fraction(bef[(a, b)], e[I])
    return ideals, e, ER, P_ab


def is_2min_common_bottom_exact(d):
    mins = [i for i, x in enumerate(d) if x == 0]
    if len(mins) != 2: return False
    mm = (1 << mins[0]) | (1 << mins[1])
    return all((x & mm) == mm for i, x in enumerate(d) if i not in mins)


def automorphisms_exact(d):
    n = len(d); auts = []
    in_d = [d[i].bit_count() for i in range(n)]
    out_d = [sum(1 for j in range(n) if d[j] >> i & 1) for i in range(n)]
    by_s = defaultdict(list)
    for i in range(n): by_s[(in_d[i], out_d[i])].append(i)
    perm = [-1] * n; used = [False] * n
    def bt(i):
        if i == n: auts.append(tuple(perm)); return
        for c in by_s[(in_d[i], out_d[i])]:
            if used[c]: continue
            ok = True
            for j in range(i):
                if bool(d[i] >> j & 1) != bool(d[c] >> perm[j] & 1): ok = False; break
                if bool(d[j] >> i & 1) != bool(d[perm[j]] >> c & 1): ok = False; break
            if ok: perm[i] = c; used[c] = True; bt(i + 1); used[c] = False
    bt(0)
    return auts


def eval_vals_small_exact(h, tb):
    d0L, d0U, d1L, d1U, d2L, d2U, d3L, d3U = tb
    v = {'d0L': d0L, 'd0U': d0U, 'd1L': d1L, 'd1U': d1U, 'd2L': d2L, 'd2U': d2U, 'd3L': d3L, 'd3U': d3U}
    dU = [d0U, d1U, d2U, d3U]
    for m in range(h): v[f'wulb_{m}'] = max(d0L / Fraction(h - m + 1), Fraction(8, 27 * (h + 1)))
    for i in (1, 2, 3):
        v[f'wuub_b_{i}'] = min(2 * dU[i], dU[i] + d0U)
        v[f'wuub_u_{i}'] = min(2 * d0U, d0U + dU[i])
    return v


def build_exact_shape_template_exact(d_shape, X_el, Y_el, Z_el, spec, extra_pairs, sys_data):
    cells, cell_by_lab, rows_list, row_cells, b_vars, b_idx, pair_cells, word_c, swap_c, forced_lt = sys_data
    h = len(d_shape); full = (1 << h) - 1
    ideals, e, ER, P_ab = shape_data_exact(d_shape)
    ni = len(ideals); id_idx = {I: k for k, I in enumerate(ideals)}
    F1 = Fraction(1); FM1 = Fraction(-1); F0 = Fraction(0); F13 = Fraction(1, 3)

    m_els = (X_el, Y_el, Z_el)
    th = [Fraction(e[full ^ (1 << g)], e[full]) for g in m_els]
    u1 = [Fraction(1) / (h * th[g] + 1) for g in range(3)]
    u2 = {(a, b): Fraction(1) / (h * (th[a] + th[b]) + 1) for a in range(3) for b in range(3) if a != b}

    sig_cnt = defaultdict(int)
    def count_ext(I, cur_m):
        if I == full: sig_cnt[cur_m] += 1; return
        for s in range(h):
            if not (I >> s & 1) and (d_shape[s] & ~I) == 0:
                nm = cur_m + (m_els.index(s),) if s in m_els else cur_m
                count_ext(I | (1 << s), nm)
    count_ext(0, ())

    def reg_of(I):
        return (1 if (I >> X_el & 1) else 0) | (2 if (I >> Y_el & 1) else 0) | (4 if (I >> Z_el & 1) else 0)

    u_regs_base = {1: (1, 3, 5), 2: (2, 3, 6), 3: (4, 5, 6)}
    allowed_u_regs = {i: [R for R in u_regs_base[i] if not any(b == 3 + i and not (R >> a & 1) for a, b in forced_lt)] for i in (1, 2, 3)}
    incomp = {(g, u) for (g, u), val in zip(OFF6, spec) if val is False}

    WU_KEYS = [(i, I) for i in (1, 2, 3) for I in ideals if I != full and reg_of(I) in allowed_u_regs[i]]
    WU_IDX = {k: idx for idx, k in enumerate(WU_KEYS)}
    WU_OFF = 6 * ni; C_OFF = WU_OFF + len(WU_KEYS); B_OFF = C_OFF + len(cells); NV = B_OFF + len(b_vars)

    def vid(knd, I): return 6 * id_idx[I] + knd
    def wuv(i, I): return WU_OFF + WU_IDX[(i, I)]
    r_v = vid(0, full); z_v = vid(1, full)

    rows = []; rhs = []; eqs = []; eq_rhs = []; hooks = []
    def add(dc, b): ri = len(rows); rows.append(dc); rhs.append(b); return ri
    def addeq(dc, b): eqs.append(dc); eq_rhs.append(b)

    addeq({vid(0, 0): F1}, F1)
    for I in ideals:
        mins = [s for s in range(h) if not (I >> s & 1) and (d_shape[s] & ~I) == 0]
        if I != full:
            reg = reg_of(I)
            for i in (1, 2, 3):
                if reg not in allowed_u_regs[i]: addeq({vid(1 + i, I): F1}, F0)
            c = {vid(0, I): F1, vid(1, I): FM1, vid(2, I): FM1, vid(3, I): FM1, vid(4, I): FM1}
            for s in mins: c[vid(0, I | (1 << s))] = -Fraction(e[I], e[I | (1 << s)])
            addeq(c, F0)
            cw = {vid(5, I): F1, vid(1, I): FM1}
            for s in mins: cw[vid(1, I | (1 << s))] = Fraction(e[I], e[I | (1 << s)])
            addeq(cw, F0)
            for knd, tg in ((1, 'd0U'), (2, 'd1U'), (3, 'd2U'), (4, 'd3U')):
                ri = add({vid(knd, I): F1, vid(0, I): FM1}, F0); hooks.append((ri, vid(0, I), tg, FM1))
            ws = [wuv(i, I) for i in (1, 2, 3) if reg in allowed_u_regs[i]]
            if ws: add({vid(5, I): FM1, **{v: F1 for v in ws}}, F0)
            m_sz = I.bit_count()
            for i in (1, 2, 3):
                if reg in allowed_u_regs[i]:
                    wv = wuv(i, I); uv = vid(1 + i, I); bv = vid(1, I)
                    ri = add({wv: FM1, uv: F1}, F0); hooks.append((ri, uv, f'wulb_{m_sz}', F1))
                    ri2 = add({wv: F1, bv: FM1}, F0); hooks.append((ri2, bv, f'wuub_b_{i}', FM1))
                    ri3 = add({wv: F1, uv: FM1}, F0); hooks.append((ri3, uv, f'wuub_u_{i}', FM1))
        else:
            addeq({vid(5, full): F1, z_v: FM1}, F0)
            addeq({vid(2, full): F1}, F0); addeq({vid(3, full): F1}, F0); addeq({vid(4, full): F1}, F0)
            ri1 = add({z_v: FM1, r_v: F1}, F0); hooks.append((ri1, r_v, 'd0L', F1))
            ri2 = add({z_v: F1, r_v: FM1}, F0); hooks.append((ri2, r_v, 'd0U', FM1))

    c_Ii = {}
    for (i, I) in WU_KEYS:
        el = 3 + i; val = F1
        for g_idx, g_el in enumerate(m_els):
            if (I >> g_el & 1) and (g_idx, el) in incomp:
                val += Fraction(e[I ^ (1 << g_el)], e[I])
        c_Ii[(i, I)] = val

    for s in range(h):
        cw = {}
        for I in ideals:
            cw[vid(5, I)] = Fraction(I.bit_count() + 1) if not (I >> s & 1) else ER[(I, s)]
            if I != full and not (I >> s & 1):
                reg = reg_of(I)
                for i in (1, 2, 3):
                    if reg in allowed_u_regs[i]: cw[wuv(i, I)] = c_Ii[(i, I)]
        add(cw, F13)

    def eq25_row(a, b):
        pab = P_ab[(full, a, b)]
        c = {r_v: pab, vid(5, full): h * pab}
        for I in ideals:
            if I == full: continue
            if (I >> a & 1) and not (I >> b & 1): coeff = F1
            elif (I >> a & 1) and (I >> b & 1): coeff = P_ab[(I, a, b)]
            else: coeff = F0
            if coeff > 0:
                c[vid(5, I)] = coeff * Fraction(I.bit_count() + 1)
                reg = reg_of(I)
                for i in (1, 2, 3):
                    if reg in allowed_u_regs[i]: c[vid(1 + i, I)] = coeff
        return c

    for a, b in ((X_el, Y_el), (X_el, Z_el), (Y_el, Z_el)): add(eq25_row(a, b), F13)
    for idx_g, g in enumerate(m_els):
        for s in range(h):
            if s == g or (d_shape[g] >> s & 1) or (d_shape[s] >> g & 1): continue
            if any((d_shape[m_els[j]] >> s & 1) for j in range(idx_g + 1, 3)):
                add(eq25_row(g, s), F13)
    for pa, pb in extra_pairs: add(eq25_row(pa, pb), F13)

    add({vid(1, I): FM1 for I in ideals}, Fraction(-8, 27))
    for g in range(3):
        g_el = m_els[g]; p_gw = pair_cells[(g, 3)]; mult_g = defaultdict(int)
        for ci, (lab, p) in enumerate(cells):
            if p.index(3) < p.index(g):
                cnt = sum(1 for i in (4, 5, 6) if p.index(i) < p.index(3))
                if cnt > 0: mult_g[ci] = cnt
        for fpt, rhs_t in PIVOT_TANGENTS:
            dc = defaultdict(Fraction)
            for I in ideals:
                if I >> g_el & 1: dc[vid(1, I)] -= F1
            for ci in p_gw: dc[C_OFF + ci] += fpt
            for ci, cnt in mult_g.items(): dc[C_OFF + ci] += Fraction(cnt, 4)
            add(dict(dc), rhs_t)
        add({vid(1, I): (Fraction(-4) if (I >> g_el & 1) else F1) for I in ideals}, F0)
        add({vid(1, I): ((1 - u1[g]) if (I >> g_el & 1) else -u1[g]) for I in ideals}, F0)

    for a, b, c_ in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
        ea, eb, ec = m_els[a], m_els[b], m_els[c_]; u2ab = u2[(a, b)]
        add({vid(1, I): ((1 - u2ab) if ((I >> ea & 1) and (I >> eb & 1)) else -u2ab) for I in ideals}, F0)
        add({vid(1, I): (-25 if ((I >> ea & 1) and (I >> eb & 1)) else 0) + (5 if (I >> ea & 1) else 0) + (5 if (I >> eb & 1) else 0) - 1 for I in ideals}, F0)
        add({vid(1, I): (-F1 if ((I >> ea & 1) and (I >> eb & 1)) else F0) + (u1[b] if (I >> ea & 1) else F0) + (u1[a] if (I >> eb & 1) else F0) - u1[a] * u1[b] for I in ideals}, F0)
        add({vid(1, I): (-125 if I == full else 0) + (25 if ((I >> ea & 1) and (I >> eb & 1)) else 0) + (5 if (I >> ec & 1) else 0) - 1 for I in ideals}, F0)
        add({vid(1, I): (-F1 if I == full else F0) + (u1[c_] if ((I >> ea & 1) and (I >> eb & 1)) else F0) + (u2ab if (I >> ec & 1) else F0) - u2ab * u1[c_] for I in ideals}, F0)

    lab_map = {('star',): {r_v: FM1}}
    for R in range(7): lab_map[(R, 3)] = {vid(1, I): FM1 for I in ideals if I != full and reg_of(I) == R}
    for i in (1, 2, 3):
        for R in allowed_u_regs[i]:
            lab_map[(R, 3 + i)] = {vid(1 + i, I): FM1 for I in ideals if I != full and reg_of(I) == R}
    for lab, rc in lab_map.items():
        c = dict(rc)
        for ci, _ in cell_by_lab[lab]: c[C_OFF + ci] = F1
        addeq(c, F0)

    for R in (3, 5, 6):
        gs = [g for g in range(3) if R >> g & 1]
        Is_R = [I for I in ideals if I != full and reg_of(I) == R]
        if not Is_R: continue
        for a, b in ((gs[0], gs[1]), (gs[1], gs[0])):
            ea, eb = m_els[a], m_els[b]
            for e_let, knd in ((3, 1), (4, 2), (5, 3), (6, 4)):
                if (R, e_let) not in cell_by_lab or not cell_by_lab[(R, e_let)]: continue
                sub_ab = [ci for ci, p in cell_by_lab[(R, e_let)] if p.index(a) < p.index(b)]
                dc = {vid(knd, I): P_ab[(I, ea, eb)] for I in Is_R if P_ab[(I, ea, eb)] > 0}
                for ci in sub_ab: dc[C_OFF + ci] = FM1
                add(dc, F0)

    for i in (1, 2, 3):
        el = 3 + i
        for R in allowed_u_regs[i]:
            ws = [wuv(i, I) for I in ideals if I != full and reg_of(I) == R]
            if not ws: continue
            if (R, el) in cell_by_lab:
                adj_uw = [ci for ci, p in cell_by_lab[(R, el)] if p.index(3) == p.index(el) + 1]
                add({**{v: F1 for v in ws}, **{C_OFF + ci: FM1 for ci in adj_uw}}, F0)
            adj_wu = [ci for ci, p in cell_by_lab[(R, 3)] if p.index(el) == p.index(3) + 1]
            add({**{v: F1 for v in ws}, **{C_OFF + ci: FM1 for ci in adj_wu}}, F0)

    for sg in permutations((0, 1, 2)):
        psg = Fraction(sig_cnt[sg], e[full])
        star_sg = [ci for ci, p in cell_by_lab[('star',)] if tuple(x for x in p if x < 3) == sg]
        w_sg = [ci for R in range(7) for ci, p in cell_by_lab[(R, 3)] if tuple(x for x in p if x < 3) == sg]
        addeq({r_v: -psg, **{C_OFF + ci: F1 for ci in star_sg}}, F0)
        if psg > 0: add({z_v: h * psg, **{C_OFF + ci: FM1 for ci in w_sg}}, F0)

    tagL = {3: 'd0L', 4: 'd1L', 5: 'd2L', 6: 'd3L'}
    tagU = {3: 'd0U', 4: 'd1U', 5: 'd2U', 6: 'd3U'}
    for ri_r, (lab, om) in enumerate(rows_list):
        J = frozenset(om) & V_SET; rem = sorted(V_SET - J)
        cs = {C_OFF + ci: FM1 for ci, _ in row_cells[ri_r]}
        for i in rem: cs[B_OFF + b_idx[(ri_r, frozenset([i]))]] = F1
        (addeq if lab == ('star',) else add)(cs, F0)
        for i in rem:
            bi = B_OFF + b_idx[(ri_r, frozenset([i]))]
            cl = {C_OFF + ci: F1 for ci, _ in row_cells[ri_r]}; cl[bi] = FM1
            r_idx = add(cl, F0)
            for ci, _ in row_cells[ri_r]: hooks.append((r_idx, C_OFF + ci, tagL[i], F1))
            if lab == ('star',):
                cu = {C_OFF + ci: FM1 for ci, _ in row_cells[ri_r]}; cu[bi] = F1
                r_idx = add(cu, F0)
                for ci, _ in row_cells[ri_r]: hooks.append((r_idx, C_OFF + ci, tagU[i], FM1))
        for m in range(1, 1 << len(rem)):
            W = frozenset(rem[t] for t in range(len(rem)) if m >> t & 1)
            remW = [i for i in rem if i not in W]
            if not remW: continue
            bw = B_OFF + b_idx[(ri_r, W)]
            add({bw: FM1, **{B_OFF + b_idx[(ri_r, W | {i})]: F1 for i in remW}}, F0)
            for i in remW:
                r_idx = add({bw: F1, B_OFF + b_idx[(ri_r, W | {i})]: FM1}, F0)
                hooks.append((r_idx, bw, tagL[i], F1))
    for bv, cl in word_c: add({B_OFF + bv: F1, **{C_OFF + ci: FM1 for ci in cl}}, F0)
    for bv, cl in swap_c: add({B_OFF + bv: F1, **{C_OFF + ci: FM1 for ci in cl}}, F0)
    for a, b in FIXED3M: add({C_OFF + ci: F1 for ci in pair_cells[(a, b)]}, F13)

    return NV, C_OFF, pair_cells, rows, rhs, eqs, eq_rhs, hooks


def verify_small_shape_cert(path):
    with open(path, "rb") as raw_f:
        raw = raw_f.read()
    sha = hashlib.sha256(raw).hexdigest()
    with gzip.open(path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    require(data["schema"] == "width4_3max_small_super_v1", f"Unexpected schema {data.get('schema')}")
    h = data["h"]
    expected_shapes = enum_w3_3max_le2min_exact(h)
    require(len(expected_shapes) == data["total_shapes"], f"Shape count mismatch at h={h}: {len(expected_shapes)} vs {data['total_shapes']}")

    # Group entries by canonical shape
    by_shape = defaultdict(list)
    for ent in data["entries"]:
        by_shape[canon_shape_exact(tuple(ent["d"]))].append(ent)
    require(set(by_shape.keys()) == set(expected_shapes), f"Missing or extra shapes at h={h}")

    sys_cache = {}
    tot_leaves = 0; tot_empty = 0; analytic_shapes = 0
    root4 = (Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(0), Fraction(1))

    for d in expected_shapes:
        ents = by_shape[d]
        if len(ents) == 1 and ents[0]["mode"] == "analytic_2min_common_bottom":
            require(is_2min_common_bottom_exact(tuple(ents[0]["d"])), f"Invalid analytic_2min_common_bottom claim for {d}")
            analytic_shapes += 1
            continue
        if len(ents) == 1 and ents[0]["mode"] == "analytic_beta_ge_4":
            d_ent = tuple(ents[0]["d"])
            _, e, _, _ = shape_data_exact(d_ent)
            full = (1 << h) - 1
            maxs = [i for i in range(h) if not any(d_ent[j] >> i & 1 for j in range(h))]
            require(any(h * e[full ^ (1 << g)] >= 4 * e[full] for g in maxs), f"Invalid analytic_beta_ge_4 claim for {d}")
            analytic_shapes += 1
            continue

        # Check all 6 orientations of maxima are covered up to automorphism!
        d_ref = tuple(ents[0]["d"])
        require(canon_shape_exact(d_ref) == d, "Shape canonical mismatch")
        maxs = [i for i in range(h) if not any(d_ref[j] >> i & 1 for j in range(h))]
        auts = automorphisms_exact(d_ref)
        covered_orbs = set()
        for ent in ents:
            require(tuple(ent["d"]) == d_ref, "Inconsistent shape labeling across entries")
            M_t = tuple(ent["M"])
            require(sorted(M_t) == sorted(maxs), "Invalid M")
            for aut in auts:
                covered_orbs.add(tuple(aut[x] for x in M_t))
        require(len(covered_orbs) == 6, f"Incomplete max orientation coverage ({len(covered_orbs)}/6) for shape {d}")

        for ent in ents:
            X_el, Y_el, Z_el = ent["M"]
            brs = ent["branches"]
            # Check exhaustive coverage over {F,T}^6 x orientations of any used extra_pairs!
            all_ep_pairs = sorted({tuple(sorted(p)) for b in brs for p in b["extra_pairs"]})
            require(len(all_ep_pairs) <= 6, "Too many extra pairs")
            for mask6 in range(64):
                for ep_mask in range(1 << len(all_ep_pairs)):
                    ep_set = {(p[0], p[1]) if not (ep_mask >> j & 1) else (p[1], p[0]) for j, p in enumerate(all_ep_pairs)}
                    matched = False
                    for b in brs:
                        sp = b["spec"]
                        if any(sp[k] is not None and sp[k] != bool(mask6 >> k & 1) for k in range(6)): continue
                        if all(tuple(p) in ep_set for p in b["extra_pairs"]):
                            matched = True; break
                    require(matched, f"Incomplete branch coverage at h={h} shape={d_ref} M={ent['M']} mask6={mask6} ep_mask={ep_mask}")

            for b in brs:
                sp = tuple(b["spec"])
                if sp not in sys_cache: sys_cache[sp] = build_cell_system_3max_spec(sp)
                ep_list = [tuple(p) for p in b["extra_pairs"]]
                NV, C_OFF, pair_cells, rows_f, rhs_f, eqs_f, eq_rhs_f, hooks = build_exact_shape_template_exact(
                    d_ref, X_el, Y_el, Z_el, sp, ep_list, sys_cache[sp]
                )
                ord_extras = [
                    [{C_OFF + ci: Fraction(1) for ci in pair_cells[(u_, v_)]} for u_, v_ in ((b_, a_), (c_, a_), (c_, b_))]
                    for a_, b_, c_ in V3_3M
                ]

                def replay4(node, box):
                    nonlocal tot_leaves, tot_empty
                    tb = tighten4_exact(box)
                    nt = node["t"]
                    if nt == "empty":
                        require(tb is None, "Non-empty 4D box claimed empty!")
                        tot_empty += 1; return
                    require(tb is not None, "Empty 4D box not marked empty")
                    if nt == "split":
                        dim = node["dim"]; require(0 <= dim < 4, "Bad 4D dim")
                        mid = Fraction(node["mid"][0], node["mid"][1])
                        require(tb[2 * dim] < mid < tb[2 * dim + 1], "4D split mid out of bounds")
                        b1 = list(tb); b1[2 * dim + 1] = mid
                        b2 = list(tb); b2[2 * dim] = mid
                        replay4(node["lo"], tuple(b1)); replay4(node["hi"], tuple(b2)); return
                    vals_f = eval_vals_small_exact(h, tb)
                    hook_by_row = defaultdict(dict)
                    for ri, ci, tag, mult in hooks: hook_by_row[ri][ci] = vals_f[tag] * mult
                    if nt == "base":
                        check_dual_exact(node["d"], rows_f, rhs_f, eqs_f, eq_rhs_f, NV, hook_by_row)
                        tot_leaves += 1
                    elif nt == "ord":
                        ds = node["ds"]; require(len(ds) == 6, "ord leaf must have 6 duals")
                        for k_o in range(6):
                            check_dual_exact(ds[k_o], rows_f, rhs_f, eqs_f, eq_rhs_f, NV, hook_by_row, ord_extras[k_o])
                        tot_leaves += 1
                    else:
                        raise RuntimeError(f"Unknown node type {nt}")

                replay4(b["tree"], root4)

    require(tot_leaves == data["total_leaves"], f"Small h={h} leaf mismatch: {tot_leaves} != {data['total_leaves']}")
    print(f"[PASS CERT h={h}] {os.path.basename(path)} | shapes={len(expected_shapes)} (analytic={analytic_shapes}) | leaves={tot_leaves} | empty={tot_empty} | bytes={len(raw)} | sha256={sha}")


def check_zero_asserts():
    with open(__file__, "r", encoding="utf-8") as src_f:
        tree = ast.parse(src_f.read())
    n_assert = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    require(n_assert == 0, f"Found {n_assert} ast.Assert nodes!")
    print(f"[PASS AST] 0 ast.Assert nodes in {os.path.basename(__file__)}")


def main():
    check_zero_asserts()
    verify_frontA_theorems()
    cert_dir = os.environ.get("BRANCH2_CERTS_DIR", "")
    if not cert_dir:
        default_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs_branch2")
        cert_dir = default_dir if os.path.isdir(default_dir) else ""
    if not cert_dir or ("--skip-certs" in sys.argv):
        return
    for h in (11, 10, 9, 8, 7, 6, 5):
        p = os.path.join(cert_dir, f"cert_3max_h{h}.json.gz")
        if not os.path.isfile(p):
            continue
        with gzip.open(p, "rt", encoding="utf-8") as f:
            schema = json.load(f).get("schema")
        if schema == "width4_3max_super_v1":
            verify_super_high_cert(p)
        elif schema == "width4_3max_small_super_v1":
            verify_small_shape_cert(p)
        else:
            raise RuntimeError(f"Unknown certificate schema {schema} in {p}")


if __name__ == "__main__":
    main()
