"""Standalone pure-stdlib exact-rational verifier for the complete elimination of
head-only singleton three-rival roots `1/0,0,1,1,1` (m=3, W_bot={w}, I_w={u1,u2,u3})
whose earliest majority head u1 has a unique minimal private nonhead z (k=1),
for ARBITRARY shared successors.

Zero floats, zero `assert` statements; runs byte-identically under
`python3 -W error -I -B` and `python3 -W error -O -I -B`.
"""

import gzip
import json
import os
import sys
from fractions import Fraction

F = Fraction


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# Exact rational linear maps in w = [a0, a1, a2, B12, B13, B23, C6], sum(w) = 1:
P_Q = (
    (F(1), F(0), F(0), F(1, 2), F(1, 2), F(0), F(1, 3)),
    (F(0), F(1), F(0), F(1, 2), F(0), F(1, 2), F(1, 3)),
    (F(0), F(0), F(1), F(0), F(1, 2), F(1, 2), F(1, 3)),
)
T_Q = {
    (0, 1): (F(0), F(0), F(0), F(1, 2), F(0), F(0), F(1, 6)),
    (0, 2): (F(0), F(0), F(0), F(0), F(1, 2), F(0), F(1, 6)),
    (1, 2): (F(0), F(0), F(0), F(0), F(0), F(1, 2), F(1, 6)),
    (1, 0): (F(0), F(0), F(0), F(1, 2), F(0), F(0), F(1, 6)),
    (2, 0): (F(0), F(0), F(0), F(0), F(1, 2), F(0), F(1, 6)),
    (2, 1): (F(0), F(0), F(0), F(0), F(0), F(1, 2), F(1, 6)),
}
C_Q = (F(0), F(0), F(0), F(0), F(0), F(0), F(1, 6))
E_Q = tuple(tuple(F(1 if i == j else 0) for j in range(7)) for i in range(7))


def q_iv(vec, lo, hi):
    l = sum(c * (lo[i] if c >= 0 else hi[i]) for i, c in enumerate(vec))
    h = sum(c * (hi[i] if c >= 0 else lo[i]) for i, c in enumerate(vec))
    return l, h


def q_add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def q_sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def q_sc(k, u):
    return tuple(k * a for a in u)


def q_mc_lo(u, v, lo, hi):
    ul, uh = q_iv(u, lo, hi)
    vl, vh = q_iv(v, lo, hi)
    return (
        (q_add(q_sc(ul, v), q_sc(vl, u)), -ul * vl),
        (q_add(q_sc(uh, v), q_sc(vh, u)), -uh * vh),
    )


def q_mc_hi(u, v, lo, hi):
    ul, uh = q_iv(u, lo, hi)
    vl, vh = q_iv(v, lo, hi)
    return (
        (q_add(q_sc(uh, v), q_sc(vl, u)), -uh * vl),
        (q_add(q_sc(ul, v), q_sc(vh, u)), -ul * vh),
    )


def check_analytic_p0_bound():
    """Verify the 3-line algebraic proof that p0 < 4/5:
    Adding t_01 >= p0*p1 and t_02 >= p0*p2 gives
        ((1 - p0)/2)*(B12 + B13) >= p0*(a1 + a2 + B23) + ((2*p0 - 1)/3)*C6.
    Strict w<u1 gives B12 + B13 < 6*(a1 + a2) + 8*B23 - 2*C6.
    For p0 >= 4/5, (1 - p0)/2 <= 1/10, while 6/10 < 4/5, 8/10 <= 4/5, -2/10 < (2*4/5 - 1)/3.
    Check exact polynomial identity on the 7 coordinates!
    """
    # Identity: (t01 - p0*p1) + (t02 - p0*p2)
    # = ((1-p0)/2)*(B12 + B13) - p0*(a1 + a2 + B23) - ((2*p0 - 1)/3)*C6.
    # Verify this identity symbolically at p0 = 4/5 and p0 = 9/10 (linear in p0, so 2 points suffice!):
    for p0_val in (F(4, 5), F(9, 10)):
        lhs = q_add(
            q_sub(T_Q[(0, 1)], q_sc(p0_val, P_Q[1])),
            q_sub(T_Q[(0, 2)], q_sc(p0_val, P_Q[2])),
        )
        rhs = (
            F(0),
            -p0_val,
            -p0_val,
            (1 - p0_val) / 2,
            (1 - p0_val) / 2,
            -p0_val,
            -(2 * p0_val - 1) / 3,
        )
        require(lhs == rhs, "p0 identity mismatch at " + str(p0_val))
        # Now add ((1 - p0_val)/2) * (w<u1: 6a1+6a2-B12-B13+8B23-2C6 > 0):
        wu1 = (F(0), F(6), F(6), F(-1), F(-1), F(8), F(-2))
        comb = q_add(lhs, q_sc((1 - p0_val) / 2, wu1))
        # Every coordinate must be <= 0, and C6 coordinate strictly < 0 (since C6 = 6c > 0):
        require(all(x <= 0 for x in comb), "p0 bound coeff positive")
        require(comb[6] < 0, "p0 bound C6 coeff not strictly negative")


def build_exact_rows(lo, hi, b2, b3):
    ineqs = []

    def add_ge(vec, c_const):
        ineqs.append((vec, c_const))

    add_ge(q_sc(F(-1), P_Q[0]), F(4, 5))
    add_ge((F(0), F(6), F(6), F(-1), F(-1), F(8), F(-2)), F(0))
    add_ge((F(6), F(0), F(6), F(-1), F(8), F(-1), F(-2)), F(0))
    add_ge((F(6), F(6), F(0), F(8), F(-1), F(-1), F(-2)), F(0))
    add_ge((F(48), F(48), F(48), F(-5), F(-5), F(-5), F(-58)), F(0))
    add_ge((F(6), F(6), F(6), F(0), F(0), F(0), F(-5)), F(0))

    for a, b in q_mc_lo(E_Q[2], P_Q[1], lo, hi):
        add_ge(q_sub((F(6), F(-6), F(0), F(0), F(0), F(-12), F(-5)), q_sc(F(12), a)), -12 * b)
        add_ge(q_sub((F(6), F(-12), F(6), F(-4), F(8), F(-16), F(-5)), q_sc(F(18), a)), -18 * b)
    for a, b in q_mc_lo(E_Q[1], P_Q[2], lo, hi):
        add_ge(q_sub((F(6), F(6), F(-12), F(8), F(-4), F(-16), F(-5)), q_sc(F(18), a)), -18 * b)
    for a, b in q_mc_lo(E_Q[0], P_Q[2], lo, hi):
        add_ge(q_sub((F(6), F(6), F(-12), F(8), F(-16), F(-4), F(-5)), q_sc(F(18), a)), -18 * b)

    for i, j in ((0, 1), (0, 2), (1, 2)):
        h = 3 - i - j
        for a, b in q_mc_lo(P_Q[i], P_Q[j], lo, hi):
            add_ge(q_sub(T_Q[(i, j)], a), -b)
        for a, b in q_mc_lo(T_Q[(i, j)], P_Q[h], lo, hi):
            add_ge(q_sub(C_Q, a), -b)

    for i in range(3):
        j, h = [v for v in range(3) if v != i]
        for a1, b1 in q_mc_hi(C_Q, P_Q[i], lo, hi):
            for a2, b2c in q_mc_lo(T_Q[(i, j)], T_Q[(i, h)], lo, hi):
                add_ge(q_sub(a1, a2), b1 - b2c)

    p0l, p0h = q_iv(P_Q[0], lo, hi)
    xl = min(F(1), lo[0] / p0h) if p0h > 0 else F(0)
    xh = min(F(1), hi[0] / p0l) if p0l > 0 else F(1)
    mt = min(xl * (1 - xl), xh * (1 - xh))

    for br, j, h, b_idx in ((b2, 1, 2, 4), (b3, 2, 1, 3)):
        if br == "after":
            vec = (
                (F(3), F(-6), F(3), F(-8), F(4), F(-8), F(-10))
                if j == 1
                else (F(3), F(3), F(-6), F(4), F(-8), F(-8), F(-10))
            )
            for a, b in q_mc_lo(E_Q[h], P_Q[j], lo, hi):
                add_ge(q_sub(vec, q_sc(F(9), a)), -9 * b)
        else:
            b0h = q_sc(F(1, 2), E_Q[b_idx])
            base = q_sub(
                (F(-6), F(3), F(3), F(4), F(4), F(4), F(5)),
                q_sc(F(24), q_add(q_sc(xl, b0h), q_sc(mt, T_Q[(0, h)]))),
            )
            for a, b in q_mc_lo(E_Q[h], E_Q[0], lo, hi):
                add_ge(q_sub(base, q_sc(F(9), a)), -9 * b)
    return ineqs


def verify_leaf(lo, hi, b2, b3, cert):
    ineqs = build_exact_rows(lo, hi, b2, b3)
    m = len(ineqs)
    s_q = F(cert["s"][0], cert["s"][1])
    r = [s_q] * 7
    const_sum = -s_q
    for entry in cert["y"]:
        k, num, den = entry
        require(isinstance(k, int) and 0 <= k < m, "bad row index")
        require(isinstance(num, int) and isinstance(den, int) and num > 0 and den > 0, "nonpositive multiplier")
        yk = F(num, den)
        vec, ck = ineqs[k]
        for i in range(7):
            r[i] += yk * vec[i]
        const_sum += yk * ck
    ub = const_sum + sum(r[i] * (hi[i] if r[i] >= 0 else lo[i]) for i in range(7))
    require(ub < 0, "Farkas leaf failed: upper bound " + str(ub))
    return ub


def verify_node(node, lo, hi, b2, b3):
    if node["leaf"]:
        verify_leaf(lo, hi, b2, b3, node["cert"])
        return 1
    idx = node["split"]
    mid = F(node["mid"][0], node["mid"][1])
    require(isinstance(idx, int) and 0 <= idx < 7, "bad split index")
    require(lo[idx] < mid < hi[idx], "bad split midpoint")
    lo1, hi1 = list(lo), list(hi)
    hi1[idx] = mid
    lo2, hi2 = list(lo), list(hi)
    lo2[idx] = mid
    return verify_node(node["left"], lo1, hi1, b2, b3) + verify_node(node["right"], lo2, hi2, b2, b3)


def negative_test(data):
    """Corrupt one leaf certificate and confirm verifier rejects it."""
    tr = data["branches"]["after_after"]
    # Walk to leftmost leaf:
    lo, hi = [F(0)] * 7, [F(1)] * 7
    cur = tr
    while not cur["leaf"]:
        idx = cur["split"]
        hi[idx] = F(cur["mid"][0], cur["mid"][1])
        cur = cur["left"]
    bad = {"s": [0, 1], "y": []}
    try:
        verify_leaf(lo, hi, "after", "after", bad)
    except RuntimeError:
        return True
    raise RuntimeError("negative test failed to reject empty Farkas ray")


def main():
    check_analytic_p0_bound()
    here = os.path.dirname(os.path.abspath(__file__))
    gz_path = os.path.join(here, "certs_delayone", "cert_m3_k1.json.gz")
    raw_path = os.path.join(here, "cert_m3_k1.json")
    if os.path.isfile(gz_path):
        with gzip.open(gz_path, "rt", encoding="utf-8") as f:
            data = json.load(f)
    else:
        with open(raw_path, "r", encoding="utf-8") as f:
            data = json.load(f)
    total = 0
    for b2 in ("before", "after"):
        for b3 in ("before", "after"):
            key = b2 + "_" + b3
            require(key in data["branches"], "missing branch " + key)
            leaves = verify_node(data["branches"][key], [F(0)] * 7, [F(1)] * 7, b2, b3)
            print("Verified branch", key, "exact Farkas leaves:", leaves)
            total += leaves
    require(total == data["total_leaves"], "leaf count mismatch")
    require(negative_test(data), "negative test failed")
    print("ALL 4 BRANCHES VERIFIED EXACTLY IN Q! Total leaves:", total, "neg_test=PASS")


if __name__ == "__main__":
    main()
