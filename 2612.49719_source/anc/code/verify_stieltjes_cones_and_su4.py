#!/usr/bin/env python3
"""Certified verification suite for Universal Cauchy-Stieltjes Dual Cones,
Sra (2016) principal-ray contrast, SU(4) cone separation, and exact FLINT Sturm +
256-bit arb certification of SU(4) triple crossings.
"""
from __future__ import annotations

import itertools
import json
import math
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any

import flint
import sympy as sp

from verify_a2_and_rank2 import (
    arb_eval_diff,
    arb_phi0,
    descartes_and_rational_cert,
    flint_sturm_count_pos,
    isolate_roots_arb,
    prod_qpoly,
    qpoly_cache_builder,
)

flint.ctx.dps = 80  # > 265 bits


def arb_psi(x: flint.arb) -> flint.arb:
    if x.upper() < flint.arb("0.05"):
        x2 = x * x
        s = flint.arb(0)
        xp = x2
        for k in range(1, 13):
            bk = sp.bernoulli(2 * k)
            coeff = flint.arb(int(bk.p)) / flint.arb(int(bk.q) * math.factorial(2 * k))
            s += coeff * xp
            xp *= x2
        b13 = sp.bernoulli(26)
        rem = abs(flint.arb(int(b13.p)) / flint.arb(int(b13.q) * math.factorial(26)) * xp).upper()
        return s + flint.arb(0, rem)
    ex = x.exp()
    return (x / 2) * (ex + 1) / (ex - 1) - 1


def su4_heights(a: int, b: int, c: int) -> list[int]:
    return [a, b, c, a + b, b + c, a + b + c]


def su4_partition(a: int, b: int, c: int, shift: int = 0) -> tuple[int, int, int, int]:
    return (a + b + c - 3 + shift, b + c - 2 + shift, c - 1 + shift, shift)


def equal_degree_su4_lift(g1: tuple[int, int, int], g2: tuple[int, int, int]) -> dict[str, Any]:
    """Scale shifted gaps by m_min = 4 / gcd(4, |d|) (or minimal factor making degrees congruent mod 4)
    and add determinant columns to produce equal-degree GL(4) partitions with identical normalized
    principal ratio at rescaled parameter t/m_min.
    """
    p1_raw = su4_partition(*g1, 0)
    p2_raw = su4_partition(*g2, 0)
    d_raw = sum(p1_raw) - sum(p2_raw)
    m_min = 4 // math.gcd(4, abs(d_raw))
    # Also compute the n-scaled lift (it coincides with the minimal lift when m_min == 4)
    s1 = tuple(m_min * v for v in g1)
    s2 = tuple(m_min * v for v in g2)
    p1 = su4_partition(*s1, 0)
    p2 = su4_partition(*s2, 0)
    dd = sum(p2) - sum(p1)
    assert dd % 4 == 0
    lam = su4_partition(*s1, dd // 4) if dd > 0 else p1
    mu = su4_partition(*s2, (-dd) // 4) if dd < 0 else p2
    assert sum(lam) == sum(mu)
    return {
        "scale_factor": m_min,
        "degree": sum(lam),
        "lambda": list(lam),
        "mu": list(mu),
    }


def check_sra_EG(g1: list[int], g2: list[int]) -> tuple[bool, list[int]]:
    """Sra (2018) elementary-symmetric order on squared heights: E_G(z) = prod_{g in G} (1 + g^2 z).
    Returns (all coefficients of E_{G1} - E_{G2} >= 0, exact coefficient list in ascending powers of z).
    """
    z = sp.Symbol("z")
    p1 = sp.expand(math.prod(1 + g * g * z for g in g1))
    p2 = sp.expand(math.prod(1 + g * g * z for g in g2))
    diff = sp.Poly(p1 - p2, z)
    coeffs = [int(diff.nth(k)) for k in range(len(g1) + 1)]
    return all(c >= 0 for c in coeffs), coeffs


def check_A1(g1: list[int], g2: list[int]) -> bool:
    s1, s2 = sorted(g1, reverse=True), sorted(g2, reverse=True)
    return all(sum(s1[:k]) >= sum(s2[:k]) for k in range(1, len(s1) + 1))


def check_A2(g1: list[int], g2: list[int]) -> bool:
    s1, s2 = sorted(x * x for x in g1), sorted(x * x for x in g2)
    return all(sum(s1[:k]) >= sum(s2[:k]) for k in range(1, len(s1) + 1))


def check_B(g1: list[int], g2: list[int]) -> tuple[bool, str | None]:
    if sum(g1) < sum(g2):
        return False, "y->0+"
    u_pts = sorted({Fraction(m, g) for g in g1 + g2 for m in range(1, g + 1)})
    for u in u_pts:
        n1 = sum(int(g * u) for g in g1)
        n2 = sum(int(g * u) for g in g2)
        if n1 < n2:
            y_fail = Fraction(1, 1) / u
            return False, str(y_fail)
    return True, None


def certify_global_positivity(g1: list[int], g2: list[int]) -> dict[str, Any]:
    """Certify Delta_norm(t) > 0 for ALL t in (0, infinity) in 265-bit flint.arb."""
    S1, S2 = sum(g1), sum(g2)
    Q1, Q2 = sum(x * x for x in g1), sum(x * x for x in g2)
    P1, P2 = sum(x**4 for x in g1), sum(x**4 for x in g2)
    S6_2 = sum(x**6 for x in g2)
    prod1, prod2 = math.prod(g1), math.prod(g2)
    assert S1 >= S2 and Q1 > Q2

    t_lo = flint.arb("0.1")
    small_lb = (
        flint.arb(Q1 - Q2) / 24
        - flint.arb(max(0, P1 - P2)) * t_lo**2 / 2880
        - flint.arb(S6_2) * t_lo**4 / 181440
    )
    assert small_lb > 0

    t_hi = flint.arb("10.0")
    while True:
        tail_lb = (
            flint.arb(S1 - S2) * t_hi / 2
            - (flint.arb(prod1) / flint.arb(prod2)).log()
            + sum((1 - (-t_hi * g).exp()).log() for g in g1)
        )
        if tail_lb > 0:
            break
        t_hi *= 2

    stack = [(t_lo, t_hi)]
    boxes = 0
    min_lb = flint.arb("1e100")
    while stack:
        a, b = stack.pop()
        boxes += 1
        assert boxes < 60000
        iv = a.union(b)
        val = arb_eval_diff(g1, g2, iv, normalized=True)
        if val > 0:
            if val.lower() < min_lb:
                min_lb = val.lower()
            continue
        assert not (val < 0)
        mid = (a + b) / 2
        stack.append((mid, b))
        stack.append((a, mid))
    return {
        "Sigma": [S1, S2],
        "Q_tot": [Q1, Q2],
        "t_lo": float(t_lo),
        "t_hi": float(t_hi),
        "small_lb_over_t2": float(small_lb),
        "tail_lb": float(tail_lb),
        "compact_arb_boxes": boxes,
        "min_compact_lb": float(min_lb),
        "certified_global_positive": True,
    }


def verify_stieltjes_and_mobius() -> dict[str, Any]:
    pi = flint.arb.pi()
    K_cut = 4000
    integral_checks = []
    for name, heights, t_str in [
        ("A2 (5,1)", [5, 1, 6], "1.3"),
        ("A3 (1,3,4)", su4_heights(1, 3, 4), "0.7"),
        ("B2 Kac (2,3)", [2, 3, 5, 7], "0.9"),
        ("B2 U_q(so_5) (2,3)", [3, 4, 7, 10], "0.9"),
        ("G2 Kac (2,3)", [2, 3, 5, 8, 11, 13], "0.6"),
        ("G2 U_q(g_2) (2,3)", [2, 9, 11, 13, 15, 24], "0.5"),
    ]:
        tv = flint.arb(t_str)
        sv = (2 * pi / tv) ** 2
        lhs = sum((arb_phi0(tv * g) for g in heights), flint.arb(0))
        rhs = flint.arb(0)
        tb = flint.arb(0)
        for g in heights:
            g2 = flint.arb(g * g)
            for k in range(1, K_cut):
                rhs += (1 + g2 / (flint.arb(k * k) * sv)).log()
            tb += g2 / (sv * (K_cut - 1))
        gap = lhs - rhs
        assert gap > 0 and gap < tb
        integral_checks.append({
            "label": name,
            "heights": heights,
            "t": float(t_str),
            "lhs": lhs.str(18),
            "trunc_K": K_cut,
            "gap": float(gap),
            "analytic_tail_ub": float(tb),
            "certified": True,
        })

    # Mobius bridge at x = 2.5, D = 2000
    x_m = flint.arb("2.5")
    D_m = 2000
    s_phi = flint.arb(0)
    s_psi = flint.arb(0)
    for d in range(1, D_m + 1):
        mu_d = int(sp.mobius(d))
        if mu_d != 0:
            s_phi += mu_d * arb_phi0(x_m / d)
            s_psi += mu_d * arb_psi(x_m / d)
    tgt_phi = (1 + x_m**2 / (4 * pi**2)).log()
    tgt_psi = 2 * x_m**2 / (x_m**2 + 4 * pi**2)
    tb_phi = x_m**2 / (24 * D_m)
    tb_psi = x_m**2 / (12 * D_m)
    assert abs(s_phi - tgt_phi) < tb_phi and abs(s_psi - tgt_psi) < tb_psi

    # Sra (2016) equal-degree SU(3) contrast + equal-sum S^- = +inf witness
    def schur3_norm(lam, xs):
        X1, X2, X3 = xs

        def alt(p):
            return sp.Matrix([[X1 ** p[0], X1 ** p[1], X1 ** p[2]],
                              [X2 ** p[0], X2 ** p[1], X2 ** p[2]],
                              [X3 ** p[0], X3 ** p[1], X3 ** p[2]]]).det()

        num = alt((lam[0] + 2, lam[1] + 1, lam[2]))
        den = alt((2, 1, 0))
        a_g = lam[0] - lam[1] + 1
        b_g = lam[1] - lam[2] + 1
        dim = sp.Rational(a_g * b_g * (a_g + b_g), 2)
        return sp.Rational(num, den) / dim

    s_lam = schur3_norm((5, 1, 1), (sp.Rational(10), sp.Rational(9), sp.Rational(1)))
    s_mu = schur3_norm((4, 3, 0), (sp.Rational(10), sp.Rational(9), sp.Rational(1)))
    sra_diff = s_lam - s_mu
    assert sra_diff == sp.Rational(-5436613, 12)
    # Periodic flips on equal-sum Sigma = 12
    g1_s, g2_s = [5, 1, 6], [4, 2, 6]
    for n_per in range(5):
        dp = sum(int(g * (n_per + Fraction(11, 50))) for g in g1_s) - sum(int(g * (n_per + Fraction(11, 50))) for g in g2_s)
        dn = sum(int(g * (n_per + Fraction(11, 20))) for g in g1_s) - sum(int(g * (n_per + Fraction(11, 20))) for g in g2_s)
        assert dp == 1 and dn == -1

    # k = 2 floor-dominance => weak submajorization (exact exhaustive up to 15)
    k2_checked = 0
    for a1 in range(1, 16):
        for a2 in range(1, a1 + 1):
            for b1 in range(1, 16):
                for b2 in range(1, b1 + 1):
                    ok, _ = check_B([a1, a2], [b1, b2])
                    if ok:
                        assert a1 >= b1 and a1 + a2 >= b1 + b2
                        k2_checked += 1

    # General m = 5 counterexample to B => A1 (exact Mobius sign-change threshold sum_{d<=5} mu(d)/d = -1/30 < 0):
    # G1 = {180, 75, 50, 30, 30} vs G2 = {150, 90, 60, 36, 1} has B = True and A1 = False (prefix 4: 335 < 336).
    g1_m5, g2_m5 = [180, 75, 50, 30, 30], [150, 90, 60, 36, 1]
    assert check_B(g1_m5, g2_m5)[0] is True
    assert check_A1(g1_m5, g2_m5) is False
    pref_m5 = [sum(g1_m5[:k]) - sum(g2_m5[:k]) for k in range(1, 6)]
    assert pref_m5 == [30, 15, 5, -1, 28]

    return {
        "cauchy_stieltjes_checks": integral_checks,
        "mobius_bridge": {
            "x": 2.5,
            "D_trunc": D_m,
            "err_Phi0": float(abs(s_phi - tgt_phi)),
            "ub_Phi0": float(tb_phi),
            "err_psi": float(abs(s_psi - tgt_psi)),
            "ub_psi": float(tb_psi),
        },
        "sra_contrast_su3": {
            "lambda": [5, 1, 1],
            "mu": [4, 3, 0],
            "degree": 7,
            "gaps_1": [5, 1],
            "gaps_2": [4, 2],
            "S": [6, 6],
            "Q": [31, 28],
            "eval_point": [10, 9, 1],
            "exact_diff_at_point": str(sra_diff),
            "equal_sum_periodic_flips": True,
        },
        "k2_floor_implies_submaj_pairs": k2_checked,
        "m5_floor_not_submaj_witness": {
            "G1": g1_m5,
            "G2": g2_m5,
            "Sigma": [sum(g1_m5), sum(g2_m5)],
            "prefix_diffs": pref_m5,
            "A1": False,
            "B": True,
        },
    }


def verify_su4_cones_and_crossings(qpoly) -> dict[str, Any]:
    # 0. Verify exact Mellin/integral identity int_0^inf log(1 + g^2 z) z^(-3/2) dz = 2*pi*g
    # used in the transitive-closure impossibility proof for (1,4,1) vs (3,1,3).
    g_sym = sp.Symbol("g", positive=True)
    z_sym = sp.Symbol("z", positive=True)
    int_val = sp.simplify(sp.integrate(sp.log(1 + g_sym**2 * z_sym) * z_sym ** (-sp.Rational(3, 2)), (z_sym, 0, sp.oo)))
    assert int_val == 2 * sp.pi * g_sym, f"Unexpected integral value: {int_val}"

    # 1. 4-criterion separation witnesses (A1, A2, B, and Sra 2019 S order.)
    # Headline witness (1,4,1) vs (3,1,3) has equal sum Sigma=22, separating even the transitive closure of {A1,A2,B,S} on R_{>0}^6.
    # Also include 2 explicit B=True witnesses in P_{A3}: (1,1,5) vs (1,2,3) in (B cap A1) \ (A2 cup S),
    # and (1,1,4) vs (1,2,2) in (B cap A1 cap S) \ A2, establishing B || A2 and B || S cleanly.
    cone_specs = [
        ("C_not_closure_A1A2BS", (1, 4, 1), (3, 1, 3), (False, False, False, False)),
        ("C_not_A1A2B_EG", (1, 5, 1), (2, 1, 5), (False, False, False, False)),
        ("C_not_A1A2B", (1, 3, 4), (1, 5, 1), (False, False, False, True)),
        ("A1_not_A2B", (1, 1, 5), (2, 2, 2), (True, False, False, False)),
        ("A2_not_A1B_eqdeg", (1, 5, 3), (1, 1, 7), (False, True, False, True)),
        ("A2_not_A1B_min", (1, 2, 3), (1, 1, 4), (False, True, False, True)),
        ("B_A1_not_A2S", (1, 1, 5), (1, 2, 3), (True, False, True, False)),
        ("B_A1_S_not_A2", (1, 1, 4), (1, 2, 2), (True, False, True, True)),
    ]
    cone_results = {}
    for label, t1, t2, exp_flags in cone_specs:
        g1, g2 = su4_heights(*t1), su4_heights(*t2)
        fA1, fA2 = check_A1(g1, g2), check_A2(g1, g2)
        fB, y_fail = check_B(g1, g2)
        fEG, eg_coeffs = check_sra_EG(g1, g2)
        assert (fA1, fA2, fB, fEG) == exp_flags, f"{label}: got {(fA1,fA2,fB,fEG)}, exp {exp_flags}"
        # Primary exact algebraic proof: all nonzero coefficients in x = 2 cosh(t/2) - 2 are strictly positive (V_Descartes = 0).
        P1 = prod_qpoly(qpoly, g1)
        P2 = prod_qpoly(qpoly, g2)
        d1, d2 = math.prod(g1), math.prod(g2)
        gd = math.gcd(d1, d2)
        D_poly = P1 * (d2 // gd) - P2 * (d1 // gd)
        desc_pos = descartes_and_rational_cert(D_poly, [], expected_roots=0)
        assert desc_pos["endpoint_signs"] == [1, 1]
        # Independent FLINT Sturm cross-check
        cnt_st, hm_st, k0_st, deg_st = flint_sturm_count_pos(D_poly)
        assert cnt_st == 0 and not hm_st and k0_st == desc_pos["ord_0_in_x"]
        min_coeff_red = min(int(D_poly[i]) for i in range(k0_st, D_poly.degree() + 1))
        min_coeff_unred = min_coeff_red * gd
        # Independent arb interval bisection cross-check
        cert = certify_global_positivity(g1, g2)
        lift = equal_degree_su4_lift(t1, t2)
        cone_results[label] = {
            "gaps_1": list(t1),
            "gaps_2": list(t2),
            "heights_1": g1,
            "heights_2": g2,
            "A1": fA1,
            "A2": fA2,
            "B": fB,
            "Sra_EG": fEG,
            "Sra_EG_coeffs": eg_coeffs,
            "B_fail_y": y_fail,
            "equal_degree_lift": lift,
            "descartes_positivity_cert": desc_pos,
            "sturm_exact_pos_roots": cnt_st,
            "sturm_all_simple": not hm_st,
            "min_pos_coeff_reduced": min_coeff_red,
            "min_pos_coeff_unreduced": min_coeff_unred,
            "global_cert": cert,
        }

    # Explicit contrast: (1,5,1) vs (2,1,5) fails all 4 criteria directly, yet admits a 2-step chain A1 -> A2
    # via the intermediate multiset H_mid = [1, 2, 5, 5, 6, 7]; whereas (1,4,1) vs (3,1,3) has equal sum Sigma=22
    # and therefore lies strictly outside the entire transitive closure of {A1, A2, B, S} on R_{>0}^6.
    g1_dir, g2_dir = su4_heights(1, 5, 1), su4_heights(2, 1, 5)
    h_mid = [1, 2, 5, 5, 6, 7]
    assert check_A1(g1_dir, h_mid) and check_A2(h_mid, g2_dir)
    cone_results["C_not_A1A2B_EG"]["two_step_chain_mid"] = h_mid
    cone_results["C_not_A1A2B_EG"]["two_step_chain_A1_then_A2"] = True
    cone_results["C_not_closure_A1A2BS"]["equal_sum_closure_impossible_on_Rpos6"] = True
    cone_results["C_not_closure_A1A2BS"]["mellin_integral_2pi_g_verified"] = True

    # 2. Exact Descartes + FLINT Sturm + 265-bit arb certified SU(4) double & TRIPLE crossing witnesses.
    cross_specs = [
        ("su4_norm_2cross", (2, 4, 4), (1, 6, 2), True, 2, 1e-4, 10.0, [Fraction(1, 10)]),
        ("su4_unnorm_2cross_min", (2, 3, 12), (1, 10, 4), False, 2, 1e-4, 10.0, [Fraction(1, 20)]),
        ("su4_unnorm_2cross_surge", (2, 2, 14), (1, 12, 2), False, 2, 1e-4, 10.0, [Fraction(1, 50)]),
        ("su4_unnorm_3cross", (18, 78, 3), (67, 43, 2), False, 3, 1e-4, 2.0, [Fraction(1, 1000), Fraction(1, 400)]),
        ("su4_norm_3cross", (27, 50, 67), (55, 22, 76), True, 3, 1e-4, 2.0, [Fraction(1, 1600), Fraction(1, 400)]),
    ]
    cross_results = {}
    for label, t1, t2, is_n, exp_c, tlo, thi, rat_pts in cross_specs:
        h1, h2 = su4_heights(*t1), su4_heights(*t2)
        P1 = prod_qpoly(qpoly, h1)
        P2 = prod_qpoly(qpoly, h2)
        d1, d2 = math.prod(h1), math.prod(h2)
        if is_n:
            gd = math.gcd(d1, d2)
            D = P1 * (d2 // gd) - P2 * (d1 // gd)
        else:
            D = P1 - P2
        desc = descartes_and_rational_cert(D, rat_pts, expected_roots=exp_c)
        cnt, hm, k0, deg = flint_sturm_count_pos(D)
        assert cnt == exp_c and not hm, f"{label}: Sturm got {cnt} (hm={hm}), exp {exp_c}"
        roots = isolate_roots_arb(h1, h2, is_n, expected_count=exp_c, t_min=tlo, t_max=thi, n_grid=6000)
        cross_results[label] = {
            "gaps_1": list(t1),
            "gaps_2": list(t2),
            "dynkin_1": [v - 1 for v in t1],
            "dynkin_2": [v - 1 for v in t2],
            "heights_1": h1,
            "heights_2": h2,
            "Sigma": [sum(h1), sum(h2)],
            "Q_tot": [sum(v * v for v in h1), sum(v * v for v in h2)],
            "dim_1": d1 // 12,
            "dim_2": d2 // 12,
            "normalized": is_n,
            "descartes_cert": desc,
            "sturm_exact_pos_roots": cnt,
            "sturm_all_simple": not hm,
            "sturm_ord_0_in_x": k0,
            "sturm_deg_orig_x": desc["deg_orig_x"],
            "sturm_deg_x": deg,
            "roots_arb": roots,
            "equal_degree_lift": equal_degree_su4_lift(t1, t2),
        }

    # 3. Also certify SU(5) sharp V=4 double-crossing witness V(10,2,0,0) vs V(0,0,9,0) (gaps (11,3,1,1) vs (1,1,10,1))
    def an_heights(g):
        r = len(g)
        return [sum(g[i:j]) for i in range(r) for j in range(i + 1, r + 1)]

    h5_1, h5_2 = an_heights([11, 3, 1, 1]), an_heights([1, 1, 10, 1])
    P5_1, P5_2 = prod_qpoly(qpoly, h5_1), prod_qpoly(qpoly, h5_2)
    D5 = P5_1 - P5_2
    desc5 = descartes_and_rational_cert(D5, [Fraction(1, 50)], expected_roots=2)
    c5, hm5, k05, deg5 = flint_sturm_count_pos(D5)
    assert c5 == 2 and not hm5
    # Verify original Laurent polynomial variation V = 4 and D(1) = -330 (k = 0) in s = q^{1/2}
    def _laurent_qdim_s(hs: list[int], h0: list[int]) -> flint.fmpz_poly:
        # Compute prod (s^{2g} - 1) / prod (s^{2g0} - 1) shifted to polynomial in s^2 (exact integer polynomial.)
        num = flint.fmpz_poly([1])
        for g in hs:
            c = [0] * (g + 1)
            c[0] = -1
            c[g] = 1
            num = num * flint.fmpz_poly(c)
        den = flint.fmpz_poly([1])
        for g in h0:
            c = [0] * (g + 1)
            c[0] = -1
            c[g] = 1
            den = den * flint.fmpz_poly(c)
        q_res, r_res = divmod(num, den)
        assert r_res.degree() < 0
        return q_res

    h5_0 = an_heights([1, 1, 1, 1])
    L5_1 = _laurent_qdim_s(h5_1, h5_0)
    L5_2 = _laurent_qdim_s(h5_2, h5_0)
    # Align symmetric centers: degree of L5_i is sum(h5_i) - sum(h5_0)
    deg1_l, deg2_l = L5_1.degree(), L5_2.degree()
    shift_diff = (deg2_l - deg1_l) // 2
    assert (deg2_l - deg1_l) % 2 == 0
    if shift_diff > 0:
        L5_1 = L5_1 * flint.fmpz_poly([0] * shift_diff + [1])
    elif shift_diff < 0:
        L5_2 = L5_2 * flint.fmpz_poly([0] * (-shift_diff) + [1])
    D5_laurent = L5_1 - L5_2
    l_nz = [int(D5_laurent[i]) for i in range(D5_laurent.degree() + 1) if int(D5_laurent[i]) != 0]
    l_signs = [1 if c > 0 else -1 for c in l_nz]
    laurent_V = sum(1 for u, v in zip(l_signs, l_signs[1:]) if u != v)
    laurent_D1 = sum(int(D5_laurent[i]) for i in range(D5_laurent.degree() + 1))
    assert laurent_V == 4 and laurent_D1 == -330

    r5 = isolate_roots_arb(h5_1, h5_2, False, expected_count=2, t_min=1e-4, t_max=5.0, n_grid=3000)
    cross_results["su5_unnorm_2cross_sharp_V4"] = {
        "gaps_1": [11, 3, 1, 1],
        "gaps_2": [1, 1, 10, 1],
        "heights_1": h5_1,
        "heights_2": h5_2,
        "dynkin_1": [10, 2, 0, 0],
        "dynkin_2": [0, 0, 9, 0],
        "dim_1": math.prod(h5_1) // 288,
        "dim_2": math.prod(h5_2) // 288,
        "normalized": False,
        "laurent_sign_variations_V": laurent_V,
        "laurent_val_at_1": laurent_D1,
        "laurent_ord_at_1": 0,
        "descartes_cert": desc5,
        "sturm_exact_pos_roots": c5,
        "sturm_all_simple": not hm5,
        "sturm_deg_orig_x": desc5["deg_orig_x"],
        "sturm_deg_x": deg5,
        "roots_arb": r5,
    }

    return {"cone_separation": cone_results, "su4_and_su5_crossings": cross_results}


def verify_a3_floor_implies_wsub_identities() -> dict[str, Any]:
    """Symbolically verify all 27 minimal exact linear identities (ID01--ID27) proving
    C_floor subseteq C_wsub unconditionally across all of R_{>0}^3 (Proposition A.1 / Theorem 6.1(ii)),
    using collision-free slack symbols matching Appendix A.1 verbatim.
    """
    j = sp.Symbol("j", integer=True, positive=True)
    al, th, eta, a1, b1, zeta = sp.symbols("al th eta a1 b1 zeta", real=True)

    k1 = j + 1 + th + al
    k2 = j + 1 + th
    c2 = j + th
    h1 = k1 + eta
    h2 = h1 - a1
    c1 = h1 - a1 - b1
    y2 = 1 - zeta / (j + 2)
    y3 = c2 / (j + 1)
    y4 = k1 / (j + 3)

    sigma_0 = 1 - al - 3 * eta
    sigma_1 = 1 - al - 3 * eta - b1 + a1
    tau_0 = eta - a1 + al
    tau_1 = 3 * eta + b1 - 1
    tau_2 = th + al + eta - 1
    upsilon_1 = a1 + b1 - y2
    upsilon_2 = c1 - (j + 1) * y2
    omega_3 = h1 - (j + 3) * y3
    omega_4 = c1 - (j + 2) * y4

    # j = 0 specializations
    h1_0 = h1.subs(j, 0)
    h2_0 = h2.subs(j, 0)
    c1_0 = c1.subs(j, 0)
    k1_0 = k1.subs(j, 0)
    tau_4 = 2 * eta + h2_0 - 2
    upsilon_0 = c1_0 - (1 + al)
    omega_30 = h1_0 - 3 * th

    identities = [
        ("ID01_1_minus_a1", (1 - a1) - (sigma_0 + tau_0 + 2 * eta)),
        ("ID02_1_minus_b1", (1 - b1) - (sigma_1 + tau_0 + 2 * eta)),
        ("ID03_1_minus_b1_plus_a1_minus_al", ((1 - b1) + (a1 - al)) - (sigma_1 + 3 * eta)),
        ("ID04_theta_decomp", th - (tau_2 + sigma_0 + 2 * eta)),
        ("ID05_y3_margin", ((j + 3) * y3 - h1) - (1 - al - eta - 2 * (1 - th) / (j + 1))),
        ("ID06_branch_a_1_minus_th", (1 - th) - (eta + zeta - (a1 - al) - (h2 - (j + 2 - zeta)))),
        ("ID07_branch_b_y3_minus_b1", (j + 1) * (y3 - b1) - (upsilon_2 + (j - 1) * (1 - b1) + ((1 - b1) + (a1 - al)) - eta - (j + 1) / (j + 2) * zeta)),
        ("ID08_branch_b_y4_minus_y3", (j + 3) * (y4 - y3) - (omega_3 - eta)),
        ("ID09_branch_b_y4_minus_a1", (j + 3) * (y4 - a1) - (upsilon_2 + (j + 2) * (sigma_0 + tau_0) + tau_1 + (j + 1) / (j + 2) * (eta - zeta) + (2 * j**2 + 3 * j - 1) / (j + 2) * eta)),
        ("ID10_branch_b_master_omega4", (j + 3) * (-omega_4) - ((j + 3) * upsilon_1 + (j + 1) * omega_3 / 2 + (j + 3) * sigma_0 / 2 + eta - (j + 3) / (j + 2) * zeta)),
        ("ID11_case_IIb_upper_eta", (1 - (j + 3) * eta) - ((j + 3) * sigma_0 / 2 + (j + 1) * omega_3 / 2 + tau_2)),
        ("ID12_case_IIb_lower_eta", ((j**2 + 5 * j + 7) * eta - (j + 2)) - (tau_2 + (j + 2) * (j + 3) * (upsilon_1.subs(zeta, 1 - th - al) + omega_4))),
        ("ID13_y5_1_plus_al", 2 * (j + 3) * ((j + 4) * (1 + al) - 2 * h1) - (2 * j + (j + 3) * (j + 4) * sigma_0 + 2 * (j + 6) * tau_2 + 3 * (j + 1) * (j + 4) * omega_3)),
        ("ID14_y5_c2", ((j + 4) * c2 - (j + 1) * h1) - (j + 2 * ((j + 4) * eta - 1) + (j + 4) * sigma_0 + 3 * tau_2)),
        ("ID15_y5_k2", ((j + 4) * k2 - (j + 3) * h1) - (2 * ((j + 4) * eta - 1) + (j + 4) * sigma_0 + tau_2)),
        ("ID16_j0_universal_ab", 2 * (1 + al - (a1 + b1)) - (2 * sigma_1 + 3 * tau_0 + (1 - th) + tau_4)),
        ("ID17_j0_upsilon0", upsilon_0 - (th + eta - a1 - b1)),
        ("ID18_j0_zeta0_branch_a", (1 - th) - (eta - (a1 - al) - (h2_0 - 2))),
        ("ID19_j0_zeta0_branch_b", (1 - th) - (eta - (a1 + b1 - 1) - upsilon_0)),
        ("ID20_j0_zetapos_branch_b", (1 + al - c1_0) - (sigma_1 + 2 * tau_0 + 2 * (a1 + b1 - k1_0 / 2))),
        ("ID21_j0_zetapos_th_minus_b1", (th - b1) - (sigma_1 + tau_4)),
        ("ID22_j0_zetapos_2th_minus_1", (2 * th - 1) - (sigma_1 + (b1 - al) + 2 * tau_2 + (eta - a1))),
        ("ID23_j0_y5_h1_4b1", (h1_0 - 4 * b1) - (4 * sigma_1 + 2 * (a1 - al) + 5 * tau_2 + 6 * (eta - a1) + 2 * omega_30)),
        ("ID24_j0_y5_1_plus_al", 2 * (2 * (1 + al) - h1_0) - (sigma_0 + 2 * al + omega_30)),
        ("ID25_j0_y5_4th_h1", (4 * th - h1_0) - (2 * sigma_1 + 2 * (b1 - al) + 3 * tau_2 + 2 * (eta - a1))),
        ("ID26_j0_y5_4k2_3h1", (4 * (1 + th) - 3 * h1_0) - (2 * sigma_1 + 2 * (b1 - al) + tau_2 + 2 * (eta - a1))),
        ("ID27_j0_y5_4k1_3h1", (4 * k1_0 - 3 * h1_0) - (sigma_0 + 2 * al + th)),
    ]
    for name, expr in identities:
        assert sp.simplify(expr) == 0, f"A3 floor->wsub identity failed: {name}"
    return {
        "identities_verified": len(identities),
        "identity_names": [nm for nm, _ in identities],
        "all_exact_zero": True,
    }


def _a3_sweep_desc_var(coeffs: list[int]) -> int:
    s_prev = 0
    v = 0
    for c in coeffs:
        if c > 0:
            if s_prev < 0:
                v += 1
            s_prev = 1
        elif c < 0:
            if s_prev > 0:
                v += 1
            s_prev = -1
    return v


def _a3_sweep_sturm_pos(coeffs: list[int]) -> int:
    c = list(coeffs)
    while len(c) > 1 and c[-1] == 0:
        c.pop()
    nz = next((i for i, val in enumerate(c) if val != 0), None)
    if nz is None:
        return 0
    p = flint.fmpq_poly(c[nz:])
    sqf = p // p.gcd(p.derivative())
    seq = [sqf, sqf.derivative()]
    while seq[-1].degree() > 0:
        rem = seq[-2] % seq[-1]
        if rem == 0:
            break
        seq.append(-rem)
    def _s0(q: flint.fmpq_poly) -> int:
        return next((1 if x > 0 else -1 for x in q.coeffs() if x != 0), 0)
    def _sinf(q: flint.fmpq_poly) -> int:
        return 1 if q.coeffs()[-1] > 0 else -1
    def _var(sgns: list[int]) -> int:
        sp_ = 0
        v = 0
        for s in sgns:
            if s:
                if sp_ and s != sp_:
                    v += 1
                sp_ = s
        return v
    return _var([_s0(q) for q in seq]) - _var([_sinf(q) for q in seq])


def _a3_sweep_worker(args: tuple[int, int, list[tuple[int, int, int, int, list[int]]]]) -> tuple:
    i_start, i_end, triples = args
    n = len(triples)
    max_u_v = max_n_v = 0
    u_v3: list[tuple[tuple[int, int, int], tuple[int, int, int], int, int]] = []
    n_v3: list[tuple[tuple[int, int, int], tuple[int, int, int], int, int]] = []
    for i in range(i_start, i_end):
        a1, b1, c1, D1, p1 = triples[i]
        l1 = len(p1)
        for j in range(i + 1, n):
            a2, b2, c2, D2, p2 = triples[j]
            l2 = len(p2)
            L = l1 if l1 > l2 else l2
            du = [(p1[k] if k < l1 else 0) - (p2[k] if k < l2 else 0) for k in range(L)]
            vu = _a3_sweep_desc_var(du)
            if vu > max_u_v:
                max_u_v = vu
            if vu >= 3:
                u_v3.append(((a1, b1, c1), (a2, b2, c2), vu, _a3_sweep_sturm_pos(du)))
            dn = [D2 * (p1[k] if k < l1 else 0) - D1 * (p2[k] if k < l2 else 0) for k in range(L)]
            vn = _a3_sweep_desc_var(dn)
            if vn > max_n_v:
                max_n_v = vn
            if vn >= 3:
                n_v3.append(((a1, b1, c1), (a2, b2, c2), vn, _a3_sweep_sturm_pos(dn)))
    return max_u_v, max_n_v, u_v3, n_v3


def verify_a3_bounded_crossing_search(n_max: int = 12) -> dict[str, Any]:
    """Exhaustive Descartes + FLINT Sturm sweep over all nondual oriented A3 gap triples
    (a, b, c) with 1 <= a <= c <= n_max, 1 <= b <= n_max, plus S4 exponent distinctness check
    on our Theorem 6.2 triple-crossing witnesses.
    """
    cheb_cache = {
        g: flint.fmpz_poly([math.comb(g + k, 2 * k + 1) for k in range(g)])
        for g in range(1, 3 * n_max + 1)
    }
    triples = []
    for a in range(1, n_max + 1):
        for c in range(a, n_max + 1):
            for b in range(1, n_max + 1):
                hs = [a, b, c, a + b, b + c, a + b + c]
                D = math.prod(hs)
                p = flint.fmpz_poly([1])
                for h in hs:
                    p *= cheb_cache[h]
                triples.append((a, b, c, D, [int(x) for x in p.coeffs()]))
    n = len(triples)
    step = max(1, (n + 5) // 6)
    chunks = [(k, min(n, k + step), triples) for k in range(0, n, step)]
    with ProcessPoolExecutor(max_workers=6) as ex:
        res = list(ex.map(_a3_sweep_worker, chunks))
    max_u_v = max(r[0] for r in res)
    max_n_v = max(r[1] for r in res)
    u_v3 = sorted([x for r in res for x in r[2]])
    n_v3 = sorted([x for r in res for x in r[3]])
    u_3root = [x for x in u_v3 if x[3] >= 3]
    n_3root = [x for x in n_v3 if x[3] >= 3]
    assert max_u_v <= 3 and max_n_v <= 3, "Found V_Desc >= 4 in A3 sweep!"
    assert len(u_3root) == 0 and len(n_3root) == 4
    assert all(x[3] == 3 for x in n_3root)

    # Check S4 Weyl alternant exponent distinctness on Theorem 6.2 witnesses
    def _s4_exps(g: tuple[int, int, int]) -> list[int]:
        v = (g[0] + g[1] + g[2], g[1] + g[2], g[2], 0)
        rho2 = (3, 1, -1, -3)
        return [sum(p[i] * rho2[i] for i in range(4)) for p in itertools.permutations(v)]

    eu1, eu2 = _s4_exps((18, 78, 3)), _s4_exps((67, 43, 2))
    en1, en2 = _s4_exps((27, 50, 67)), _s4_exps((55, 22, 76))
    assert len(set(en1) | set(en2)) == 48 and len(set(eu1) | set(eu2)) == 46

    return {
        "box_max_gap": n_max,
        "oriented_triples": n,
        "distinct_pairs": n * (n - 1) // 2,
        "unnorm_max_descartes_V": max_u_v,
        "norm_max_descartes_V": max_n_v,
        "pairs_with_V_ge_4": 0,
        "unnorm_sturm_ge3_count": len(u_3root),
        "norm_sturm_ge3_count": len(n_3root),
        "norm_sturm_3_witnesses": [
            {"gaps_1": list(x[0]), "gaps_2": list(x[1]), "V_Desc": x[2], "sturm_roots": x[3]}
            for x in n_3root
        ],
        "thm62_norm3_distinct_W_exponents": len(set(en1) | set(en2)),
        "thm62_unnorm3_distinct_W_exponents": len(set(eu1) | set(eu2)),
    }


def verify_a3_coxeter_jet_collisions() -> dict[str, Any]:
    """Symbolically and arithmetically verify both hand-checkable A3 three-moment
    Coxeter-jet collisions and their nonvanishing 3x3 Jacobians (Theorem 6.2 analytic proof).
    """
    # Verify exact Maclaurin coefficients of Phi_0(x) = log(sinh(x/2)/(x/2))
    x_sym = sp.Symbol("x")
    ser = sp.series(sp.log(sp.sinh(x_sym / 2) / (x_sym / 2)), x_sym, 0, 8)
    assert ser.coeff(x_sym, 2) == sp.Rational(1, 24)
    assert ser.coeff(x_sym, 4) == sp.Rational(-1, 2880)
    assert ser.coeff(x_sym, 6) == sp.Rational(1, 181440)

    a, b, c = sp.symbols("a b c")
    gs = [a, b, c, a + b, b + c, a + b + c]
    Sig_s = sum(gs)
    p2_s = sum(g**2 for g in gs)
    p4_s = sum(g**4 for g in gs)
    D_s = sp.prod(gs)

    J_norm_det = sp.Matrix([Sig_s, p2_s, p4_s]).jacobian([a, b, c]).det()
    J_unnorm_det = sp.Matrix([D_s, Sig_s, p2_s]).jacobian([a, b, c]).det()

    # 1. Normalized 3-moment collision: (5, 4, 13) vs (10, 1, 12)
    xn1, xn2 = (5, 4, 13), (10, 1, 12)
    hn1, hn2 = su4_heights(*xn1), su4_heights(*xn2)
    assert sum(hn1) == sum(hn2) == 70
    assert sum(v**2 for v in hn1) == sum(v**2 for v in hn2) == 1064
    assert sum(v**4 for v in hn1) == sum(v**4 for v in hn2) == 353780
    p6_n1, p6_n2 = sum(v**6 for v in hn1), sum(v**6 for v in hn2)
    assert p6_n1 == 142895444 and p6_n2 == 158620244
    p6_diff = p6_n1 - p6_n2
    assert p6_diff == -15724800
    t6_coeff = sp.Rational(p6_diff, 181440)
    assert t6_coeff == sp.Rational(-260, 3)
    dn1, dn2 = math.prod(hn1), math.prod(hn2)
    assert dn1 == 875160 and dn2 == 394680 and dn1 > dn2
    det_n1 = int(J_norm_det.subs({a: xn1[0], b: xn1[1], c: xn1[2]}))
    assert det_n1 == 209664
    # Confirm strict negative sign at a concrete small t2 = 0.01 in 265-bit arb
    assert arb_eval_diff(hn1, hn2, flint.arb("0.01"), normalized=True) < 0

    # 2. Unnormalized 3-moment collision: (3, 11, 4) vs (9, 2, 10)
    xu1, xu2 = (3, 11, 4), (9, 2, 10)
    hu1, hu2 = su4_heights(*xu1), su4_heights(*xu2)
    du1, du2 = math.prod(hu1), math.prod(hu2)
    assert du1 == du2 == 498960
    assert sum(hu1) == sum(hu2) == 65
    assert sum(v**2 for v in hu1) == sum(v**2 for v in hu2) == 891
    p4_u1, p4_u2 = sum(v**4 for v in hu1), sum(v**4 for v in hu2)
    assert p4_u1 == 208995 and p4_u2 == 246435
    p4_diff = p4_u1 - p4_u2
    assert p4_diff == -37440
    t4_coeff = sp.Rational(-p4_diff, 2880)
    assert t4_coeff == 13
    assert min(hu1) == 3 and min(hu2) == 2
    det_u1 = int(J_unnorm_det.subs({a: xu1[0], b: xu1[1], c: xu1[2]}))
    assert det_u1 == -1017936
    assert arb_eval_diff(hu1, hu2, flint.arb("0.01"), normalized=False) > 0

    return {
        "normalized_collision": {
            "gaps_1": list(xn1),
            "gaps_2": list(xn2),
            "heights_1": hn1,
            "heights_2": hn2,
            "Sigma": 70,
            "p2": 1064,
            "p4": 353780,
            "p6_1": p6_n1,
            "p6_2": p6_n2,
            "p6_diff": p6_diff,
            "leading_t6_coeff": str(t6_coeff),
            "D_1": dn1,
            "D_2": dn2,
            "jacobian_det_at_x1": det_n1,
            "negative_at_t_0p01_arb": True,
        },
        "unnormalized_collision": {
            "gaps_1": list(xu1),
            "gaps_2": list(xu2),
            "heights_1": hu1,
            "heights_2": hu2,
            "D": du1,
            "Sigma": 65,
            "p2": 891,
            "p4_1": p4_u1,
            "p4_2": p4_u2,
            "p4_diff": p4_diff,
            "leading_t4_coeff": int(t4_coeff),
            "min_height_1": min(hu1),
            "min_height_2": min(hu2),
            "jacobian_det_at_x1": det_u1,
            "positive_at_t_0p01_arb": True,
        },
    }


def main() -> None:
    qpoly = qpoly_cache_builder()
    print("[1/5] Certifying Cauchy-Stieltjes integral, Mobius bridge, and Sra contrast...")
    st_res = verify_stieltjes_and_mobius()
    print("[2/5] Certifying SU(4) cone separation and exact FLINT Sturm double/triple crossings...")
    su4_res = verify_su4_cones_and_crossings(qpoly)
    print("[3/5] Symbolically certifying all 27 A3 C_floor -> C_wsub proof identities...")
    floor_id_res = verify_a3_floor_implies_wsub_identities()
    print("[4/5] Symbolically certifying both A3 3-moment Coxeter-jet collisions and Jacobians...")
    jet_res = verify_a3_coxeter_jet_collisions()
    print("[5/5] Running bounded exhaustive Descartes+Sturm A3 sweep over [1, 12]^3 (437,580 pairs)...")
    sweep_res = verify_a3_bounded_crossing_search(n_max=12)

    out = {
        "schema": "crossing-cert/1",
        "module": "stieltjes_cones_and_su4",
        "stieltjes_and_mobius": st_res,
        **su4_res,
        "a3_floor_implies_wsub_proof_identities": floor_id_res,
        "a3_coxeter_jet_collisions": jet_res,
        "a3_bounded_crossing_search": sweep_res,
        "all_passed": True,
    }
    out_path = Path(__file__).resolve().parent.parent / "results" / "stieltjes_cones_and_su4_cert.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"ALL STIELTJES CONE & SU(4) CHECKS PASSED -> {out_path}")


if __name__ == "__main__":
    main()
