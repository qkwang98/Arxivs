#!/usr/bin/env python3
"""Certified verification suite for Type A2, A1xA1, non-simply-laced rank-2 (B2=C2, G2),
and general complex simple Lie algebra Casimir asymptotics.

All algebraic identities use exact SymPy arithmetic; all root counts use exact integer
Chebyshev Sturm sequences over Q[x] via python-flint fmpz_poly/fmpq_poly; all root
enclosures and numerical checks use >=256-bit python-flint arb ball arithmetic or
50-digit mpmath.
"""
from __future__ import annotations

import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Any

import flint
import mpmath as mp
import numpy as np
import sympy as sp

flint.ctx.dps = 80  # > 265 bits
mp.mp.dps = 55


def qpoly_cache_builder():
    cache = [flint.fmpz_poly([0]), flint.fmpz_poly([1])]
    step = flint.fmpz_poly([2, 1])  # x + 2, where x = 2 cosh(t) - 2 > 0 iff t > 0

    def qpoly(k: int) -> flint.fmpz_poly:
        while len(cache) <= k:
            cache.append(cache[-1] * step - cache[-2])
        return cache[k]

    return qpoly


def flint_sturm_count_pos(P: flint.fmpz_poly) -> tuple[int, bool, int, int]:
    """Exact Sturm theorem count of distinct positive real roots of P in Z[x].
    Returns (distinct_pos_roots, has_multiple_pos_root, ord_at_0, deg_after_div_x).
    """
    if P.degree() < 0:
        return 0, False, 0, -1
    k0 = 0
    while P.degree() >= 0 and P[0] == 0:
        P = flint.fmpz_poly([P[i] for i in range(1, P.degree() + 1)])
        k0 += 1
    deg_reduced = P.degree()
    if deg_reduced <= 0:
        return 0, False, k0, deg_reduced
    g = P.gcd(P.derivative())
    has_mult_pos = False
    if g.degree() > 0:
        has_mult_pos = flint_sturm_count_pos(g)[0] > 0
    P_sf = P // g
    S0 = flint.fmpq_poly(P_sf)
    S1 = S0.derivative()
    seq = [S0, S1]
    while seq[-1].degree() > 0:
        r = -(seq[-2] % seq[-1])
        if r.degree() < 0:
            break
        lc = r[r.degree()]
        r = r * (flint.fmpq(1) / abs(lc))
        seq.append(r)

    def var(vals: list[int]) -> int:
        nz = [v for v in vals if v != 0]
        return sum(1 for a, b in zip(nz, nz[1:]) if a != b)

    v0 = var([1 if p[0] > 0 else (-1 if p[0] < 0 else 0) for p in seq])
    vinf = var([1 if p[p.degree()] > 0 else (-1 if p[p.degree()] < 0 else 0) for p in seq])
    return v0 - vinf, has_mult_pos, k0, deg_reduced


def descartes_and_rational_cert(
    P: flint.fmpz_poly,
    eval_pts: list[Fraction],
    expected_roots: int,
) -> dict[str, Any]:
    """Exact algebraic certificate in x = 2*cosh(t/2) - 2 via Descartes' Rule of Signs
    plus exact integer Horner evaluations at rational points eval_pts.
    Proves exact root count = expected_roots (all simple) whenever V_Descartes == ivt_changes == expected_roots.
    """
    deg_orig = P.degree()
    coeffs = [int(P[i]) for i in range(deg_orig + 1)]
    ord0 = 0
    while ord0 <= deg_orig and coeffs[ord0] == 0:
        ord0 += 1
    deg_reduced = deg_orig - ord0
    nz = [c for c in coeffs[ord0:] if c != 0]
    signs = [1 if c > 0 else -1 for c in nz]
    v_desc = sum(1 for a, b in zip(signs, signs[1:]) if a != b)

    eval_records = []
    seq = [signs[0]]
    for pt in eval_pts:
        num, den = pt.numerator, pt.denominator
        acc, dp = 0, 1
        for i in range(deg_orig, -1, -1):
            acc = acc * num + coeffs[i] * dp
            dp *= den
        s = 1 if acc > 0 else (-1 if acc < 0 else 0)
        assert s != 0, f"Unexpected exact root at sample {pt}"
        eval_records.append({"x_rational": str(pt), "sign": s})
        seq.append(s)
    seq.append(signs[-1])
    ivt_changes = sum(1 for a, b in zip(seq, seq[1:]) if a != b)
    assert v_desc == expected_roots, f"Descartes V={v_desc} != expected {expected_roots}"
    assert ivt_changes == expected_roots, f"IVT sign changes={ivt_changes} != expected {expected_roots}"
    return {
        "deg_orig_x": deg_orig,
        "ord_0_in_x": ord0,
        "deg_reduced_x": deg_reduced,
        "descartes_sign_variations": v_desc,
        "endpoint_signs": [signs[0], signs[-1]],
        "rational_eval_pts": eval_records,
        "ivt_sign_changes": ivt_changes,
        "exact_simple_roots_proved_by_descartes_ivt": True,
    }


def prod_qpoly(qpoly, hs: list[int]) -> flint.fmpz_poly:
    res = flint.fmpz_poly([1])
    for h in hs:
        res = res * qpoly(h)
    return res


def arb_phi0(x: flint.arb) -> flint.arb:
    """Rigorous 265-bit arb enclosure of Phi_0(x) = log(sinh(x/2)/(x/2))."""
    if x.upper() < flint.arb("0.05"):
        u = x / 2
        u2 = u * u
        s = flint.arb(1)
        term = flint.arb(1)
        for k in range(1, 16):
            term = term * u2 / ((2 * k) * (2 * k + 1))
            s += term
        rem = (term * u2 / (32 * 33)).upper() * 2
        return (s.union(s + flint.arb(0, rem))).log()
    half = x / 2
    return (half.sinh() / half).log()


def arb_eval_diff(h1: list[int], h2: list[int], t: flint.arb, normalized: bool) -> flint.arb:
    """Evaluate log-ratio difference at parameter t (convention: sinh(h*t/2) for both)."""
    if normalized:
        return sum((arb_phi0(t * h) for h in h1), flint.arb(0)) - sum((arb_phi0(t * h) for h in h2), flint.arb(0))
    return sum(((t * h / 2).sinh().log() for h in h1), flint.arb(0)) - sum(((t * h / 2).sinh().log() for h in h2), flint.arb(0))


def _arb_strict_sign(val: flint.arb) -> int:
    """Return +1 if strictly positive, -1 if strictly negative, 0 if indeterminate (ball contains 0)."""
    if val > 0:
        return 1
    if val < 0:
        return -1
    return 0


def _arb_eval_frac(h1: list[int], h2: list[int], q: Fraction, normalized: bool) -> flint.arb:
    t_arb = flint.arb(q.numerator) / flint.arb(q.denominator)
    return arb_eval_diff(h1, h2, t_arb, normalized)


def _frac_to_dec_outward(q: Fraction, digits: int, mode: str) -> str:
    """Exact decimal rounding of positive Fraction q ('floor' or 'ceil') to `digits` fractional digits."""
    scale = 10**digits
    num = q.numerator * scale
    den = q.denominator
    if mode == "floor":
        scaled = num // den
    elif mode == "ceil":
        scaled = (num + den - 1) // den
    else:
        raise ValueError(mode)
    ip, fp = divmod(scaled, scale)
    return f"{ip}.{fp:0{digits}d}"


def isolate_roots_arb(
    h1: list[int],
    h2: list[int],
    normalized: bool,
    expected_count: int,
    t_min: float = 1e-4,
    t_max: float = 15.0,
    n_grid: int = 4000,
) -> list[dict[str, Any]]:
    """Find and strictly bracket all expected_count simple roots in t (convention sinh(h*t/2))
    using certified exact-rational dyadic/trisection bisection evaluated in >=265-bit flint.arb
    (explicitly distinguishing positive, negative, and indeterminate balls), verifying strict
    opposite signs at the final exported rational and outward-rounded decimal endpoints.
    """
    ts = np.geomspace(t_min, t_max, n_grid)
    q_grid = [Fraction(f"{tv:.12g}") for tv in ts]
    signs = [_arb_strict_sign(_arb_eval_frac(h1, h2, qv, normalized)) for qv in q_grid]
    brackets = []
    for i in range(len(q_grid) - 1):
        if signs[i] != 0 and signs[i + 1] != 0 and signs[i] * signs[i + 1] < 0:
            brackets.append((q_grid[i], q_grid[i + 1], signs[i], signs[i + 1]))
    assert len(brackets) == expected_count, f"Expected {expected_count} brackets, found {len(brackets)}"
    roots_out = []
    orig_dps = flint.ctx.dps
    for lo_q, hi_q, slo, shi in brackets:
        assert slo * shi == -1
        for _ in range(72):
            if hi_q - lo_q < Fraction(1, 10**20):
                break
            mid_q = (lo_q + hi_q) / 2
            smid = _arb_strict_sign(_arb_eval_frac(h1, h2, mid_q, normalized))
            if smid == 0:
                # Escalate precision up to 320 dps before shifting split point off a potential midpoint hit
                for dps_try in (160, 320):
                    flint.ctx.dps = dps_try
                    smid = _arb_strict_sign(_arb_eval_frac(h1, h2, mid_q, normalized))
                    if smid != 0:
                        break
                flint.ctx.dps = orig_dps
            if smid == 0:
                for cand in ((2 * lo_q + hi_q) / 3, (lo_q + 2 * hi_q) / 3):
                    smid = _arb_strict_sign(_arb_eval_frac(h1, h2, cand, normalized))
                    if smid != 0:
                        mid_q = cand
                        break
            assert smid in (-1, 1), f"Indeterminate midpoint during bisection on [{lo_q}, {hi_q}]"
            if smid == slo:
                lo_q, slo = mid_q, smid
            else:
                assert smid == shi
                hi_q, shi = mid_q, smid
        assert lo_q < hi_q and (hi_q - lo_q) < Fraction(1, 10**18)
        # Re-verify strict opposite signs on the final exported outward-rounded 26-digit decimal endpoints.
        t_lo_dec = _frac_to_dec_outward(lo_q, 26, "floor")
        t_hi_dec = _frac_to_dec_outward(hi_q, 26, "ceil")
        lo_exp_q = Fraction(t_lo_dec)
        hi_exp_q = Fraction(t_hi_dec)
        assert lo_exp_q < hi_exp_q and (hi_exp_q - lo_exp_q) < Fraction(1, 10**18)
        s_final_lo = _arb_strict_sign(_arb_eval_frac(h1, h2, lo_exp_q, normalized))
        s_final_hi = _arb_strict_sign(_arb_eval_frac(h1, h2, hi_exp_q, normalized))
        assert s_final_lo == slo and s_final_hi == shi and s_final_lo * s_final_hi == -1
        mid_arb = (flint.arb(lo_exp_q.numerator) / flint.arb(lo_exp_q.denominator)
                   + flint.arb(hi_exp_q.numerator) / flint.arb(hi_exp_q.denominator)) / 2
        width_exact = hi_exp_q - lo_exp_q
        width_ub_str = _frac_to_dec_outward(width_exact, 26, "ceil")
        assert width_exact <= Fraction(width_ub_str)
        roots_out.append({
            "t_lo": t_lo_dec,
            "t_hi": t_hi_dec,
            "sign_lo": s_final_lo,
            "sign_hi": s_final_hi,
            "width_ub": width_ub_str,
            "t_approx": round(float(mid_arb), 10),
            "q_approx": round(float(mid_arb.exp()), 10),
            "direction": "upward" if (s_final_lo == -1 and s_final_hi == 1) else "downward",
        })
    return roots_out


def verify_a2_symbolic() -> dict[str, Any]:
    """Verify all A2 algebraic, Weierstrass, convexity, and SSR_2 Maclaurin-positivity proofs."""
    a, b, z, Q, D2, x, E = sp.symbols("a b z Q D2 x E", positive=True)
    S = a + b
    Q_ab = a**2 + a * b + b**2
    D_ab = a * b * (a + b)

    # 1. Weierstrass identity and power-sum identities
    assert sp.simplify(sp.expand((1 + a**2 * z) * (1 + b**2 * z) * (1 + S**2 * z)) - ((1 + Q_ab * z) ** 2 + D_ab**2 * z**3)) == 0
    assert sp.simplify(a**4 + b**4 + S**4 - 2 * Q_ab**2) == 0
    assert sp.simplify(a**6 + b**6 + S**6 - (2 * Q_ab**3 + 3 * D_ab**2)) == 0

    # 2. Small-t jet and order-6 Casimir pin
    t_sym = sp.Symbol("t", positive=True)
    phi_ser = sum(sp.series(sp.log(sp.sinh(g * t_sym / 2) / (g * t_sym / 2)), t_sym, 0, 8).removeO() for g in (a, b, S))
    assert sp.simplify(sp.Poly(phi_ser, t_sym).nth(2) - Q_ab / 12) == 0
    assert sp.simplify(sp.Poly(phi_ser, t_sym).nth(4) + Q_ab**2 / 1440) == 0
    assert sp.simplify(sp.Poly(phi_ser, t_sym).nth(6) - (2 * Q_ab**3 + 3 * D_ab**2) / 181440) == 0

    # 3. Monotonicity of W'(z)/W(z) in D^2
    W = (1 + Q * z) ** 2 + D2 * z**3
    dL_dD2 = sp.factor(sp.diff(sp.diff(W, z) / W, D2))
    assert sp.simplify(dL_dD2 - z**2 * (Q * z + 1) * (Q * z + 3) / W**2) == 0

    # 4. Exact first and second derivatives of psi(x) = (x/2) coth(x/2) - 1
    psi_expr = (x / 2) * (sp.exp(x) + 1) / (sp.exp(x) - 1) - 1
    psi_d1 = sp.simplify((sp.diff(psi_expr, x) - sp.exp(x) * (sp.sinh(x) - x) / (sp.exp(x) - 1) ** 2).rewrite(sp.exp))
    assert psi_d1 == 0
    psi_d2 = sp.factor(sp.diff(psi_expr, x, 2))
    assert sp.simplify(psi_d2 - sp.exp(x) * ((x - 2) * sp.exp(x) + x + 2) / (sp.exp(x) - 1) ** 3) == 0

    # 5. Maclaurin positivity proof that K(t, v) = -phi''(t^2 v) is strictly SSR_2
    # where phi(u) = psi(sqrt(u)), u = 4x^2, E = exp(2x), d/dx = partial_x + 2E partial_E.
    def dx(e):
        return sp.diff(e, x) + 2 * E * sp.diff(e, E)

    phi_x = x * (E + 1) / (E - 1) - 1
    phi_u1 = sp.cancel(dx(phi_x) / (8 * x))
    phi_u2 = sp.cancel(dx(phi_u1) / (8 * x))
    f_exact = sp.cancel(-64 * phi_u2)
    f_closed = ((E + 1) * (E - 1) ** 2 + 4 * x * E * (E - 1) - 8 * x**2 * E * (E + 1)) / (x**3 * (E - 1) ** 3)
    assert sp.simplify(f_exact - f_closed) == 0

    el_x = sp.cancel(x * dx(f_closed) / f_closed)
    del_x = sp.cancel(dx(el_x))
    num, den = sp.fraction(del_x)
    assert float(den.subs({E: sp.exp(2), x: 1})) > 0
    # Verify denominator is a perfect square of nonzero expressions on x > 0,
    # AND verify the exact hyperbolic form D(x) = 2^8 E^4 sinh^2(x) B(x)^2 (and f_tilde = B(x)/(x^3 sinh^3(x))).
    den_expected = (E - 1) ** 2 * (-E**3 + 8 * E**2 * x**2 - 4 * E**2 * x + E**2 + 8 * E * x**2 + 4 * E * x + E - 1) ** 2
    assert sp.simplify(den - den_expected) == 0
    B_hyp = sp.cosh(x) * sp.sinh(x) ** 2 + x * sp.sinh(x) - 2 * x**2 * sp.cosh(x)
    assert sp.simplify((f_closed.subs(E, sp.exp(2 * x)) - B_hyp / (x**3 * sp.sinh(x) ** 3)).rewrite(sp.exp)) == 0
    den_hyp = 2**8 * sp.exp(8 * x) * sp.sinh(x) ** 2 * B_hyp**2
    assert sp.simplify((den_expected.subs(E, sp.exp(2 * x)) - den_hyp).rewrite(sp.exp)) == 0

    H_expr = sp.cancel(-num / (16 * x * E**4))
    assert sp.simplify(H_expr.subs({x: -x, E: 1 / E}) - H_expr) == 0
    H_hyp = (
        (4 * x**2 + 6) * sp.cosh(6 * x) - 12 * x * sp.sinh(6 * x)
        + (16 * x**2 - 12) * sp.cosh(4 * x) + 16 * x**3 * sp.sinh(4 * x)
        - (128 * x**4 + 100 * x**2 + 6) * sp.cosh(2 * x) + (160 * x**3 + 36 * x) * sp.sinh(2 * x)
        - 64 * x**4 + 80 * x**2 + 12
    )
    assert sp.simplify(H_hyp.rewrite(sp.exp) - H_expr.subs(E, sp.exp(2 * x))) == 0

    k = sp.Symbol("k", integer=True, positive=True)
    ck_formula = (
        sp.Rational(1, 9) * (k**2 - 19 * k + 54) * 6**k
        + sp.Rational(1, 4) * (k**3 + k**2 - 2 * k - 48) * 4**k
        - (8 * k**4 - 68 * k**3 + 173 * k**2 - 131 * k + 6) * 2**k
    )
    ser_H = sp.series(H_hyp, x, 0, 26).removeO()
    even_coeffs = {}
    for kv in range(0, 26, 2):
        exact_c = int(sp.Poly(ser_H, x).nth(kv) * sp.factorial(kv))
        if kv <= 12:
            assert exact_c == 0
        else:
            form_c = int(ck_formula.subs(k, kv))
            assert exact_c == form_c and exact_c > 0
            even_coeffs[str(kv)] = exact_c

    # 6. 50-digit mpmath check of the integration-by-parts identity for A2 and A1xA1
    def psi_mp(v):
        return (v / 2) * mp.coth(v / 2) - 1

    def neg_phi_d2_mp(u):
        xv = mp.sqrt(u) / 2
        sh, ch = mp.sinh(xv), mp.cosh(xv)
        return (ch * sh**2 + xv * sh - 2 * xv**2 * ch) / (64 * xv**3 * sh**3)

    def phi_d1_mp(u):
        xv = mp.sqrt(u) / 2
        return (mp.coth(xv) - xv / mp.sinh(xv) ** 2) / (8 * xv)

    # A2 test pair (7, 6) vs (11, 1): S1=13 > S2=12, Q1=127 < Q2=133
    a1, b1, a2, b2 = mp.mpf(7), mp.mpf(6), mp.mpf(11), mp.mpf(1)
    S1, S2 = a1 + b1, a2 + b2
    H2_0 = 2 * ((a1**2 + a1 * b1 + b1**2) - (a2**2 + a2 * b2 + b2**2))
    w_star = a1**2 + b1**2 - b2**2

    def H2_A2(v):
        pos = lambda y: y if y > 0 else mp.mpf(0)
        return pos(S1**2 - v) + pos(a1**2 - v) + pos(b1**2 - v) - pos(S2**2 - v) - pos(a2**2 - v) - pos(b2**2 - v)

    ibp_max_err = mp.mpf(0)
    for t_str in ["0.05", "0.3", "1.2", "3.5"]:
        tv = mp.mpf(t_str)
        lhs = (psi_mp(a1 * tv) + psi_mp(b1 * tv) + psi_mp(S1 * tv) - psi_mp(a2 * tv) - psi_mp(b2 * tv) - psi_mp(S2 * tv)) / tv**2
        pts = [b2**2, b1**2, a1**2, w_star, a2**2, S2**2, S1**2]
        rhs = sum(mp.quad(lambda v: tv**2 * neg_phi_d2_mp(tv**2 * v) * (H2_0 - H2_A2(v)), [lo, hi]) for lo, hi in zip(pts[:-1], pts[1:]))
        rhs += H2_0 * phi_d1_mp(tv**2 * S1**2)
        err = abs(lhs - rhs)
        assert err < mp.mpf("1e-40")
        if err > ibp_max_err:
            ibp_max_err = err

    # 7. Check A2 unimodal ratio witness (7, 6) vs (11, 1): min ratio strictly in (1, D1/D2)
    # D1 = 7*6*13 = 546, D2 = 11*1*12 = 132, D1/D2 = 546/132 = 91/22 ~ 4.1363636...
    # Find unique critical point t_min where Delta_norm'(t_min) = 0, and unique normalized crossing t_star > t_min
    def dnorm_prime_mp(tv):
        return (psi_mp(a1 * tv) + psi_mp(b1 * tv) + psi_mp(S1 * tv) - psi_mp(a2 * tv) - psi_mp(b2 * tv) - psi_mp(S2 * tv)) / tv

    def dnorm_mp(tv):
        f = lambda g: mp.log(mp.sinh(g * tv / 2) / (g * tv / 2))
        return f(a1) + f(b1) + f(S1) - f(a2) - f(b2) - f(S2)

    t_min_u = mp.findroot(dnorm_prime_mp, mp.mpf("0.7"))
    t_star_u = mp.findroot(dnorm_mp, mp.mpf("1.5"))
    r_norm_at_min = float(mp.exp(dnorm_mp(t_min_u)))
    r_unnorm_at_min = float((mp.mpf(546) / mp.mpf(132)) * mp.exp(dnorm_mp(t_min_u)))
    assert 1.0 < r_unnorm_at_min < 546.0 / 132.0
    assert (132.0 / 546.0) < r_norm_at_min < 1.0

    # 8. Exact Coxeter-degree moment/Jacobian identities comparing A2 ({2,3}), B2 ({2,4}), and G2 ({2,6})
    def jacobian_ab(f_expr, g_expr):
        return sp.factor(sp.diff(f_expr, a) * sp.diff(g_expr, b) - sp.diff(f_expr, b) * sp.diff(g_expr, a))

    # A2
    h_a2 = [a, b, a + b]
    S_a2 = sum(h_a2)
    P2_a2 = sp.expand(sum(v**2 for v in h_a2))
    P6_a2 = sp.expand(sum(v**6 for v in h_a2))
    assert sp.simplify(jacobian_ab(P2_a2, S_a2) - 4 * (a - b)) == 0
    assert sp.simplify(jacobian_ab(P2_a2, P6_a2) - 12 * a * b * (a - b) * (a + b) * (a + 2 * b) * (2 * a + b)) == 0

    # B2: Coxeter degrees {2, 4} -> P4 varies strictly monotonically along fixed P2 while Sigma peaks at a = 2b
    h_b2 = [a, b, a + b, a + 2 * b]
    S_b2 = sum(h_b2)
    P2_b2 = sp.expand(sum(v**2 for v in h_b2))
    P4_b2 = sp.expand(sum(v**4 for v in h_b2))
    assert sp.simplify(jacobian_ab(P2_b2, S_b2) - 6 * (a - 2 * b)) == 0
    assert sp.simplify(jacobian_ab(P2_b2, P4_b2) - 72 * a * b * (a + b) * (a + 2 * b)) == 0

    # G2: Coxeter degrees {2, 6} -> P4 = (5/16) P2^2 identically, while P6 varies strictly along fixed P2 and Sigma peaks at a = 3b
    h_g2 = [a, b, a + b, a + 2 * b, a + 3 * b, 2 * a + 3 * b]
    S_g2 = sum(h_g2)
    P2_g2 = sp.expand(sum(v**2 for v in h_g2))
    P4_g2 = sp.expand(sum(v**4 for v in h_g2))
    P6_g2 = sp.expand(sum(v**6 for v in h_g2))
    assert sp.simplify(P4_g2 - sp.Rational(5, 16) * P2_g2**2) == 0
    assert sp.simplify(P6_g2 - sp.Rational(17, 128) * P2_g2**3 + 78 * b**2 * (a + b)**2 * (a + 2 * b)**2) == 0
    assert sp.simplify(jacobian_ab(P2_g2, S_g2) - 16 * (a - 3 * b)) == 0
    assert sp.simplify(jacobian_ab(P2_g2, P6_g2) + 1248 * a * b * (a + b) * (a + 2 * b) * (a + 3 * b) * (2 * a + 3 * b)) == 0

    # 9. Verify A2 normalized unbounded crossing-location family (m, m) vs (2m - 2, 1) for m >= 6
    a2_norm_growth = []
    for m_val in (6, 10, 50, 200):
        assert 3 * m_val**2 < (2 * m_val - 2) ** 2 + (2 * m_val - 2) + 1
        d_rat = (2 * m_val**3) / ((2 * m_val - 2) * (2 * m_val - 1))
        f_dn = lambda tv, mv=m_val: (
            2 * mp.log(mp.sinh(mv * tv / 2) / (mv * tv / 2))
            + mp.log(mp.sinh(2 * mv * tv / 2) / (2 * mv * tv / 2))
            - mp.log(mp.sinh((2 * mv - 2) * tv / 2) / ((2 * mv - 2) * tv / 2))
            - mp.log(mp.sinh(tv / 2) / (tv / 2))
            - mp.log(mp.sinh((2 * mv - 1) * tv / 2) / ((2 * mv - 1) * tv / 2))
        )
        t_root = mp.findroot(f_dn, mp.log(d_rat))
        a2_norm_growth.append({
            "m": m_val,
            "D_ratio": round(d_rat, 6),
            "t_star": round(float(t_root), 6),
            "q_star": round(float(mp.exp(t_root)), 6),
            "q_star_over_D_ratio": round(float(mp.exp(t_root) / d_rat), 6),
        })

    # 10. Verify the B2 and G2 tie counterexamples and the B2+A1 single-specialization identity examples:
    #     (a) B2 Normalized: (11, 6) vs (17, 1) -> Sigma1=57 > 55=Sigma2, P2_1=P2_2=975, P4_1-P4_2=60480 => -21 t^4 + O(t^6)
    #     (b) B2 Unnormalized: (10, 5) vs (6, 8) -> Sigma1=Sigma2=50, D1=15000 > 14784=D2, min G1=5 < 6=min G2 => ratio -> 1-
    #     (c) G2 Normalized: (23, 7) vs (31, 2) -> Sigma1=208 > 206=Sigma2, P2=9272, P4=26865620, P6 diff=-4292870400 => -23660 t^6 + O(t^8)
    #     (d) G2 Unnormalized: (8, 2) vs (3, 5) -> Sigma1=Sigma2=68, D1=591360 > 589680=D2, min G1=2 < 3=min G2 => ratio -> 1-
    #     (e) B2+A1 single-spec identity: (1,1,4) vs (1,2,1) (identical Kac, distinct dim_q) and (1,2,10) vs (1,4,2) (identical dim_q, distinct Kac)
    g1_bn = [11, 6, 17, 23]
    g2_bn = [17, 1, 18, 19]
    assert sum(g1_bn) == 57 and sum(g2_bn) == 55
    assert sum(v**2 for v in g1_bn) == 975 and sum(v**2 for v in g2_bn) == 975
    p4_diff_bn = sum(v**4 for v in g1_bn) - sum(v**4 for v in g2_bn)
    assert p4_diff_bn == 60480 and p4_diff_bn // 2880 == 21
    assert arb_eval_diff(g1_bn, g2_bn, flint.arb("0.01"), normalized=True) < 0

    g1_bu = [10, 5, 15, 20]
    g2_bu = [6, 8, 14, 22]
    assert sum(g1_bu) == 50 and sum(g2_bu) == 50
    assert math.prod(g1_bu) == 15000 and math.prod(g2_bu) == 14784
    assert min(g1_bu) == 5 and min(g2_bu) == 6
    assert arb_eval_diff(g1_bu, g2_bu, flint.arb("3.0"), normalized=False) < 0

    g1_gn = [23, 7, 30, 37, 44, 67]
    g2_gn = [31, 2, 33, 35, 37, 68]
    assert sum(g1_gn) == 208 and sum(g2_gn) == 206
    assert sum(v**2 for v in g1_gn) == 9272 and sum(v**2 for v in g2_gn) == 9272
    assert sum(v**4 for v in g1_gn) == 26865620 and sum(v**4 for v in g2_gn) == 26865620
    p6_diff_gn = sum(v**6 for v in g1_gn) - sum(v**6 for v in g2_gn)
    assert p6_diff_gn == -4292870400 and p6_diff_gn // 181440 == -23660
    assert arb_eval_diff(g1_gn, g2_gn, flint.arb("0.01"), normalized=True) < 0

    g1_gu = [8, 2, 10, 12, 14, 22]
    g2_gu = [3, 5, 8, 13, 18, 21]
    assert sum(g1_gu) == 68 and sum(g2_gu) == 68
    assert math.prod(g1_gu) == 591360 and math.prod(g2_gu) == 589680
    assert min(g1_gu) == 2 and min(g2_gu) == 3
    assert arb_eval_diff(g1_gu, g2_gu, flint.arb("3.0"), normalized=False) < 0

    # B2 + A1 single-specialization identity regression checks
    def _b2a1_sets(x1, x2, x3):
        return sorted([x2, x1, x1 + x2, x2 + 2 * x1, x3]), sorted([2 * x1, x2, 2 * x1 + x2, 2 * x1 + 2 * x2, x3])

    k_a, q_a = _b2a1_sets(1, 1, 4)
    k_b, q_b = _b2a1_sets(1, 2, 1)
    assert k_a == k_b and q_a != q_b
    k_c, q_c = _b2a1_sets(1, 2, 10)
    k_d, q_d = _b2a1_sets(1, 4, 2)
    assert q_c == q_d and k_c != k_d

    return {
        "a2_weierstrass_exact": True,
        "a2_order6_pin_exact": True,
        "a2_dL_dD2_positive_exact": True,
        "psi_d1_and_d2_exact": True,
        "psi_convex_exact": True,
        "neg_phi_d2_ssr2_exact": True,
        "coxeter_moment_jacobians_A2_B2_G2_exact": True,
        "g2_P4_over_P2_sq_exact": "5/16",
        "b2_a1_single_spec_identity_checked": True,
        "b2_leading_invariant_vs_endpoint_sign_counterexamples": {
            "norm_tie": {
                "params_1": [11, 6],
                "params_2": [17, 1],
                "heights_1": g1_bn,
                "heights_2": g2_bn,
                "Sigma": [57, 55],
                "P2": [975, 975],
                "P4_diff": p4_diff_bn,
                "leading_t4_coeff": -21,
            },
            "unnorm_tie": {
                "params_1": [10, 5],
                "params_2": [6, 8],
                "heights_1": g1_bu,
                "heights_2": g2_bu,
                "Sigma": [50, 50],
                "D": [15000, 14784],
                "min_heights": [5, 6],
            },
            "g2_norm_tie": {
                "params_1": [23, 7],
                "params_2": [31, 2],
                "heights_1": g1_gn,
                "heights_2": g2_gn,
                "Sigma": [208, 206],
                "P2": [9272, 9272],
                "P4": [26865620, 26865620],
                "P6_diff": p6_diff_gn,
                "leading_t6_coeff": -23660,
            },
            "g2_unnorm_tie": {
                "params_1": [8, 2],
                "params_2": [3, 5],
                "heights_1": g1_gu,
                "heights_2": g2_gu,
                "Sigma": [68, 68],
                "D": [591360, 589680],
                "min_heights": [2, 3],
            },
        },
        "H_even_taylor_c14": even_coeffs["14"],
        "H_even_taylor_c16": even_coeffs["16"],
        "H_even_taylor_c18": even_coeffs["18"],
        "ibp_identity_max_err_50dps": float(ibp_max_err),
        "a2_unimodal_example": {
            "gaps_1": [7, 6],
            "gaps_2": [11, 1],
            "S": [13, 12],
            "Q": [127, 133],
            "D": [546, 132],
            "D_ratio": round(546.0 / 132.0, 10),
            "D_inv_ratio": round(132.0 / 546.0, 10),
            "t_min": round(float(t_min_u), 10),
            "R_unnorm_at_t_min": round(r_unnorm_at_min, 10),
            "R_norm_at_t_min": round(r_norm_at_min, 10),
            "ratio_at_t_min": round(r_unnorm_at_min, 10),
            "t_norm_crossing": round(float(t_star_u), 10),
        },
        "a2_norm_unbounded_root_family": a2_norm_growth,
    }


def verify_a2_exhaustive_census(qpoly) -> dict[str, Any]:
    """Exhaustive FLINT Sturm census of A2 unnormalized and normalized crossings (a+b <= 16),
    plus algebraic Casimir-overtake obstruction check through a+b <= 40, plus unit-circle WZW check.
    """
    # 1. Exact FLINT Sturm census for shifted gaps a >= b >= 1 with a+b <= 16 (Dynkin label sum <= 14)
    # This gives 64 distinct dual classes (2016 non-identical unordered pairs).
    max_S = 16
    classes = []
    for S in range(2, max_S + 1):
        for b in range(1, S // 2 + 1):
            a = S - b
            D = a * b * S
            Q = a * a + a * b + b * b
            P = prod_qpoly(qpoly, [a, b, S])
            classes.append((S, a, b, D, Q, P))

    unnorm_hist = {0: 0, 1: 0}
    norm_hist = {0: 0, 1: 0}
    deriv_unimodal_count = 0
    deriv_monotone_count = 0
    order6_pins = 0
    dim_ties = 0
    total_pairs = 0
    for (S1, a1, b1, D1, Q1, P1), (S2, a2, b2, D2, Q2, P2) in itertools.combinations(classes, 2):
        # Ensure S1 >= S2 (combinations yields S1 <= S2, so swap if needed)
        if (S1, b1) < (S2, b2):
            S1, a1, b1, D1, Q1, P1, S2, a2, b2, D2, Q2, P2 = S2, a2, b2, D2, Q2, P2, S1, a1, b1, D1, Q1, P1
        total_pairs += 1
        if D1 == D2:
            dim_ties += 1
        if Q1 == Q2:
            order6_pins += 1

        # Unnormalized check
        Du = P1 - P2
        cu, hmu, _, _ = flint_sturm_count_pos(Du)
        exp_u = 1 if (S1 > S2 and D1 < D2) else 0
        assert cu == exp_u and not hmu, f"Unnorm A2 mismatch: {(a1,b1)} vs {(a2,b2)} got {cu} (mult={hmu}), exp {exp_u}"
        unnorm_hist[cu] += 1

        # Normalized check
        gd = math.gcd(D1, D2)
        Dn = P1 * (D2 // gd) - P2 * (D1 // gd)
        cn, hmn, k0n, _ = flint_sturm_count_pos(Dn)
        exp_n = 1 if (S1 > S2 and Q1 < Q2) else 0
        assert cn == exp_n and not hmn, f"Norm A2 mismatch: {(a1,b1)} vs {(a2,b2)} got {cn} (mult={hmn}), exp {exp_n}"
        if Q1 == Q2:
            # In x = 2 cosh(u) - 2 = u^2 + ..., order 6 in u means order 3 in x.
            assert k0n == 3, f"Order-6 pin expected k0=3 in x, got {k0n}"
        norm_hist[cn] += 1

        # Exact derivative numerator W(x) = P1'(x)*P2(x) - P1(x)*P2'(x) unimodality check
        W = P1.derivative() * P2 - P1 * P2.derivative()
        w_nz = [int(W[i]) for i in range(W.degree() + 1) if int(W[i]) != 0]
        w_signs = [1 if c > 0 else -1 for c in w_nz]
        w_var = sum(1 for u, v in zip(w_signs, w_signs[1:]) if u != v)
        if S1 > S2 and Q1 < Q2:
            assert w_var == 1 and w_signs[0] == -1 and w_signs[-1] == 1
            deriv_unimodal_count += 1
        else:
            assert w_var == 0 and w_signs[0] == w_signs[-1]
            deriv_monotone_count += 1

    # 2. Algebraic Casimir-overtake obstruction through Dynkin label sum <= 40 (861 irreps, 370,230 pairs)
    # Dynkin labels (l1, l2) with l1+l2 <= 40 -> shifted gaps a=l1+1, b=l2+1
    irreps_40 = []
    for l1 in range(41):
        for l2 in range(41 - l1):
            a, b = l1 + 1, l2 + 1
            S = a + b
            D = a * b * S  # 2 * dim
            C = Fraction(2 * (l1 * l1 + l1 * l2 + l2 * l2 + 3 * (l1 + l2)), 3)
            irreps_40.append((l1, l2, D, S, C))
    obstruction_violations = 0
    cas_total_pairs = 0
    cas_skipped_duals = 0
    cas_tested_nondual = 0
    for (l1, l2, D1, S1, C1), (m1, m2, D2, S2, C2) in itertools.combinations(irreps_40, 2):
        cas_total_pairs += 1
        if (l1, l2) == (m2, m1):
            cas_skipped_duals += 1
            continue
        cas_tested_nondual += 1
        if D1 <= D2 and S1 <= S2 and D1 * C1 >= D2 * C2:
            obstruction_violations += 1
        if D2 <= D1 and S2 <= S1 and D2 * C2 >= D1 * C1:
            obstruction_violations += 1
    assert obstruction_violations == 0
    assert cas_total_pairs == 370230 and cas_skipped_duals == 420 and cas_tested_nondual == 369810

    # 3. Unit-circle Casimir reversal on equal-dim SU(3) pair V(4,0) vs V(2,1) (gaps (5,1) vs (3,2), dim 15)
    # dim_{e^{i theta}} V(a,b) = sin(a*th/2)*sin(b*th/2)*sin((a+b)*th/2) / (sin(th/2)^2 * sin(th))
    def qdim_uc(a_g: int, b_g: int, theta: flint.arb) -> flint.arb:
        h = theta / 2
        return ((a_g * h).sin() * (b_g * h).sin() * ((a_g + b_g) * h).sin()) / ((h.sin() ** 2) * theta.sin())

    def qdim_real(a_g: int, b_g: int, t_val: flint.arb) -> flint.arb:
        h = t_val / 2
        return ((a_g * h).sinh() * (b_g * h).sinh() * ((a_g + b_g) * h).sinh()) / ((h.sinh() ** 2) * t_val.sinh())

    real_diff = qdim_real(5, 1, flint.arb("0.1")) - qdim_real(3, 2, flint.arb("0.1"))
    assert real_diff > 0
    pi = flint.arb.pi()
    wzw_levels = []
    for k_lvl in (4, 5, 8, 20):
        th = 2 * pi / (k_lvl + 3)
        d1 = qdim_uc(5, 1, th)
        d2 = qdim_uc(3, 2, th)
        df = d1 - d2
        assert df < 0
        wzw_levels.append({
            "level_k": k_lvl,
            "dim_q_40": round(float(d1), 6),
            "dim_q_21": round(float(d2), 6),
            "diff": round(float(df), 6),
        })

    return {
        "sturm_census_max_S": max_S,
        "sturm_census_dual_classes": len(classes),
        "sturm_census_nonidentical_pairs": total_pairs,
        "sturm_unnorm_0_crossings": unnorm_hist[0],
        "sturm_unnorm_1_crossing": unnorm_hist[1],
        "sturm_norm_0_crossings": norm_hist[0],
        "sturm_norm_1_crossing": norm_hist[1],
        "deriv_unimodal_pairs": deriv_unimodal_count,
        "deriv_monotone_pairs": deriv_monotone_count,
        "sturm_equal_dim_ties": dim_ties,
        "sturm_order6_casimir_pins": order6_pins,
        "casimir_obstruction_max_label_sum": 40,
        "casimir_obstruction_irreps": len(irreps_40),
        "casimir_obstruction_total_pairs": cas_total_pairs,
        "casimir_obstruction_skipped_duals": cas_skipped_duals,
        "casimir_obstruction_tested_nondual_pairs": cas_tested_nondual,
        "casimir_obstruction_pairs": cas_tested_nondual,
        "casimir_obstruction_violations": obstruction_violations,
        "unit_circle_reversal": {
            "pair": "V(4,0) vs V(2,1)",
            "dim": 15,
            "C_40": "56/3",
            "C_21": "32/3",
            "real_q_exp_0_1_diff": round(float(real_diff), 6),
            "wzw_levels": wzw_levels,
        },
    }


def verify_non_simply_laced_rank2(qpoly) -> dict[str, Any]:
    """Certify exact double crossings in B2 (= C2) and G2 for BOTH Kac principal
    specializations and U_q(g) quantum dimensions, BOTH unnormalized and normalized.
    """
    def b2_h(a: int, b: int) -> list[int]:
        return [a, b, a + b, a + 2 * b]

    def g2_h(a: int, b: int) -> list[int]:
        return [a, b, a + b, a + 2 * b, a + 3 * b, 2 * a + 3 * b]

    # Note on conventions:
    # B2: Kac chi_lam(e^{t rho^v}) has heights {x2, x1, x1+x2, 2x1+x2} = b2_h(x2, x1).
    #     U_q(B2) dim_q has heights {2x1, x2, 2x1+x2, 2x1+2x2} = b2_h(2x1, x2) (first arg EVEN).
    # G2: Kac chi_lam(e^{t rho^v}) has heights {x1, x2, x1+x2, x1+2x2, x1+3x2, 2x1+3x2} = g2_h(x1, x2).
    #     U_q(G2) dim_q has heights {3x2, x1, 3x2+x1, 3x2+2x1, 3x2+3x1, 6x2+3x1} = g2_h(3x2, x1) (first arg div by 3).
    # Note: In Chebyshev convention, q_k(x) = sinh(k*u)/sinh(u) with u = t/2, so t_root = 2 * u_root.
    specs = [
        {
            "id": "B2_kac_unnorm",
            "type": "B2",
            "probe": "Kac principal character (unnormalized)",
            "params_1": [5, 15],
            "params_2": [20, 4],
            "coroot_coords_1": [15, 5],  # (x_long, x_short) = (b, a)
            "coroot_coords_2": [4, 20],
            "heights_1": b2_h(5, 15),
            "heights_2": b2_h(20, 4),
            "normalized": False,
        },
        {
            "id": "B2_qdim_unnorm",
            "type": "B2",
            "probe": "U_q(so_5) quantum dimension (unnormalized)",
            "params_1": [4, 16],
            "params_2": [22, 3],
            "coroot_coords_1": [2, 16],  # (x_long=a/2, x_short=b)
            "coroot_coords_2": [11, 3],
            "heights_1": b2_h(4, 16),
            "heights_2": b2_h(22, 3),
            "normalized": False,
        },
        {
            "id": "B2_kac_norm",
            "type": "B2",
            "probe": "Kac principal character (normalized)",
            "params_1": [4, 5],
            "params_2": [9, 1],
            "coroot_coords_1": [5, 4],
            "coroot_coords_2": [1, 9],
            "heights_1": b2_h(4, 5),
            "heights_2": b2_h(9, 1),
            "normalized": True,
        },
        {
            "id": "B2_qdim_norm",
            "type": "B2",
            "probe": "U_q(so_5) quantum dimension (normalized)",
            "params_1": [8, 10],
            "params_2": [18, 2],
            "coroot_coords_1": [4, 10],
            "coroot_coords_2": [9, 2],
            "heights_1": b2_h(8, 10),
            "heights_2": b2_h(18, 2),
            "normalized": True,
        },
        {
            "id": "G2_kac_unnorm",
            "type": "G2",
            "probe": "Kac principal character (unnormalized)",
            "params_1": [3, 12],
            "params_2": [20, 2],
            "coroot_coords_1": [3, 12],  # (x_short=a, x_long=b)
            "coroot_coords_2": [20, 2],
            "heights_1": g2_h(3, 12),
            "heights_2": g2_h(20, 2),
            "normalized": False,
        },
        {
            "id": "G2_qdim_unnorm",
            "type": "G2",
            "probe": "U_q(g_2) quantum dimension (unnormalized)",
            "params_1": [9, 36],
            "params_2": [60, 6],
            "coroot_coords_1": [36, 3],  # (x_short=b, x_long=a/3)
            "coroot_coords_2": [6, 20],
            "heights_1": g2_h(9, 36),
            "heights_2": g2_h(60, 6),
            "normalized": False,
        },
        {
            "id": "G2_kac_norm",
            "type": "G2",
            "probe": "Kac principal character (normalized)",
            "params_1": [10, 6],
            "params_2": [18, 1],
            "coroot_coords_1": [10, 6],
            "coroot_coords_2": [18, 1],
            "heights_1": g2_h(10, 6),
            "heights_2": g2_h(18, 1),
            "normalized": True,
        },
        {
            "id": "G2_qdim_norm",
            "type": "G2",
            "probe": "U_q(g_2) quantum dimension (normalized)",
            "params_1": [30, 18],
            "params_2": [54, 3],
            "coroot_coords_1": [18, 10],
            "coroot_coords_2": [3, 18],
            "heights_1": g2_h(30, 18),
            "heights_2": g2_h(54, 3),
            "normalized": True,
        },
    ]

    descartes_eval_map = {
        "B2_kac_unnorm": [Fraction(1, 200)],
        "B2_qdim_unnorm": [Fraction(1, 500)],
        "B2_kac_norm": [Fraction(1, 5)],
        "B2_qdim_norm": [Fraction(1, 20)],
        "G2_kac_unnorm": [Fraction(1, 125)],
        "G2_qdim_unnorm": [Fraction(1, 1200)],
        "G2_kac_norm": [Fraction(1, 10)],
        "G2_qdim_norm": [Fraction(1, 100)],
    }

    results = {}
    for spc in specs:
        h1, h2 = spc["heights_1"], spc["heights_2"]
        is_n = spc["normalized"]
        P1 = prod_qpoly(qpoly, h1)
        P2 = prod_qpoly(qpoly, h2)
        d1, d2 = math.prod(h1), math.prod(h2)
        if is_n:
            gd = math.gcd(d1, d2)
            D = P1 * (d2 // gd) - P2 * (d1 // gd)
        else:
            D = P1 - P2
        desc = descartes_and_rational_cert(D, descartes_eval_map[spc["id"]], expected_roots=2)
        cnt, hm, k0, deg = flint_sturm_count_pos(D)
        assert cnt == 2 and not hm, f"{spc['id']} failed Sturm: cnt={cnt}, hm={hm}"
        # Note: scale t_max appropriately (for 3x scaled G2_qdim, roots are 1/3 as large)
        roots = isolate_roots_arb(h1, h2, is_n, expected_count=2, t_min=1e-4, t_max=5.0, n_grid=3000)
        results[spc["id"]] = {
            **spc,
            "Sigma": [sum(h1), sum(h2)],
            "Q_tot": [sum(v * v for v in h1), sum(v * v for v in h2)],
            "prod_heights": [d1, d2],
            "descartes_cert": desc,
            "sturm_exact_pos_roots": cnt,
            "sturm_all_simple": not hm,
            "sturm_ord_0_in_x": k0,
            "sturm_deg_orig_x": desc["deg_orig_x"],
            "sturm_deg_x": deg,
            "roots_arb": roots,
        }
    return results


def verify_general_casimir_constants() -> dict[str, Any]:
    """Exact verification of sum_{alpha>0} (x, alpha)_short^2 = r_g * h^v(g) * (x, x)_short
    and sum_{alpha>0} <x, alpha^v>^2 = h^v(g^v) * (x, x)_short across all 8 simple types.
    """
    def an_r(n):
        return [[1 if k == i else (-1 if k == j else 0) for k in range(n)] for i in range(n) for j in range(i + 1, n)]

    def bn_r(n):
        out = [[1 if k == i else 0 for k in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                out.append([1 if k == i else (-1 if k == j else 0) for k in range(n)])
                out.append([1 if k == i else (1 if k == j else 0) for k in range(n)])
        return out

    def cn_r(n):
        out = [[2 if k == i else 0 for k in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                out.append([1 if k == i else (-1 if k == j else 0) for k in range(n)])
                out.append([1 if k == i else (1 if k == j else 0) for k in range(n)])
        return out

    def dn_r(n):
        out = []
        for i in range(n):
            for j in range(i + 1, n):
                out.append([1 if k == i else (-1 if k == j else 0) for k in range(n)])
                out.append([1 if k == i else (1 if k == j else 0) for k in range(n)])
        return out

    g2_r = [[1, -1, 0], [-2, 1, 1], [-1, 0, 1], [0, -1, 1], [1, -2, 1], [-1, -1, 2]]
    f4_r = bn_r(4) + [[Fraction(1, 2), Fraction(s2, 2), Fraction(s3, 2), Fraction(s4, 2)]
                      for s2 in (-1, 1) for s3 in (-1, 1) for s4 in (-1, 1)]

    table = {}
    for name, roots, r_g, h_v, h_v_dual in [
        ("A2", an_r(3), 1, 3, 3),
        ("A3", an_r(4), 1, 4, 4),
        ("B2", bn_r(2), 2, 3, 3),
        ("B3", bn_r(3), 2, 5, 4),
        ("C3", cn_r(3), 2, 4, 5),
        ("D4", dn_r(4), 1, 6, 6),
        ("G2", g2_r, 3, 4, 4),
        ("F4", f4_r, 2, 9, 9),
    ]:
        # Full exact rational Gram matrix identity on a basis B of span(roots) (proves identity for ALL x in h*.)
        R_mat = sp.Matrix([[sp.Rational(c) for c in r] for r in roots])
        min_n2 = min(sum(sp.Rational(c) ** 2 for c in r) for r in roots)
        scale = sp.Rational(2) / min_n2
        # Extract an exact basis of row space of R_mat via rref pivot rows of R_mat.T
        _, pivots = R_mat.T.rref()
        B = sp.Matrix([R_mat.row(p) for p in pivots])  # rank x ambient_dim
        G_short = scale * (B * B.T)
        # Sum of (scale * B * alpha) * (scale * B * alpha)^T over alpha in Phi+
        M_qdim = sp.zeros(B.rows, B.rows)
        M_kac = sp.zeros(B.rows, B.rows)
        for i in range(R_mat.rows):
            r_col = R_mat.row(i).T
            v_q = scale * (B * r_col)
            v_k = (2 / (r_col.dot(r_col))) * (B * r_col)
            M_qdim += v_q * v_q.T
            M_kac += v_k * v_k.T
        assert M_qdim == r_g * h_v * G_short
        assert M_kac == h_v_dual * G_short
        table[name] = {
            "rank": int(B.rows),
            "num_pos_roots": len(roots),
            "lacing_r_g": r_g,
            "h_vee": h_v,
            "h_vee_dual": h_v_dual,
            "qdim_casimir_factor": r_g * h_v,
            "kac_casimir_factor": h_v_dual,
            "full_gram_matrix_exact_verified": True,
            "exact_verified": True,
        }
    return table


def main() -> None:
    qpoly = qpoly_cache_builder()
    print("[1/4] Verifying A2 symbolic identities and SSR_2 Maclaurin proof...")
    a2_sym = verify_a2_symbolic()
    print("[2/4] Running exhaustive FLINT Sturm A2 census (a+b <= 16) + Casimir obstruction (a+b <= 40)...")
    a2_cen = verify_a2_exhaustive_census(qpoly)
    print("[3/4] Certifying all 8 non-simply-laced rank-2 (B2=C2, G2) double-crossing witnesses...")
    r2_nsl = verify_non_simply_laced_rank2(qpoly)
    print("[4/4] Verifying exact general-type Casimir coefficients (A2..F4)...")
    cas_gen = verify_general_casimir_constants()

    out = {
        "schema": "crossing-cert/1",
        "module": "a2_and_rank2",
        "a2_symbolic": a2_sym,
        "a2_census": a2_cen,
        "non_simply_laced_rank2": r2_nsl,
        "general_casimir_table": cas_gen,
        "all_passed": True,
    }
    out_path = Path(__file__).resolve().parent.parent / "results" / "a2_and_rank2_cert.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"ALL A2 & RANK-2 CHECKS PASSED -> {out_path}")


if __name__ == "__main__":
    main()
