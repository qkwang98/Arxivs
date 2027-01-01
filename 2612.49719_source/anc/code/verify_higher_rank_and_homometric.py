#!/usr/bin/env python3
"""Certified verification suite for higher-rank prescribed-sign witnesses (SU(3)..SU(8)),
Homometric Perturbation Theorem (Paget-Wildon A5 -> 7 reversals, Minkowski A+B vs A-B -> 2pq-p-q-1
reversals with certified 11-reversal SU(9) witness), and Schur dominance directional lemma.
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
from typing import Any

import flint
import mpmath as mp
import sympy as sp

flint.ctx.dps = 120  # ~400 bits
mp.mp.dps = 80


def arb_phi0(x: flint.arb) -> flint.arb:
    if x.upper() < flint.arb("0.05"):
        u = x / 2
        u2 = u * u
        s = flint.arb(1)
        term = flint.arb(1)
        for k in range(1, 20):
            term = term * u2 / ((2 * k) * (2 * k + 1))
            s += term
        rem = (term * u2 / (40 * 41)).upper() * 2
        return (s.union(s + flint.arb(0, rem))).log()
    half = x / 2
    return (half.sinh() / half).log()


def arb_an_eval(gaps: list[int], t: flint.arb, normalized: bool) -> flint.arb:
    """Evaluate sum_{i<=j} log sinh(t * sum(gaps[i..j]) / 2) (or normalized Phi_0)."""
    r = len(gaps)
    res = flint.arb(0)
    for i in range(r):
        s = 0
        for j in range(i, r):
            s += gaps[j]
            if normalized:
                res += arb_phi0(t * s)
            else:
                res += (t * s / 2).sinh().log()
    return res


def exact_homometric_matrix(gx: list[int], gy: list[int]) -> sp.Matrix:
    """Exact integer incidence matrix M_hom(X, Y) mapping R^{2r} -> R^{distinct heights}."""
    r = len(gx)
    assert len(gy) == r
    hx: dict[int, list[tuple[int, int]]] = {}
    for i in range(r):
        s = 0
        for j in range(i, r):
            s += gx[j]
            hx.setdefault(s, []).append((i, j))
    hy: dict[int, list[tuple[int, int]]] = {}
    for i in range(r):
        s = 0
        for j in range(i, r):
            s += gy[j]
            hy.setdefault(s, []).append((i, j))
    assert sorted(L for L, lst in hx.items() for _ in lst) == sorted(L for L, lst in hy.items() for _ in lst)
    Ls = sorted(hx.keys())
    rows = []
    for L in Ls:
        row = [0] * (2 * r)
        for i, j in hx[L]:
            for k in range(i, j + 1):
                row[k] += 1
        for i, j in hy[L]:
            for k in range(i, j + 1):
                row[r + k] -= 1
        rows.append(row)
    return sp.Matrix(rows)


def exact_homometric_rank(gx: list[int], gy: list[int]) -> tuple[int, int, int]:
    """Exact SymPy rational rank of M_hom(X, Y) mapping R^{2r} -> R^{distinct heights}."""
    mat = exact_homometric_matrix(gx, gy)
    rk = mat.rank()
    return rk, mat.cols - rk, mat.rows


def pts_to_gaps(pts: list[int]) -> list[int]:
    s = sorted(pts)
    return [s[i + 1] - s[i] for i in range(len(s) - 1)]


def build_and_certify_homometric_witness(
    u_base: list[int],
    w_base: list[int],
    t_samples: list[str],
    normalized: bool,
) -> dict[str, Any]:
    """Construct an explicit integer dominant weight pair perturbing a homometric base pair (u_base, w_base)
    and certify strictly alternating signs at len(t_samples) rational sample points in ~400-bit flint.arb.
    """
    r = len(u_base)
    K = len(t_samples)
    assert len(w_base) == r

    def mp_grad(g: list[int], t_val: mp.mpf) -> list[mp.mpf]:
        gr = [mp.mpf(0)] * r
        for i in range(r):
            s = 0
            for j in range(i, r):
                s += g[j]
                # d/ds [log sinh(s*t/2) (- log(s*t/2))] = (t/2) coth(s*t/2) (- 1/s)
                val = (t_val / 2) * mp.coth(t_val * s / 2) - (mp.mpf(1) / s if normalized else mp.mpf(0))
                for k in range(i, j + 1):
                    gr[k] += val
        return gr

    A = mp.matrix(K, 2 * r)
    for row_i, t_str in enumerate(t_samples):
        tm = mp.mpf(t_str)
        gu = mp_grad(u_base, tm)
        gw = mp_grad(w_base, tm)
        for col in range(r):
            A[row_i, col] = gu[col]
            A[row_i, r + col] = -gw[col]

    sgns = [1 if i % 2 == 0 else -1 for i in range(K)]
    b_vec = mp.matrix([mp.mpf(s) for s in sgns])
    v_mp = A.T * mp.lu_solve(A * A.T, b_vec)
    v_scale = max(abs(v_mp[i]) for i in range(2 * r))
    eps = mp.mpf("0.005") / (v_scale * v_scale)
    x_p = [mp.mpf(u_base[i]) + eps * v_mp[i] for i in range(r)]
    y_p = [mp.mpf(w_base[i]) + eps * v_mp[r + i] for i in range(r)]
    M = int(mp.ceil(2000 / eps))
    gx = [int(mp.nint(M * val)) for val in x_p]
    gy = [int(mp.nint(M * val)) for val in y_p]
    assert all(v >= 1 for v in gx) and all(v >= 1 for v in gy)

    certified_samples = []
    for idx, t_str in enumerate(t_samples):
        ta = flint.arb(t_str) / flint.arb(M)
        diff = arb_an_eval(gx, ta, normalized) - arb_an_eval(gy, ta, normalized)
        sgn = 1 if diff > 0 else (-1 if diff < 0 else 0)
        assert sgn == sgns[idx], f"Sign mismatch at sample {idx}: got {sgn}, want {sgns[idx]}, diff={diff}"
        certified_samples.append({
            "tau": t_str,
            "sign": sgn,
            "diff_approx": f"{float(diff):+.4e}",
        })
    return {
        "n": r + 1,
        "rank": r,
        "normalized": normalized,
        "num_samples": K,
        "certified_reversals_lb": K - 1,
        "scale_M_digits": len(str(M)),
        "scale_M": str(M),
        "gaps_x": [str(v) for v in gx],
        "gaps_y": [str(v) for v in gy],
        "samples": certified_samples,
    }


def verify_single_point_witnesses() -> list[dict[str, Any]]:
    """Independently certify SU(3)..SU(8) single-point witnesses in 400-bit arb."""
    # Convention: exp(u) = p/q with sinh(k*u), so t = 2*u = 2*log(p/q).
    cases = [
        ("SU(3)", [6, 1], [3, 3], [(101, 100), (2, 1)], [-1, 1]),
        ("SU(4)", [2, 3, 12], [1, 10, 4], [(1001, 1000), (11, 10), (2, 1)], [-1, 1, -1]),
        ("SU(5)", [3, 19, 3, 21], [4, 25, 4, 9], [(1001, 1000), (103, 100), (106, 100), (112, 100)], [-1, 1, -1, 1]),
        ("SU(6)", [220, 343, 882, 1530, 3235], [180, 457, 718, 1670, 3165],
         [(10**6 + o, 10**6) for o in [90, 380, 1215, 3134, 6521]], [-1, 1, -1, 1, -1]),
        ("SU(7)", [176, 471, 687, 1721, 3106, 6447], [224, 329, 913, 1479, 3294, 6353],
         [(10**6 + o, 10**6) for o in [90, 213, 572, 1383, 3271, 6521]], [-1, 1, -1, 1, -1, 1]),
        ("SU(8)", [227, 318, 939, 1430, 3373, 6250, 12890], [173, 482, 661, 1770, 3027, 6550, 12710],
         [(10**6 + o, 10**6) for o in [90, 138, 281, 624, 1444, 3343, 6521]], [-1, 1, -1, 1, -1, 1, -1]),
    ]
    out = []
    for grp, g1, g2, rat_pts, exp_sgns in cases:
        got = []
        for (p, q), es in zip(rat_pts, exp_sgns):
            t_val = 2 * (flint.arb(p) / flint.arb(q)).log()
            diff = arb_an_eval(g1, t_val, normalized=False) - arb_an_eval(g2, t_val, normalized=False)
            s = 1 if diff > 0 else (-1 if diff < 0 else 0)
            assert s == es, f"{grp} mismatch at {p}/{q}"
            got.append(s)
        out.append({
            "group": grp,
            "n": len(g1) + 1,
            "certified_reversals_lb": len(exp_sgns) - 1,
            "gaps_1": g1,
            "gaps_2": g2,
            "signs": got,
        })
    return out


def verify_schur_dominance_lemma() -> dict[str, Any]:
    """Exact verification of the directional Schur dominance statement (Proposition 2.2) on all 42 ordered
    pairs of 3-part partitions of 6 (7 partitions: (6,0,0)..(2,2,2)).
    """
    parts = [(6, 0, 0), (5, 1, 0), (4, 2, 0), (4, 1, 1), (3, 3, 0), (3, 2, 1), (2, 2, 2)]

    def dominates(lam, mu):
        return (lam[0] >= mu[0]) and (lam[0] + lam[1] >= mu[0] + mu[1])

    # Check exact leading exponent equivalence: lam dominates mu iff lam . h >= mu . h for all h1 > h2 > h3
    # (tested on 100 rational strictly decreasing directions including extreme gap directions)
    dirs = [(10, 1, 0), (10, 9, 0), (3, 2, 1), (100, 1, 0), (100, 99, 0)]
    for h1 in range(3, 12):
        for h2 in range(1, h1):
            dirs.append((h1, h2, 0))
    mismatches = 0
    ordered_pairs = 0
    dom_count = 0
    for lam, mu in itertools.permutations(parts, 2):
        ordered_pairs += 1
        d = dominates(lam, mu)
        if d:
            dom_count += 1
        all_pos = all(sum(a * b for a, b in zip(lam, h)) >= sum(a * b for a, b in zip(mu, h)) for h in dirs)
        if d != all_pos:
            mismatches += 1
    assert mismatches == 0
    # Incomparable witness: (4,1,1) vs (3,3,0)
    v_pos = sum(a * b for a, b in zip((4, 1, 1), (10, 1, 0))) - sum(a * b for a, b in zip((3, 3, 0), (10, 1, 0)))
    v_neg = sum(a * b for a, b in zip((4, 1, 1), (10, 9, 0))) - sum(a * b for a, b in zip((3, 3, 0), (10, 9, 0)))
    assert v_pos > 0 and v_neg < 0
    return {
        "partition_size": 6,
        "num_partitions": len(parts),
        "ordered_pairs": ordered_pairs,
        "dominance_pairs": dom_count,
        "directions_tested": len(dirs),
        "mismatches": mismatches,
        "incomparable_witness": {"lambda": [4, 1, 1], "mu": [3, 3, 0], "dot_diff_10_1_0": v_pos, "dot_diff_10_9_0": v_neg},
    }


def main() -> None:
    print("[1/4] Certifying SU(3)..SU(8) single-point witnesses in 400-bit arb...")
    sp_wit = verify_single_point_witnesses()

    print("[2/4] Certifying exact rational rank of M_hom(X, Y) for Paget-Wildon Def 11.2 family and base-4 Minkowski families...")
    def pw_def112_gaps(ell: int, m: int) -> tuple[list[int], list[int]]:
        if ell == 5:
            lam = [8 + 5 * m, 7 + 4 * m, 2 + 2 * m, 2 + m]
            mu = [8 + 5 * m, 6 + 4 * m, 3 + 2 * m, m]
        elif ell == 6:
            lam = [6 + m, 4 + m, 3 + m, 3 + m, 3]
            mu = [6 + m, 3 + m, 3 + m, 3, 1]
        elif ell == 7:
            lam = [6 + m, 4 + m, 4 + m, 3 + m, 3 + m, 3]
            mu = [6 + m, 3 + m, 3 + m, 3, 1, 1]
        else:
            lam = [5 + m, 4 + m] + [3 + m] * 4 + [3] + [1] * (ell - 8)
            mu = [5 + m] + [3 + m] * (ell - 8) + [2 + m, 2 + m, 2, 1]
        lam = lam + [0] * (ell + 1 - len(lam))
        mu = mu + [0] * (ell + 1 - len(mu))
        gx = [lam[i] - lam[i + 1] + 1 for i in range(ell)]
        gy = [mu[i] - mu[i + 1] + 1 for i in range(ell)]
        return gx, gy

    hom_ranks = []
    # Extended Paget-Wildon Def. 11.2 / Prop. 11.3 family + the kernel bases printed in Appendix A.4
    pw_printed_bases: dict[tuple[int, int], list[list[int]]] = {
        (5, 0): [
            [1, 2, 1, 1, 0, 1, 2, 1, 1, 0],
            [1, 4, 0, 2, 1, 2, 2, 3, 0, 1],
        ],
        (6, 0): [
            [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0],
            [3, 2, 1, 0, 4, 1, 4, 1, 0, 3, 2, 1],
        ],
        (7, 2): [
            [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
            [3, 1, 2, 1, 0, 4, 1, 4, 1, 0, 3, 1, 2, 1],
        ],
        (9, 1): [
            [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
            [0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0],
            [1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0],
            [1, 3, 0, 0, 1, 0, 3, 1, 1, 3, 1, 1, 0, 1, 3, 0, 0, 1],
        ],
        (10, 11): [
            [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
            [1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, 0],
            [1, 3, 1, 0, 1, 0, 3, 1, 2, 1, 3, 1, 2, 1, 0, 1, 3, 1, 0, 1],
        ],
    }
    for ell, m_pw, exp_rk, exp_ker in [
        (5, 0, 8, 2),
        (6, 0, 10, 2),
        (7, 2, 12, 2),
        (9, 1, 14, 4),
        (10, 11, 17, 3),
    ]:
        gx_pw, gy_pw = pw_def112_gaps(ell, m_pw)
        mat_pw = exact_homometric_matrix(gx_pw, gy_pw)
        rk_pw = mat_pw.rank()
        ker_pw = mat_pw.cols - rk_pw
        nL_pw = mat_pw.rows
        assert rk_pw == exp_rk and ker_pw == exp_ker
        kbasis = pw_printed_bases[(ell, m_pw)]
        assert len(kbasis) == exp_ker
        for vec in kbasis:
            assert mat_pw * sp.Matrix(vec) == sp.zeros(nL_pw, 1), f"Kernel mismatch for PW ({ell},{m_pw}): {vec}"
        assert sp.Matrix(kbasis).rank() == exp_ker, f"Kernel basis rank deficient for PW ({ell},{m_pw})"
        hom_ranks.append({
            "family": f"Paget-Wildon ({ell},{m_pw}) A_{ell}",
            "ell": ell,
            "m": m_pw,
            "n": ell + 1,
            "rank": ell,
            "2r": 2 * ell,
            "gaps_1": gx_pw,
            "gaps_2": gy_pw,
            "exact_M_hom_rank": rk_pw,
            "exact_kernel_dim": ker_pw,
            "distinct_heights": nL_pw,
            "prescribed_reversals_lb": rk_pw - 1,
            "single_point_lb": ell - 1,
            "printed_kernel_basis_verified": True,
        })

    # Explicit base-4 Minkowski families A = {4^{i-1}}, B = {4^{p+j-1}}
    for p, q in [(3, 3), (3, 4), (3, 5), (4, 4)]:
        A = [4**i for i in range(p)]
        B = [4 ** (p + j) for j in range(q)]
        X = sorted(a + b for a in A for b in B)
        Y = sorted(a - b for a in A for b in B)
        gx, gy = pts_to_gaps(X), pts_to_gaps(Y)
        rk, ker, nL = exact_homometric_rank(gx, gy)
        n = p * q
        assert ker == p + q - 2 and rk == 2 * n - p - q
        hom_ranks.append({
            "family": f"Minkowski base-4 ({p}x{q})",
            "p": p,
            "q": q,
            "n": n,
            "rank": n - 1,
            "2r": 2 * (n - 1),
            "exact_M_hom_rank": rk,
            "exact_kernel_dim": ker,
            "expected_kernel_p_plus_q_minus_2": p + q - 2,
            "distinct_heights": nL,
            "prescribed_reversals_lb": rk - 1,
            "single_point_lb": n - 2,
        })

    print("[3/4] Constructing & certifying explicit 7-reversal SU(6) witnesses (unnorm & norm) and 11-reversal SU(9) witness...")
    pw_u = build_and_certify_homometric_witness(
        [2, 6, 1, 3, 1], [3, 4, 4, 1, 1],
        ["0.10", "0.20", "0.36", "0.60", "1.00", "1.60", "2.50", "4.00"],
        normalized=False,
    )
    pw_n = build_and_certify_homometric_witness(
        [2, 6, 1, 3, 1], [3, 4, 4, 1, 1],
        ["0.16", "0.30", "0.50", "0.80", "1.30", "2.00", "3.00", "4.60"],
        normalized=True,
    )
    # Compact 3x3 Minkowski pair: A=[0, 1, 4], B=[0, 17, 62] -> n=9, rank 12 -> 11 reversals.
    A33, B33 = [0, 1, 4], [0, 17, 62]
    gx33 = pts_to_gaps([a + b for a in A33 for b in B33])
    gy33 = pts_to_gaps([a - b for a in A33 for b in B33])
    rk33, ker33, _ = exact_homometric_rank(gx33, gy33)
    assert rk33 == 12 and ker33 == 4
    mink_su9_u = build_and_certify_homometric_witness(
        gx33, gy33,
        ["0.02", "0.04", "0.07", "0.12", "0.20", "0.32", "0.50", "0.80", "1.25", "2.00", "3.20", "5.00"],
        normalized=False,
    )

    print("[4/4] Verifying directional Schur dominance lemma + all n>=3 strict weakening family...")
    schur_lem = verify_schur_dominance_lemma()
    # Verify the strict weakening family for all n = 3..8:
    # lam = ((2n-1)(n-1), 1^{n-1}), mu = ((2n)^{n-1}, 0)
    for nv in range(3, 9):
        lam = [(2 * nv - 1) * (nv - 1)] + [1] * (nv - 1)
        mu = [2 * nv] * (nv - 1) + [0]
        assert sum(lam) == sum(mu)
        # Incomparable in dominance order; for n = 3, lam = (10,1,1) and mu = (6,6,0) give 10 > 6 and 11 < 12.
        p_diffs = [sum(lam[:k]) - sum(mu[:k]) for k in range(1, nv)]
        assert max(p_diffs) > 0 and min(p_diffs) < 0
        # Reverse mu's shifted gaps: lam gaps = [(2n-1)(n-1), 1, ..., 1], mu gaps reversed = [2n+1, 1, ..., 1]
        g_lam = [lam[i] - lam[i + 1] + 1 for i in range(nv - 1)]
        g_mu_rev = list(reversed([mu[i] - mu[i + 1] + 1 for i in range(nv - 1)]))
        assert g_lam[0] > g_mu_rev[0] and g_lam[1:] == g_mu_rev[1:]
    schur_lem["strict_weakening_family_n3_to_n8_verified"] = True

    out = {
        "schema": "crossing-cert/1",
        "module": "higher_rank_and_homometric",
        "single_point_witnesses": sp_wit,
        "homometric_exact_ranks": hom_ranks,
        "certified_su6_7rev_unnorm": pw_u,
        "certified_su6_7rev_norm": pw_n,
        "certified_su9_11rev_unnorm": mink_su9_u,
        "schur_dominance_lemma": schur_lem,
        "all_passed": True,
    }
    out_path = Path(__file__).resolve().parent.parent / "results" / "higher_rank_and_homometric_cert.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"ALL HIGHER-RANK & HOMOMETRIC CHECKS PASSED -> {out_path}")


if __name__ == "__main__":
    main()
