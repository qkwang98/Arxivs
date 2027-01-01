#!/usr/bin/env python3
"""Master verification runner.
Executes the three verification modules, re-checks every exported root interval, and writes
`results/numbers_index.json`, which maps each computed number quoted in the paper to its certificate field.
"""
from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CODE = ROOT / "code"
RESULTS = ROOT / "results"


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    h.update(p.read_bytes())
    return h.hexdigest()


def run_script(name: str) -> None:
    print(f"\n>>> Running {name} ...")
    subprocess.run([sys.executable, str(CODE / name)], check=True)


import flint
from verify_a2_and_rank2 import _arb_eval_frac, _arb_strict_sign

flint.ctx.dps = 80  # > 265 bits


def _check_exported_roots(obj: object, prefix: str = "") -> tuple[int, int]:
    """Recursively verify every exported roots_arb list from disk:
    1. Matches exact expected count `sturm_exact_pos_roots`;
    2. Strictly ordered, non-overlapping decimal intervals `t_lo < t_hi` with exact `width_ub`;
    3. Independent 265-bit flint.arb re-evaluation of the exact log-ratio sign at exported `t_lo` and `t_hi`
       confirming strict opposite signs matching `sign_lo` and `sign_hi`.
    """
    roots_checked = 0
    certs_checked = 0
    if isinstance(obj, dict):
        if "roots_arb" in obj and isinstance(obj["roots_arb"], list):
            v = obj["roots_arb"]
            exp_cnt = obj["sturm_exact_pos_roots"]
            assert len(v) == exp_cnt, f"{prefix}: len(roots_arb)={len(v)} != sturm_exact_pos_roots={exp_cnt}"
            h1 = obj["heights_1"]
            h2 = obj["heights_2"]
            normalized = obj["normalized"]
            prev_hi: Fraction | None = None
            for idx, r in enumerate(v):
                t_lo = Fraction(r["t_lo"])
                t_hi = Fraction(r["t_hi"])
                w_ub = Fraction(r["width_ub"])
                assert t_lo < t_hi, f"{prefix}.roots_arb[{idx}]: t_lo >= t_hi ({r})"
                assert (t_hi - t_lo) <= w_ub, f"{prefix}.roots_arb[{idx}]: width > width_ub"
                assert r["sign_lo"] in (-1, 1) and r["sign_hi"] in (-1, 1), f"Bad signs at {prefix}[{idx}]"
                assert r["sign_lo"] * r["sign_hi"] == -1, f"Same endpoint signs at {prefix}[{idx}]"
                if prev_hi is not None:
                    assert prev_hi < t_lo, f"Overlapping roots at {prefix}[{idx}]: {prev_hi} >= {t_lo}"
                # Independent read-back re-evaluation in 265-bit flint.arb
                ev_lo = _arb_strict_sign(_arb_eval_frac(h1, h2, t_lo, normalized))
                ev_hi = _arb_strict_sign(_arb_eval_frac(h1, h2, t_hi, normalized))
                assert ev_lo == r["sign_lo"], f"Read-back sign_lo mismatch at {prefix}[{idx}]: {ev_lo} vs {r['sign_lo']}"
                assert ev_hi == r["sign_hi"], f"Read-back sign_hi mismatch at {prefix}[{idx}]: {ev_hi} vs {r['sign_hi']}"
                prev_hi = t_hi
                roots_checked += 1
            certs_checked += 1
        for k, val in obj.items():
            if k != "roots_arb":
                rc, cc = _check_exported_roots(val, f"{prefix}.{k}" if prefix else k)
                roots_checked += rc
                certs_checked += cc
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            rc, cc = _check_exported_roots(item, f"{prefix}[{idx}]")
            roots_checked += rc
            certs_checked += cc
    return roots_checked, certs_checked


def build_numbers_index() -> Path:
    src_files = {
        "a2_rank2": "results/a2_and_rank2_cert.json",
        "stieltjes_su4": "results/stieltjes_cones_and_su4_cert.json",
        "higher_rank": "results/higher_rank_and_homometric_cert.json",
    }
    # Verify all JSONs exist, parse cleanly, and pass full read-back root-interval & sign checks
    hashes = {}
    total_roots_checked = 0
    total_certs_checked = 0
    for k, rel in src_files.items():
        p = ROOT / rel
        assert p.is_file(), f"Missing {p}"
        data = json.loads(p.read_text(encoding="utf-8"))
        assert data.get("all_passed") is True
        rc, cc = _check_exported_roots(data, k)
        total_roots_checked += rc
        total_certs_checked += cc
        hashes[k] = sha256_file(p)
    assert total_certs_checked == 14, f"Expected exactly 14 crossing certificates, got {total_certs_checked}"
    assert total_roots_checked == 30, f"Expected exactly 30 exported arb root intervals, got {total_roots_checked}"
    print(f"Verified all {total_roots_checked} exported non-overlapping arb root intervals (60 re-evaluated signs) across all {total_certs_checked} crossing certificates.")

    numbers = {
        "ATwoSturmMaxS": {"source": "a2_rank2", "path": "a2_census.sturm_census_max_S", "format": "int"},
        "ATwoSturmClasses": {"source": "a2_rank2", "path": "a2_census.sturm_census_dual_classes", "format": "int"},
        "ATwoSturmPairs": {"source": "a2_rank2", "path": "a2_census.sturm_census_nonidentical_pairs", "format": "int"},
        "ATwoSturmUnnormZero": {"source": "a2_rank2", "path": "a2_census.sturm_unnorm_0_crossings", "format": "int"},
        "ATwoSturmUnnormOne": {"source": "a2_rank2", "path": "a2_census.sturm_unnorm_1_crossing", "format": "int"},
        "ATwoSturmNormZero": {"source": "a2_rank2", "path": "a2_census.sturm_norm_0_crossings", "format": "int"},
        "ATwoSturmNormOne": {"source": "a2_rank2", "path": "a2_census.sturm_norm_1_crossing", "format": "int"},
        "ATwoSturmOrderSixPins": {"source": "a2_rank2", "path": "a2_census.sturm_order6_casimir_pins", "format": "int"},
        "ATwoCasimirIrreps": {"source": "a2_rank2", "path": "a2_census.casimir_obstruction_irreps", "format": "int"},
        "ATwoCasimirTotalPairs": {"source": "a2_rank2", "path": "a2_census.casimir_obstruction_total_pairs", "format": "int"},
        "ATwoCasimirSkippedDuals": {"source": "a2_rank2", "path": "a2_census.casimir_obstruction_skipped_duals", "format": "int"},
        "ATwoCasimirPairs": {"source": "a2_rank2", "path": "a2_census.casimir_obstruction_tested_nondual_pairs", "format": "int"},
        "ATwoUnimodalTMin": {"source": "a2_rank2", "path": "a2_symbolic.a2_unimodal_example.t_min", "format": ".6f"},
        "ATwoUnimodalRMin": {"source": "a2_rank2", "path": "a2_symbolic.a2_unimodal_example.R_unnorm_at_t_min", "format": ".6f"},
        "ATwoUnimodalRNormMin": {"source": "a2_rank2", "path": "a2_symbolic.a2_unimodal_example.R_norm_at_t_min", "format": ".6f"},
        "ATwoUnimodalTCross": {"source": "a2_rank2", "path": "a2_symbolic.a2_unimodal_example.t_norm_crossing", "format": ".6f"},
        "BTwoKacUnnormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_kac_unnorm.roots_arb[0].t_approx", "format": ".6f"},
        "BTwoKacUnnormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_kac_unnorm.roots_arb[1].t_approx", "format": ".6f"},
        "BTwoUqUnnormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_qdim_unnorm.roots_arb[0].t_approx", "format": ".6f"},
        "BTwoUqUnnormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_qdim_unnorm.roots_arb[1].t_approx", "format": ".6f"},
        "BTwoKacNormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_kac_norm.roots_arb[0].t_approx", "format": ".6f"},
        "BTwoKacNormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_kac_norm.roots_arb[1].t_approx", "format": ".6f"},
        "BTwoUqNormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_qdim_norm.roots_arb[0].t_approx", "format": ".6f"},
        "BTwoUqNormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.B2_qdim_norm.roots_arb[1].t_approx", "format": ".6f"},
        "GTwoKacUnnormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_kac_unnorm.roots_arb[0].t_approx", "format": ".6f"},
        "GTwoKacUnnormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_kac_unnorm.roots_arb[1].t_approx", "format": ".6f"},
        "GTwoUqUnnormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_qdim_unnorm.roots_arb[0].t_approx", "format": ".6f"},
        "GTwoUqUnnormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_qdim_unnorm.roots_arb[1].t_approx", "format": ".6f"},
        "GTwoKacNormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_kac_norm.roots_arb[0].t_approx", "format": ".6f"},
        "GTwoKacNormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_kac_norm.roots_arb[1].t_approx", "format": ".6f"},
        "GTwoUqNormRootOne": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_qdim_norm.roots_arb[0].t_approx", "format": ".6f"},
        "GTwoUqNormRootTwo": {"source": "a2_rank2", "path": "non_simply_laced_rank2.G2_qdim_norm.roots_arb[1].t_approx", "format": ".6f"},
        "SUFourClosureBoxes": {"source": "stieltjes_su4", "path": "cone_separation.C_not_closure_A1A2BS.global_cert.compact_arb_boxes", "format": "int"},
        "SUFourClosureDegOrig": {"source": "stieltjes_su4", "path": "cone_separation.C_not_closure_A1A2BS.descartes_positivity_cert.deg_orig_x", "format": "int"},
        "SUFourClosureDegRed": {"source": "stieltjes_su4", "path": "cone_separation.C_not_closure_A1A2BS.descartes_positivity_cert.deg_reduced_x", "format": "int"},
        "SUFourClosureMinCoeffUnred": {"source": "stieltjes_su4", "path": "cone_separation.C_not_closure_A1A2BS.min_pos_coeff_unreduced", "format": "int"},
        "SUFourClosureLiftDeg": {"source": "stieltjes_su4", "path": "cone_separation.C_not_closure_A1A2BS.equal_degree_lift.degree", "format": "int"},
        "SUFourFourCritBoxes": {"source": "stieltjes_su4", "path": "cone_separation.C_not_A1A2B_EG.global_cert.compact_arb_boxes", "format": "int"},
        "SUFourFourCritDegOrig": {"source": "stieltjes_su4", "path": "cone_separation.C_not_A1A2B_EG.descartes_positivity_cert.deg_orig_x", "format": "int"},
        "SUFourFourCritDegRed": {"source": "stieltjes_su4", "path": "cone_separation.C_not_A1A2B_EG.descartes_positivity_cert.deg_reduced_x", "format": "int"},
        "SUFourFourCritMinCoeffUnred": {"source": "stieltjes_su4", "path": "cone_separation.C_not_A1A2B_EG.min_pos_coeff_unreduced", "format": "int"},
        "SUFourConeCBoxes": {"source": "stieltjes_su4", "path": "cone_separation.C_not_A1A2B.global_cert.compact_arb_boxes", "format": "int"},
        "SUFourConeAOneBoxes": {"source": "stieltjes_su4", "path": "cone_separation.A1_not_A2B.global_cert.compact_arb_boxes", "format": "int"},
        "SUFourConeATwoEqBoxes": {"source": "stieltjes_su4", "path": "cone_separation.A2_not_A1B_eqdeg.global_cert.compact_arb_boxes", "format": "int"},
        "SUFourConeATwoMinBoxes": {"source": "stieltjes_su4", "path": "cone_separation.A2_not_A1B_min.global_cert.compact_arb_boxes", "format": "int"},
        "SUFourTripleUnnormDeg": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_unnorm_3cross.sturm_deg_x", "format": "int"},
        "SUFourTripleUnnormRootOne": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_unnorm_3cross.roots_arb[0].t_approx", "format": ".6f"},
        "SUFourTripleUnnormRootTwo": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_unnorm_3cross.roots_arb[1].t_approx", "format": ".6f"},
        "SUFourTripleUnnormRootThree": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_unnorm_3cross.roots_arb[2].t_approx", "format": ".6f"},
        "SUFourTripleNormOrigDeg": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_3cross.sturm_deg_orig_x", "format": "int"},
        "SUFourTripleNormDeg": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_3cross.sturm_deg_x", "format": "int"},
        "SUFourTripleNormRootOne": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_3cross.roots_arb[0].t_approx", "format": ".6f"},
        "SUFourTripleNormRootTwo": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_3cross.roots_arb[1].t_approx", "format": ".6f"},
        "SUFourTripleNormRootThree": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_3cross.roots_arb[2].t_approx", "format": ".6f"},
        "SUFourNormTwoCrossDeg": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_2cross.equal_degree_lift.degree", "format": "int"},
        "SUFourNormTwoCrossRootOne": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_2cross.roots_arb[0].t_approx", "format": ".6f"},
        "SUFourNormTwoCrossRootTwo": {"source": "stieltjes_su4", "path": "su4_and_su5_crossings.su4_norm_2cross.roots_arb[1].t_approx", "format": ".6f"},
        "SUFourBAOneNotATwoSMinCoeff": {"source": "stieltjes_su4", "path": "cone_separation.B_A1_not_A2S.min_pos_coeff_unreduced", "format": "int"},
        "SUFourBAOneSNotATwoMinCoeff": {"source": "stieltjes_su4", "path": "cone_separation.B_A1_S_not_A2.min_pos_coeff_unreduced", "format": "int"},
        "SUFourConeCDeg": {"source": "stieltjes_su4", "path": "cone_separation.C_not_A1A2B.descartes_positivity_cert.deg_reduced_x", "format": "int"},
        "SUFourFloorIdCount": {"source": "stieltjes_su4", "path": "a3_floor_implies_wsub_proof_identities.identities_verified", "format": "int"},
        "SUFourJetNormJac": {"source": "stieltjes_su4", "path": "a3_coxeter_jet_collisions.normalized_collision.jacobian_det_at_x1", "format": "int"},
        "SUFourJetUnnormJac": {"source": "stieltjes_su4", "path": "a3_coxeter_jet_collisions.unnormalized_collision.jacobian_det_at_x1", "format": "int"},
        "SUFourSweepBoxMax": {"source": "stieltjes_su4", "path": "a3_bounded_crossing_search.box_max_gap", "format": "int"},
        "SUFourSweepTriples": {"source": "stieltjes_su4", "path": "a3_bounded_crossing_search.oriented_triples", "format": "int"},
        "SUFourSweepPairs": {"source": "stieltjes_su4", "path": "a3_bounded_crossing_search.distinct_pairs", "format": "int"},
        "SUFourSweepNormTripleCount": {"source": "stieltjes_su4", "path": "a3_bounded_crossing_search.norm_sturm_ge3_count", "format": "int"},
        "KTwoFloorPairs": {"source": "stieltjes_su4", "path": "stieltjes_and_mobius.k2_floor_implies_submaj_pairs", "format": "int"},
        "PagetWildonRank": {"source": "higher_rank", "path": "homometric_exact_ranks[0].exact_M_hom_rank", "format": "int"},
        "PagetWildonReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[0].prescribed_reversals_lb", "format": "int"},
        "PagetWildonSevenRank": {"source": "higher_rank", "path": "homometric_exact_ranks[1].exact_M_hom_rank", "format": "int"},
        "PagetWildonSevenReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[1].prescribed_reversals_lb", "format": "int"},
        "PagetWildonEightRank": {"source": "higher_rank", "path": "homometric_exact_ranks[2].exact_M_hom_rank", "format": "int"},
        "PagetWildonEightReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[2].prescribed_reversals_lb", "format": "int"},
        "PagetWildonTenRank": {"source": "higher_rank", "path": "homometric_exact_ranks[3].exact_M_hom_rank", "format": "int"},
        "PagetWildonTenReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[3].prescribed_reversals_lb", "format": "int"},
        "PagetWildonElevenRank": {"source": "higher_rank", "path": "homometric_exact_ranks[4].exact_M_hom_rank", "format": "int"},
        "PagetWildonElevenReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[4].prescribed_reversals_lb", "format": "int"},
        "MinkowskiNineRank": {"source": "higher_rank", "path": "homometric_exact_ranks[5].exact_M_hom_rank", "format": "int"},
        "MinkowskiNineReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[5].prescribed_reversals_lb", "format": "int"},
        "MinkowskiTwelveRank": {"source": "higher_rank", "path": "homometric_exact_ranks[6].exact_M_hom_rank", "format": "int"},
        "MinkowskiTwelveReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[6].prescribed_reversals_lb", "format": "int"},
        "MinkowskiFifteenRank": {"source": "higher_rank", "path": "homometric_exact_ranks[7].exact_M_hom_rank", "format": "int"},
        "MinkowskiFifteenReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[7].prescribed_reversals_lb", "format": "int"},
        "MinkowskiSixteenRank": {"source": "higher_rank", "path": "homometric_exact_ranks[8].exact_M_hom_rank", "format": "int"},
        "MinkowskiSixteenReversals": {"source": "higher_rank", "path": "homometric_exact_ranks[8].prescribed_reversals_lb", "format": "int"},
        "SchurDomPairs": {"source": "higher_rank", "path": "schur_dominance_lemma.ordered_pairs", "format": "int"},
    }

    index = {
        "sources": src_files,
        "source_sha256": hashes,
        "numbers": numbers,
    }
    mp_path = RESULTS / "numbers_index.json"
    mp_path.write_text(json.dumps(index, indent=2) + "\n", encoding="utf-8")
    print(f"\nWrote {mp_path} with {len(numbers)} numbers and the SHA-256 hashes of the 3 certificate files.")
    return mp_path


def main() -> None:
    run_script("verify_a2_and_rank2.py")
    run_script("verify_stieltjes_cones_and_su4.py")
    run_script("verify_higher_rank_and_homometric.py")
    build_numbers_index()
    print("\n=== ALL CERTIFICATES GENERATED AND VERIFIED ===")


if __name__ == "__main__":
    main()
