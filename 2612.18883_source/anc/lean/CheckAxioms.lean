/-
Axiom audit script for the Lean 4 formalization of
"Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf).
Checks all 46 theorem declarations in Table 2 plus 2 auxiliary theorems (48 reports total).
-/
import PaperLib.AlgebraicGeometry.Nagata.Seshadri

#print axioms NagataElementary.exists_irreducible_factor_ratio_le
#print axioms NagataElementary.seshadriConst_le_inv_sqrt
#print axioms NagataElementary.seshadriConst_eq_and_unattained
#print axioms NagataElementary.seshadriConst_generic
#print axioms NagataElementary.seshadriConst_very_general
#print axioms NagataElementary.exists_form_of_rank_bound
#print axioms NagataElementary.sharpness_lt_ten
#print axioms NagataElementary.mult_mul
#print axioms NagataElementary.prop2_2_i_collinear_div
#print axioms NagataElementary.prop2_2_i_bivariate
#print axioms NagataElementary.vertSlice_is_interval
#print axioms NagataElementary.vertSlice_card_le_and_block
#print axioms NagataElementary.prop2_3_ii
#print axioms NagataElementary.translateDehom_ne_zero
#print axioms NagataElementary.projMult_mul
#print axioms NagataElementary.lemma1_1_chart2
#print axioms NagataElementary.lemma1_1_chart_j
#print axioms NagataElementary.dehom2_mem_ideal_pow_iff
#print axioms NagataElementary.lemma1_1_chart2_full
#print axioms NagataElementary.projMult_chart_j
#print axioms NagataElementary.lemma2_1_i_affine_locus
#print axioms NagataElementary.lemma2_1_specialization
#print axioms NagataElementary.thm1_2_step1_equal_mult
#print axioms NagataElementary.thm1_2_step2_unequal_mult
#print axioms NagataElementary.hasScaledZ_mul
#print axioms NagataElementary.hasScaledZ_aeval
#print axioms NagataElementary.hasScaledZ_eq_zero_iff
#print axioms NagataElementary.thetaSpace_eq_span
#print axioms NagataElementary.finrank_thetaSpace
#print axioms NagataElementary.mul_mem_ThetaSpace
#print axioms NagataElementary.hasScaledZ_thetaSeries
#print axioms NagataElementary.prop3_2_i_basis
#print axioms NagataElementary.prop3_2_ii_formal_cubic
#print axioms NagataElementary.prop3_2_iii_lift
#print axioms NagataElementary.truncIdeal_eq_span_pow
#print axioms NagataElementary.mvPoly_taylor_first_order
#print axioms NagataElementary.aeval_eq_pow_mul_translateDehom
#print axioms NagataElementary.proposition4_1_equal_mult_3h
#print axioms NagataElementary.theorem1_2_strict_nagata
#print axioms NagataElementary.theorem1_2_equal_mult
#print axioms NagataElementary.theorem1_2_strict_nagata_sq
#print axioms NagataElementary.theorem1_2
#print axioms NagataElementary.corollary1_3_of_trdeg
#print axioms NagataElementary.corollary1_3_trdeg
#print axioms NagataElementary.isClosed_incidenceLocus
#print axioms NagataElementary.exceptional_set_eq_iUnion
#print axioms NagataElementary.theorem1_2_very_general
#print axioms NagataElementary.exists_algIndep_of_uncountable
