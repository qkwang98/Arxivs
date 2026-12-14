/-
Lean 4 formalization of sharpness for `1 ≤ r ≤ 9` (Example 1.4, Table 1) and the
Seshadri constant evaluation `ε(ℙ²; P₁, …, P_r) = 1 / √r` with unattained infimum
for `r ≥ 10` (Section 1.1) from "Elementary Proof of Nagata's Inequality for Plane
Curves in Arbitrary Characteristic" (nagata_elementary_v20.pdf).
-/
module

public import PaperLib.AlgebraicGeometry.Nagata.Step3

public section

open Finset MvPolynomial Module

namespace NagataElementary

/-! ### Part 1: Linear Algebra Dimension Count for Homogeneous Forms -/

section DimensionCount

/-- Explicit index type for monomials of total degree `d` in 3 variables. -/
abbrev MonomDeg3 (d : ℕ) : Type :=
  {a : Fin (d + 1) × Fin (d + 1) // a.1.val + a.2.val ≤ d}

/-- Explicit index type for bivariate monomials of total degree `< m`. -/
abbrev MonomLt2 (m : ℕ) : Type :=
  {a : Fin m × Fin m // a.1.val + a.2.val < m}

theorem card_monomLt2 (m : ℕ) : Fintype.card (MonomLt2 m) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp [MonomLt2]
  | succ k ih =>
    have hsplit : Fintype.card (MonomLt2 (k + 1)) = Fintype.card (MonomLt2 k) + (k + 1) := by
      let e : MonomLt2 (k + 1) ≃ MonomLt2 k ⊕ Fin (k + 1) :=
        { toFun := fun ⟨⟨a, b⟩, h⟩ =>
            if hlt : a.val + b.val < k then
              Sum.inl ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), hlt⟩
            else
              Sum.inr a
          invFun := fun s => match s with
            | Sum.inl ⟨⟨a, b⟩, h⟩ => ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), by
                dsimp only at h ⊢; omega⟩
            | Sum.inr a => ⟨(a, ⟨k - a.val, by omega⟩), by
                change a.val + (k - a.val) < k + 1; omega⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, h⟩
            by_cases hlt : a.val + b.val < k
            · simp [hlt]
            · simp only [hlt, ↓reduceDIte]
              apply Subtype.ext
              change (a, (⟨k - a.val, _⟩ : Fin (k + 1))) = (a, b)
              exact Prod.ext rfl (Fin.ext (by dsimp only at h ⊢; omega))
          right_inv := by
            rintro (⟨⟨a, b⟩, h⟩ | a)
            · simp [h]
            · have hnot : ¬ (a.val + (k - a.val) < k) := by omega
              simp [hnot] }
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]
    rw [hsplit, ih]
    have he1 : k * (k + 1) = 2 * (k * (k + 1) / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd).symm
    have h2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

theorem card_monomDeg3 (d : ℕ) : Fintype.card (MonomDeg3 d) = (d + 1) * (d + 2) / 2 := by
  have heq : Fintype.card (MonomDeg3 d) = Fintype.card (MonomLt2 (d + 1)) := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨p, h⟩ => ⟨p, Nat.lt_succ_of_le h⟩
        invFun := fun ⟨p, h⟩ => ⟨p, Nat.le_of_lt_succ h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, card_monomLt2]

/-- Map a `MonomDeg3 d` index to its `Fin 3 →₀ ℕ` exponent vector of weight `d`. -/
@[expose] noncomputable def monomDeg3Exp {d : ℕ} (a : MonomDeg3 d) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a.1.1.val + Finsupp.single 1 a.1.2.val +
    Finsupp.single 2 (d - a.1.1.val - a.1.2.val)

theorem monomDeg3Exp_injective (d : ℕ) : Function.Injective (monomDeg3Exp (d := d)) := by
  intro a b h
  have h0 : a.1.1.val = b.1.1.val := by simpa [monomDeg3Exp] using DFunLike.congr_fun h 0
  have h1 : a.1.2.val = b.1.2.val := by simpa [monomDeg3Exp] using DFunLike.congr_fun h 1
  exact Subtype.ext (Prod.ext (Fin.ext h0) (Fin.ext h1))

theorem monomDeg3Exp_degree {d : ℕ} (a : MonomDeg3 d) :
    Finsupp.degree (monomDeg3Exp a) = d := by
  have hle := a.2
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_three]
  simp only [monomDeg3Exp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    add_zero, zero_add]
  omega

theorem monomDeg3Exp_isHomogeneous {L : Type*} [CommRing L] {d : ℕ} (a : MonomDeg3 d) (c : L) :
    (MvPolynomial.monomial (monomDeg3Exp a) c).IsHomogeneous d :=
  MvPolynomial.isHomogeneous_monomial c (monomDeg3Exp_degree a)

/-- Linear equivalence between `(MonomDeg3 d → L)` and `homogeneousSubmodule (Fin 3) L d`. -/
@[expose] noncomputable def homogeneousSubmoduleEquiv (L : Type*) [Field L] (d : ℕ) :
    (MonomDeg3 d → L) ≃ₗ[L] MvPolynomial.homogeneousSubmodule (Fin 3) L d where
  toFun c :=
    ⟨∑ a : MonomDeg3 d, MvPolynomial.monomial (monomDeg3Exp a) (c a), by
      change (∑ a : MonomDeg3 d, MvPolynomial.monomial (monomDeg3Exp a) (c a)).IsHomogeneous d
      apply MvPolynomial.IsHomogeneous.sum
      intro a _
      exact monomDeg3Exp_isHomogeneous a (c a)⟩
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change ∑ a : MonomDeg3 d, MvPolynomial.monomial (monomDeg3Exp a) (c₁ a + c₂ a) =
      (∑ a : MonomDeg3 d, MvPolynomial.monomial (monomDeg3Exp a) (c₁ a)) +
      (∑ a : MonomDeg3 d, MvPolynomial.monomial (monomDeg3Exp a) (c₂ a))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact map_add (MvPolynomial.monomial (monomDeg3Exp a)) (c₁ a) (c₂ a)
  map_smul' r c := by
    apply Subtype.ext
    simp [Finset.smul_sum, MvPolynomial.smul_monomial, smul_eq_mul]
  invFun f a := f.1.coeff (monomDeg3Exp a)
  left_inv c := by
    funext a
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [ite_eq_right_iff]
      intro h; exact absurd (monomDeg3Exp_injective d h) hba
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  right_inv f := by
    apply Subtype.ext
    ext β
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hdeg : β 0 + β 1 + β 2 = d
    · let a₀ : MonomDeg3 d := ⟨(⟨β 0, by omega⟩, ⟨β 1, by omega⟩), by
        change β 0 + β 1 ≤ d; omega⟩
      have hβ : monomDeg3Exp a₀ = β := by
        ext i; fin_cases i <;> simp [monomDeg3Exp, a₀]
        omega
      rw [Finset.sum_eq_single a₀]
      · simp [hβ]
      · intro b _ hba
        rw [ite_eq_right_iff]
        intro h; exact absurd (monomDeg3Exp_injective d (h.trans hβ.symm)) hba
      · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
    · have h0 : f.1.coeff β = 0 := by
        by_contra hne
        have hf := f.2 hne
        have : β 0 + β 1 + β 2 = d := by
          simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hf
        exact hdeg this
      rw [h0]
      apply Finset.sum_eq_zero
      intro b _
      rw [ite_eq_right_iff]
      intro hbeq
      have hbdeg : (monomDeg3Exp b) 0 + (monomDeg3Exp b) 1 + (monomDeg3Exp b) 2 = d := by
        have hle := b.2
        simp only [monomDeg3Exp, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
          add_zero, zero_add]
        omega
      rw [hbeq] at hbdeg
      exact absurd hbdeg hdeg

theorem finrank_homogeneousSubmodule_fin3 (L : Type*) [Field L] (d : ℕ) :
    Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 3) L d) =
      (d + 1) * (d + 2) / 2 := by
  rw [← (homogeneousSubmoduleEquiv L d).finrank_eq, Module.finrank_pi, card_monomDeg3]

/-- **Dimension-count existence lemma** (Section 1.2 & Example 1.4):
For any `r`-tuple `P : Fin r → ℙ²(L)`, degree `d`, and multiplicity vector `m : Fin r → ℕ`
with `∑ i, m i * (m i + 1) / 2 < (d + 1) * (d + 2) / 2`, there exists a nonzero homogeneous
form `f ∈ S_d(L)` with `projHasMultGe (P i) (m i) f` for every `i`. -/
theorem exists_form_of_rank_bound {L : Type*} [Field L] {r : ℕ}
    (P : Fin r → ProjPlane L) (d : ℕ) (m : Fin r → ℕ)
    (hlt : ∑ i : Fin r, m i * (m i + 1) / 2 < (d + 1) * (d + 2) / 2) :
    ∃ f : MvPolynomial (Fin 3) L,
      f.IsHomogeneous d ∧ f ≠ 0 ∧ ∀ i : Fin r, projHasMultGe (P i) (m i) f := by
  have : Module.Finite L (MvPolynomial.homogeneousSubmodule (Fin 3) L d) :=
    Module.Finite.equiv (homogeneousSubmoduleEquiv L d)
  have hrep : ∀ i : Fin r, ∃ (v : Fin 3 → L) (hv : v ≠ 0) (j : Fin 3),
      v j ≠ 0 ∧ P i = ProjPlane.mk v hv := by
    intro i
    induction hP : P i using Quotient.inductionOn with | h u =>
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, u.1 j ≠ 0 := by
      by_contra hall; push Not at hall; exact u.2 (funext hall)
    exact ⟨u.1, u.2, j, hj, rfl⟩
  choose v hv j hj hPeq using hrep
  let A : Fin r → L := fun i => v i (Equiv.swap (j i) 2 0) / v i (j i)
  let B : Fin r → L := fun i => v i (Equiv.swap (j i) 2 1) / v i (j i)
  let evalMap : MvPolynomial.homogeneousSubmodule (Fin 3) L d →ₗ[L]
      ((i : Fin r) → MonomLt2 (m i) → L) :=
    { toFun := fun f i a =>
        (translateDehom (A i) (B i) (MvPolynomial.rename (Equiv.swap (j i) 2) f.1)).coeff
          (Finsupp.single 0 a.1.1.val + Finsupp.single 1 a.1.2.val)
      map_add' := fun f g => by
        funext i a
        simp [map_add]
      map_smul' := fun c f => by
        funext i a
        simp [map_smul] }
  have hfin_dom : Module.finrank L (MvPolynomial.homogeneousSubmodule (Fin 3) L d) =
      (d + 1) * (d + 2) / 2 := finrank_homogeneousSubmodule_fin3 L d
  have hfin_cod : Module.finrank L ((i : Fin r) → MonomLt2 (m i) → L) =
      ∑ i : Fin r, m i * (m i + 1) / 2 := by
    rw [Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.finrank_pi, card_monomLt2]
  have hker_pos : 0 < Module.finrank L (LinearMap.ker evalMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
    have hle : Module.finrank L (LinearMap.range evalMap) ≤
        Module.finrank L ((i : Fin r) → MonomLt2 (m i) → L) :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨f, hfker, hfne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨f.1, f.2, fun h0 => hfne (Subtype.ext h0), ?_⟩
  intro i
  rw [hPeq i, lemma1_1_chart_j (j i) (hv i) (hj i) (m i) f.2]
  intro α hα
  let a : MonomLt2 (m i) := ⟨(⟨α 0, by omega⟩, ⟨α 1, by omega⟩), hα⟩
  have hαeq : Finsupp.single 0 a.1.1.val + Finsupp.single 1 a.1.2.val = α := by
    ext t; fin_cases t <;> simp [a]
  have h0 := congrFun (congrFun (LinearMap.mem_ker.mp hfker) i) a
  simpa [evalMap, hαeq] using h0

end DimensionCount

/-! ### Part 2: Sharpness for `1 ≤ r ≤ 9` (Example 1.4, Table 1) -/

section Sharpness

/-- **Example 1.4 / Table 1 (Sharpness of `r ≥ 10`)**:
For every field `L`, every integer `1 ≤ r ≤ 9`, and EVERY `r`-tuple `P : Fin r → ℙ²(L)`,
there exist `d ≥ 1` and a nonzero homogeneous form `f ∈ S_d(L)` violating strict Nagata,
i.e., `d √r ≤ ∑_{i=1}^r mult_{P_i}(f)`. -/
theorem sharpness_lt_ten {L : Type*} [Field L] {r : ℕ} (hr1 : 1 ≤ r) (hr9 : r ≤ 9)
    (P : Fin r → ProjPlane L) :
    ∃ (d : ℕ) (f : MvPolynomial (Fin 3) L),
      0 < d ∧ f.IsHomogeneous d ∧ f ≠ 0 ∧
      (d : ℝ) * Real.sqrt r ≤ ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) := by
  have mk_witness : ∀ (d : ℕ) (m : Fin r → ℕ),
      0 < d →
      ∑ i : Fin r, m i * (m i + 1) / 2 < (d + 1) * (d + 2) / 2 →
      r * d ^ 2 ≤ (∑ i : Fin r, m i) ^ 2 →
      ∃ (d : ℕ) (f : MvPolynomial (Fin 3) L),
        0 < d ∧ f.IsHomogeneous d ∧ f ≠ 0 ∧
        (d : ℝ) * Real.sqrt r ≤ ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) := by
    intro d m hd hlt hsq
    obtain ⟨f, hf, hfne, hmult⟩ := exists_form_of_rank_bound P d m hlt
    refine ⟨d, f, hd, hf, hfne, ?_⟩
    have hsum_le : ∑ i : Fin r, m i ≤ ∑ i : Fin r, projMult (P i) f := by
      apply Finset.sum_le_sum
      intro i _
      have hbdd : BddAbove {t : ℕ | projHasMultGe (P i) t f} :=
        ⟨d, fun t ht => projHasMultGe_le_deg (P i) hf hfne ht⟩
      exact le_csSup hbdd (hmult i)
    have hsq' : r * d ^ 2 ≤ (∑ i : Fin r, projMult (P i) f) ^ 2 :=
      le_trans hsq (Nat.pow_le_pow_left hsum_le 2)
    have hsqR : ((d : ℝ) * Real.sqrt r) ^ 2 ≤
        ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
      exact_mod_cast hsq'
    nlinarith [sq_nonneg (((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) - (d : ℝ) * Real.sqrt r),
      mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg r),
      Nat.cast_nonneg (α := ℝ) (∑ i : Fin r, projMult (P i) f)]
  interval_cases r
  · exact mk_witness 1 (fun _ => 1) (by omega) (by decide) (by decide)
  · exact mk_witness 1 (fun _ => 1) (by omega) (by decide) (by decide)
  · exact mk_witness 1 (fun i => if i.val < 2 then 1 else 0) (by omega) (by decide) (by decide)
  · exact mk_witness 1 (fun i => if i.val < 2 then 1 else 0) (by omega) (by decide) (by decide)
  · exact mk_witness 2 (fun _ => 1) (by omega) (by decide) (by decide)
  · exact mk_witness 2 (fun i => if i.val < 5 then 1 else 0) (by omega) (by decide) (by decide)
  · exact mk_witness 3 (fun i => if i.val = 0 then 2 else 1) (by omega) (by decide) (by decide)
  · exact mk_witness 6 (fun i => if i.val = 0 then 3 else 2) (by omega) (by decide) (by decide)
  · exact mk_witness 3 (fun _ => 1) (by omega) (by decide) (by decide)

end Sharpness

/-! ### Part 3: Homogeneous Factorization and the Seshadri Constant (Section 1.1) -/

section SeshadriConstant

theorem weight_one_eq_degree (α : Fin 3 →₀ ℕ) :
    Finsupp.weight 1 α = Finsupp.degree α := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

theorem degree_eq_sum3 (α : Fin 3 →₀ ℕ) :
    Finsupp.degree α = α 0 + α 1 + α 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_three]

/-- Any factor of a nonzero homogeneous polynomial over a field is itself homogeneous. -/
theorem isHomogeneous_of_mul_eq {L : Type*} [Field L] {d : ℕ}
    {f g h : MvPolynomial (Fin 3) L} (hf : f.IsHomogeneous d) (hfne : f ≠ 0)
    (hmul : f = g * h) :
    g.IsHomogeneous g.totalDegree ∧ h.IsHomogeneous h.totalDegree ∧
      g.totalDegree + h.totalDegree = d := by
  have hgne : g ≠ 0 := fun h0 => hfne (by rw [hmul, h0, zero_mul])
  have hhne : h ≠ 0 := fun h0 => hfne (by rw [hmul, h0, mul_zero])
  have hg_supp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hgne
  have hh_supp : h.support.Nonempty := MvPolynomial.support_nonempty.mpr hhne
  let a := (g.support.image Finsupp.degree).min' (hg_supp.image Finsupp.degree)
  let A := g.totalDegree
  let b := (h.support.image Finsupp.degree).min' (hh_supp.image Finsupp.degree)
  let B := h.totalDegree
  have ha_le : ∀ α ∈ g.support, a ≤ Finsupp.degree α := fun α hα =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem Finsupp.degree hα)
  have hb_le : ∀ β ∈ h.support, b ≤ Finsupp.degree β := fun β hβ =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem Finsupp.degree hβ)
  have hA_ge : ∀ α ∈ g.support, Finsupp.degree α ≤ A := fun α hα => by
    change α.sum (fun _ e => e) ≤ g.support.sup (fun s => s.sum fun _ e => e)
    exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hα
  have hB_ge : ∀ β ∈ h.support, Finsupp.degree β ≤ B := fun β hβ => by
    change β.sum (fun _ e => e) ≤ h.support.sup (fun s => s.sum fun _ e => e)
    exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e) hβ
  have hga_ne : g.homogeneousComponent a ≠ 0 := by
    obtain ⟨α, hα, hαeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hg_supp.image Finsupp.degree))
    intro h0
    change Finsupp.degree α = a at hαeq
    have h1 : (g.homogeneousComponent a).coeff α = g.coeff α := by
      simp [MvPolynomial.coeff_homogeneousComponent, hαeq]
    rw [h0] at h1; simp at h1
    exact (MvPolynomial.mem_support_iff.mp hα) h1.symm
  have hhb_ne : h.homogeneousComponent b ≠ 0 := by
    obtain ⟨β, hβ, hβeq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hh_supp.image Finsupp.degree))
    intro h0
    change Finsupp.degree β = b at hβeq
    have h1 : (h.homogeneousComponent b).coeff β = h.coeff β := by
      simp [MvPolynomial.coeff_homogeneousComponent, hβeq]
    rw [h0] at h1; simp at h1
    exact (MvPolynomial.mem_support_iff.mp hβ) h1.symm
  have hgA_ne : g.homogeneousComponent A ≠ 0 := by
    obtain ⟨α, hα, hαeq⟩ := Finset.exists_mem_eq_sup _ hg_supp (fun α => α.sum fun _ e => e)
    intro h0
    have hαdeg : Finsupp.degree α = A := hαeq.symm
    have h1 : (g.homogeneousComponent A).coeff α = g.coeff α := by
      simp [MvPolynomial.coeff_homogeneousComponent, hαdeg]
    rw [h0] at h1; simp at h1
    exact (MvPolynomial.mem_support_iff.mp hα) h1.symm
  have hhB_ne : h.homogeneousComponent B ≠ 0 := by
    obtain ⟨β, hβ, hβeq⟩ := Finset.exists_mem_eq_sup _ hh_supp (fun β => β.sum fun _ e => e)
    intro h0
    have hβdeg : Finsupp.degree β = B := hβeq.symm
    have h1 : (h.homogeneousComponent B).coeff β = h.coeff β := by
      simp [MvPolynomial.coeff_homogeneousComponent, hβdeg]
    rw [h0] at h1; simp at h1
    exact (MvPolynomial.mem_support_iff.mp hβ) h1.symm
  have hcomp_min : (g * h).homogeneousComponent (a + b) =
      g.homogeneousComponent a * h.homogeneousComponent b := by
    ext γ
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hγ
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hadd : x.1 + x.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hdeg_add : Finsupp.degree x.1 + Finsupp.degree x.2 = a + b := by
        rw [← hγ, ← hadd, degree_eq_sum3, degree_eq_sum3, degree_eq_sum3]
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ g.support
      · by_cases hx2 : x.2 ∈ h.support
        · have h1 := ha_le x.1 hx1
          have h2 := hb_le x.2 hx2
          have h1eq : Finsupp.degree x.1 = a := by omega
          have h2eq : Finsupp.degree x.2 = b := by omega
          simp [h1eq, h2eq]
        · have hc2 : h.coeff x.2 = 0 := MvPolynomial.notMem_support_iff.mp hx2
          simp [hc2]
      · have hc1 : g.coeff x.1 = 0 := MvPolynomial.notMem_support_iff.mp hx1
        simp [hc1]
    · symm
      have hhom : (g.homogeneousComponent a * h.homogeneousComponent b).IsHomogeneous (a + b) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous a g).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous b h)
      by_contra hne
      exact hγ (by rw [← weight_one_eq_degree]; exact hhom hne)
  have hcomp_max : (g * h).homogeneousComponent (A + B) =
      g.homogeneousComponent A * h.homogeneousComponent B := by
    ext γ
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hγ
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hadd : x.1 + x.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hdeg_add : Finsupp.degree x.1 + Finsupp.degree x.2 = A + B := by
        rw [← hγ, ← hadd, degree_eq_sum3, degree_eq_sum3, degree_eq_sum3]
        simp only [Finsupp.coe_add, Pi.add_apply]; omega
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
      by_cases hx1 : x.1 ∈ g.support
      · by_cases hx2 : x.2 ∈ h.support
        · have h1 := hA_ge x.1 hx1
          have h2 := hB_ge x.2 hx2
          have h1eq : Finsupp.degree x.1 = A := by omega
          have h2eq : Finsupp.degree x.2 = B := by omega
          simp [h1eq, h2eq]
        · have hc2 : h.coeff x.2 = 0 := MvPolynomial.notMem_support_iff.mp hx2
          simp [hc2]
      · have hc1 : g.coeff x.1 = 0 := MvPolynomial.notMem_support_iff.mp hx1
        simp [hc1]
    · symm
      have hhom : (g.homogeneousComponent A * h.homogeneousComponent B).IsHomogeneous (A + B) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous A g).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous B h)
      by_contra hne
      exact hγ (by rw [← weight_one_eq_degree]; exact hhom hne)
  have hab_eq : a + b = d := by
    by_contra hne
    have h0 : f.homogeneousComponent (a + b) = 0 := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hγ
      · by_contra hc
        have hfd : Finsupp.degree γ = d := by rw [← weight_one_eq_degree]; exact hf hc
        exact hne (hγ.symm.trans hfd)
      · rfl
    rw [hmul, hcomp_min] at h0
    exact mul_ne_zero hga_ne hhb_ne h0
  have hAB_eq : A + B = d := by
    by_contra hne
    have h0 : f.homogeneousComponent (A + B) = 0 := by
      ext γ
      rw [MvPolynomial.coeff_homogeneousComponent]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hγ
      · by_contra hc
        have hfd : Finsupp.degree γ = d := by rw [← weight_one_eq_degree]; exact hf hc
        exact hne (hγ.symm.trans hfd)
      · rfl
    rw [hmul, hcomp_max] at h0
    exact mul_ne_zero hgA_ne hhB_ne h0
  have haA : a ≤ A := by
    obtain ⟨α, hα⟩ := hg_supp
    exact le_trans (ha_le α hα) (hA_ge α hα)
  have hbB : b ≤ B := by
    obtain ⟨β, hβ⟩ := hh_supp
    exact le_trans (hb_le β hβ) (hB_ge β hβ)
  have ha_eq : a = A := by omega
  have hb_eq : b = B := by omega
  refine ⟨?_, ?_, hAB_eq⟩
  · intro α hα
    have hmem := MvPolynomial.mem_support_iff.mpr hα
    have h1 := ha_le α hmem
    have h2 := hA_ge α hmem
    rw [weight_one_eq_degree]; omega
  · intro β hβ
    have hmem := MvPolynomial.mem_support_iff.mpr hβ
    have h1 := hb_le β hmem
    have h2 := hB_ge β hmem
    rw [weight_one_eq_degree]; omega

theorem isUnit_of_isHomogeneous_zero {L : Type*} [Field L] {f : MvPolynomial (Fin 3) L}
    (hf : f.IsHomogeneous 0) (hfne : f ≠ 0) : IsUnit f := by
  have heq : f = C (f.coeff 0) := by
    ext α
    rw [MvPolynomial.coeff_C]
    split_ifs with h0
    · rw [h0]
    · by_contra hne
      have hα := hf hne
      have hdeg : α 0 + α 1 + α 2 = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using hα
      apply h0
      ext i; fin_cases i <;> simp <;> omega
  have hc0 : f.coeff 0 ≠ 0 := fun h => hfne (by rw [heq, h, map_zero])
  rw [heq]
  exact (isUnit_iff_ne_zero.mpr hc0).map C

theorem not_isUnit_of_isHomogeneous_pos {L : Type*} [Field L] {d : ℕ} (hd : 0 < d)
    {f : MvPolynomial (Fin 3) L} (hf : f.IsHomogeneous d) : ¬ IsUnit f := by
  rintro ⟨u, hu⟩
  have hmul : (1 : MvPolynomial (Fin 3) L) = f * ↑u⁻¹ := by
    rw [← hu]; exact (Units.mul_inv u).symm
  have h1 : (1 : MvPolynomial (Fin 3) L).IsHomogeneous 0 := MvPolynomial.isHomogeneous_one _ _
  have ⟨_, _, hsum⟩ := isHomogeneous_of_mul_eq h1 one_ne_zero hmul
  have hfne : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact one_ne_zero hmul
  have hdegf : f.totalDegree = d := by
    obtain ⟨α, hα⟩ := MvPolynomial.exists_coeff_ne_zero hfne
    have hle : d ≤ f.totalDegree := by
      have := hf hα
      have h1' : α.sum (fun _ e => e) = d := by
        simpa [Finsupp.weight_apply] using this
      rw [← h1']
      exact Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ e => e)
        (MvPolynomial.mem_support_iff.mpr hα)
    have hge : f.totalDegree ≤ d := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro β hβ
      have := hf (MvPolynomial.mem_support_iff.mp hβ)
      simpa [Finsupp.weight_apply] using le_of_eq this
    omega
  omega

/-- **Reduction to an irreducible homogeneous factor** (Section 1.1):
For any nonzero homogeneous form `f ∈ S_d(L)` (`d ≥ 1`) with `M(f) := ∑_i mult_{P_i}(f) > 0`,
there exists an irreducible homogeneous factor `q ∣ f` (`q ∈ S_{d_q}(L)`, `d_q ≥ 1`) with `M(q) > 0`
and `d_q / M(q) ≤ d / M(f)`. -/
theorem exists_irreducible_factor_ratio_le {L : Type*} [Field L] {r : ℕ}
    (P : Fin r → ProjPlane L) :
    ∀ (d : ℕ), 0 < d → ∀ {f : MvPolynomial (Fin 3) L},
      f.IsHomogeneous d → f ≠ 0 → 0 < ∑ i : Fin r, projMult (P i) f →
      ∃ (dq : ℕ) (q : MvPolynomial (Fin 3) L),
        0 < dq ∧ q.IsHomogeneous dq ∧ Irreducible q ∧ q ∣ f ∧
        0 < ∑ i : Fin r, projMult (P i) q ∧
        (dq : ℝ) / ((∑ i : Fin r, projMult (P i) q : ℕ) : ℝ) ≤
          (d : ℝ) / ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with | ind d ih =>
  intro hd f hf hfne hMpos
  by_cases hirr : Irreducible f
  · exact ⟨d, f, hd, hf, hirr, dvd_rfl, hMpos, le_rfl⟩
  · have hnu : ¬ IsUnit f := not_isUnit_of_isHomogeneous_pos hd hf
    have hfac : ∃ g h : MvPolynomial (Fin 3) L, f = g * h ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
      by_contra hno
      push Not at hno
      apply hirr
      refine ⟨hnu, fun g h hgh => ?_⟩
      by_cases hug : IsUnit g
      · exact Or.inl hug
      · exact Or.inr (hno g h hgh hug)
    obtain ⟨g, h, hmul, hug, huh⟩ := hfac
    have hgne : g ≠ 0 := fun h0 => hfne (by rw [hmul, h0, zero_mul])
    have hhne : h ≠ 0 := fun h0 => hfne (by rw [hmul, h0, mul_zero])
    obtain ⟨hg, hh, hdegsum⟩ := isHomogeneous_of_mul_eq hf hfne hmul
    have hdg_pos : 0 < g.totalDegree := by
      by_contra h0; push Not at h0
      have h0' : g.totalDegree = 0 := by omega
      rw [h0'] at hg
      exact hug (isUnit_of_isHomogeneous_zero hg hgne)
    have hdh_pos : 0 < h.totalDegree := by
      by_contra h0; push Not at h0
      have h0' : h.totalDegree = 0 := by omega
      rw [h0'] at hh
      exact huh (isUnit_of_isHomogeneous_zero hh hhne)
    have hMadd : ∑ i : Fin r, projMult (P i) f =
        ∑ i : Fin r, projMult (P i) g + ∑ i : Fin r, projMult (P i) h := by
      rw [hmul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      exact projMult_mul (P i) hg hh hgne hhne
    by_cases hcmp : g.totalDegree * (∑ i : Fin r, projMult (P i) h) ≤
        h.totalDegree * (∑ i : Fin r, projMult (P i) g)
    · have hMg_pos : 0 < ∑ i : Fin r, projMult (P i) g := by
        by_contra h0; push Not at h0
        have h0' : ∑ i : Fin r, projMult (P i) g = 0 := by omega
        have hMh_pos : 0 < ∑ i : Fin r, projMult (P i) h := by omega
        rw [h0', mul_zero] at hcmp
        have : 0 < g.totalDegree * ∑ i : Fin r, projMult (P i) h := Nat.mul_pos hdg_pos hMh_pos
        omega
      obtain ⟨dq, q, hdq, hq, hqirr, hqdvd, hMq, hle⟩ :=
        ih g.totalDegree (by omega) hdg_pos hg hgne hMg_pos
      refine ⟨dq, q, hdq, hq, hqirr, dvd_trans hqdvd (hmul ▸ dvd_mul_right g h),
        hMq, le_trans hle ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : g.totalDegree * ∑ i : Fin r, projMult (P i) f ≤
          d * ∑ i : Fin r, projMult (P i) g := by
        rw [hMadd, ← hdegsum]
        nlinarith
      exact_mod_cast hnat
    · push Not at hcmp
      have hMh_pos : 0 < ∑ i : Fin r, projMult (P i) h := by
        by_contra h0; push Not at h0
        have h0' : ∑ i : Fin r, projMult (P i) h = 0 := by omega
        rw [h0', mul_zero] at hcmp
        omega
      obtain ⟨dq, q, hdq, hq, hqirr, hqdvd, hMq, hle⟩ :=
        ih h.totalDegree (by omega) hdh_pos hh hhne hMh_pos
      refine ⟨dq, q, hdq, hq, hqirr, dvd_trans hqdvd (hmul ▸ dvd_mul_left h g),
        hMq, le_trans hle ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnat : h.totalDegree * ∑ i : Fin r, projMult (P i) f ≤
          d * ∑ i : Fin r, projMult (P i) h := by
        rw [hMadd, ← hdegsum]
        nlinarith
      exact_mod_cast hnat

/-- The set of Seshadri ratios `d / ∑_i mult_{P_i}(f)` over irreducible homogeneous forms
`f ∈ S_d(L)` of degree `d ≥ 1` with `∑_i mult_{P_i}(f) > 0`. -/
@[expose] def seshadriSet {L : Type*} [Field L] {r : ℕ}
    (P : Fin r → ProjPlane L) : Set ℝ :=
  {x : ℝ | ∃ (d : ℕ) (f : MvPolynomial (Fin 3) L),
    0 < d ∧ f.IsHomogeneous d ∧ Irreducible f ∧
    0 < ∑ i : Fin r, projMult (P i) f ∧
    x = (d : ℝ) / ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ)}

/-- The multipoint Seshadri constant `ε(ℙ²; P₁, …, P_r)` (Section 1.1). -/
@[expose] noncomputable def seshadriConst {L : Type*} [Field L] {r : ℕ}
    (P : Fin r → ProjPlane L) : ℝ :=
  sInf (seshadriSet P)

theorem seshadriSet_bddBelow {L : Type*} [Field L] {r : ℕ}
    (P : Fin r → ProjPlane L) : BddBelow (seshadriSet P) := by
  refine ⟨0, ?_⟩
  rintro x ⟨d, f, hd, _, _, hM, rfl⟩
  positivity

/-- **Upper bound `ε(ℙ²; P₁, …, P_r) ≤ 1 / √r`** (Section 1.1):
Holds for every field `L`, every `r ≥ 1`, and every `r`-tuple `P : Fin r → ℙ²(L)`. -/
theorem seshadriConst_le_inv_sqrt {L : Type*} [Field L] {r : ℕ} (hr : 1 ≤ r)
    (P : Fin r → ProjPlane L) :
    seshadriConst P ≤ 1 / Real.sqrt r := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      seshadriConst P ≤ ((Nat.sqrt (r * m * (m + 1)) + 1 : ℕ) : ℝ) / ((r * m : ℕ) : ℝ) := by
    intro m hm
    let dm : ℕ := Nat.sqrt (r * m * (m + 1)) + 1
    have hlt_prod : r * (m * (m + 1)) < (dm + 1) * (dm + 2) := by
      have hsq : r * m * (m + 1) < dm * dm := by
        simpa [dm] using Nat.lt_succ_sqrt (r * m * (m + 1))
      have : dm * dm < (dm + 1) * (dm + 2) := by nlinarith
      nlinarith
    have hlt : ∑ _i : Fin r, m * (m + 1) / 2 < (dm + 1) * (dm + 2) / 2 := by
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have he1 : m * (m + 1) = 2 * (m * (m + 1) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd).symm
      have he2 : (dm + 1) * (dm + 2) = 2 * ((dm + 1) * (dm + 2) / 2) :=
        (Nat.mul_div_cancel' (Nat.even_mul_succ_self (dm + 1)).two_dvd).symm
      have h2lt : 2 * (r * (m * (m + 1) / 2)) < 2 * ((dm + 1) * (dm + 2) / 2) := by
        calc 2 * (r * (m * (m + 1) / 2)) = r * (2 * (m * (m + 1) / 2)) := by ring
          _ = r * (m * (m + 1)) := by rw [← he1]
          _ < (dm + 1) * (dm + 2) := hlt_prod
          _ = 2 * ((dm + 1) * (dm + 2) / 2) := he2
      omega
    obtain ⟨f, hf, hfne, hmult⟩ := exists_form_of_rank_bound P dm (fun _ => m) hlt
    have hMge : r * m ≤ ∑ i : Fin r, projMult (P i) f := by
      calc r * m = ∑ _i : Fin r, m := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin r, projMult (P i) f := by
            apply Finset.sum_le_sum
            intro i _
            have hbdd : BddAbove {t : ℕ | projHasMultGe (P i) t f} :=
              ⟨dm, fun t ht => projHasMultGe_le_deg (P i) hf hfne ht⟩
            exact le_csSup hbdd (hmult i)
    have hMpos : 0 < ∑ i : Fin r, projMult (P i) f := by
      have : 0 < r * m := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨dq, q, hdq, hq, hqirr, _, hMq, hle⟩ :=
      exists_irreducible_factor_ratio_le P dm (by omega) hf hfne hMpos
    have hmem : (dq : ℝ) / ((∑ i : Fin r, projMult (P i) q : ℕ) : ℝ) ∈ seshadriSet P :=
      ⟨dq, q, hdq, hq, hqirr, hMq, rfl⟩
    have hinf_le : seshadriConst P ≤ (dq : ℝ) / ((∑ i : Fin r, projMult (P i) q : ℕ) : ℝ) :=
      csInf_le (seshadriSet_bddBelow P) hmem
    have hdiv_le : (dm : ℝ) / ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) ≤
        (dm : ℝ) / ((r * m : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg dm) (by positivity)
      exact_mod_cast hMge
    exact le_trans hinf_le (le_trans hle hdiv_le)
  by_contra hgt
  push Not at hgt
  set δ : ℝ := seshadriConst P - 1 / Real.sqrt r
  have hδ : 0 < δ := by linarith
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_gt ((Real.sqrt r + 1) / (δ * (r : ℝ)))
  let m' : ℕ := max m 1
  have hm'1 : 1 ≤ m' := le_max_right m 1
  have hm'_gt : (Real.sqrt r + 1) / (δ * (r : ℝ)) < (m' : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
  have hbound := hstep m' hm'1
  have hnsqrt : ((Nat.sqrt (r * m' * (m' + 1)) : ℕ) : ℝ) ≤ ((m' : ℝ) + 1) * Real.sqrt r := by
    have hsq1 : (Nat.sqrt (r * m' * (m' + 1))) ^ 2 ≤ r * m' * (m' + 1) := by
      simpa [sq] using Nat.sqrt_le (r * m' * (m' + 1))
    have hsqR : ((Nat.sqrt (r * m' * (m' + 1)) : ℕ) : ℝ) ^ 2 ≤
        (((m' : ℝ) + 1) * Real.sqrt r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsq1' : ((Nat.sqrt (r * m' * (m' + 1)) : ℕ) : ℝ) ^ 2 ≤
          (r : ℝ) * (m' : ℝ) * ((m' : ℝ) + 1) := by
        exact_mod_cast hsq1
      nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) m']
    nlinarith [sq_nonneg (((m' : ℝ) + 1) * Real.sqrt r -
      ((Nat.sqrt (r * m' * (m' + 1)) : ℕ) : ℝ)),
      mul_nonneg (by positivity : (0 : ℝ) ≤ (m' : ℝ) + 1) hsr_pos.le,
      Nat.cast_nonneg (α := ℝ) (Nat.sqrt (r * m' * (m' + 1)))]
  have hrm'_pos : (0 : ℝ) < (r : ℝ) * (m' : ℝ) := by positivity
  have hmul_lt : Real.sqrt r + 1 < δ * ((r : ℝ) * (m' : ℝ)) := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ * (r : ℝ))).mp hm'_gt
    nlinarith
  have hdiv_lt : (((Nat.sqrt (r * m' * (m' + 1)) + 1 : ℕ) : ℝ) / ((r * m' : ℕ) : ℝ)) <
      1 / Real.sqrt r + δ := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, div_lt_iff₀ hrm'_pos]
    have h1 : (1 / Real.sqrt r) * ((r : ℝ) * (m' : ℝ)) = (m' : ℝ) * Real.sqrt r := by
      have hsq : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt (by positivity)
      field_simp [hsr_pos.ne']
      nlinarith
    nlinarith
  linarith

/-- **Seshadri constant evaluation and unattained infimum** (Section 1.1):
Whenever `P : Fin r → ℙ²(L)` (`r ≥ 1`) satisfies the strict Nagata inequality,
`ε(ℙ²; P₁, …, P_r) = 1 / √r` and the infimum is never attained (`1 / √r ∉ seshadriSet P`). -/
theorem seshadriConst_eq_and_unattained {L : Type*} [Field L] {r : ℕ} (hr : 1 ≤ r)
    (P : Fin r → ProjPlane L)
    (hstrict : ∀ {d : ℕ}, 0 < d → ∀ {f : MvPolynomial (Fin 3) L},
      f.IsHomogeneous d → f ≠ 0 →
      ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) < (d : ℝ) * Real.sqrt r) :
    seshadriConst P = 1 / Real.sqrt r ∧
      (∀ x ∈ seshadriSet P, 1 / Real.sqrt r < x) ∧
      (1 / Real.sqrt r ∉ seshadriSet P) := by
  have hstrict_mem : ∀ x ∈ seshadriSet P, 1 / Real.sqrt r < x := by
    rintro x ⟨d, f, hd, hf, hfirr, hMpos, rfl⟩
    have hlt := hstrict hd hf hfirr.ne_zero
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by positivity)
    have hM_posR : (0 : ℝ) < ((∑ i : Fin r, projMult (P i) f : ℕ) : ℝ) := by exact_mod_cast hMpos
    rw [div_lt_div_iff₀ hsr_pos hM_posR]
    linarith
  have hne : (seshadriSet P).Nonempty := by
    let d1 : ℕ := Nat.sqrt (2 * r) + 1
    have hlt : ∑ _i : Fin r, 1 * (1 + 1) / 2 < (d1 + 1) * (d1 + 2) / 2 := by
      rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hsq : 2 * r < d1 * d1 := by simpa [d1] using Nat.lt_succ_sqrt (2 * r)
      have he2 : 2 ∣ (d1 + 1) * (d1 + 2) := (Nat.even_mul_succ_self (d1 + 1)).two_dvd
      have : d1 * d1 < (d1 + 1) * (d1 + 2) := by nlinarith
      omega
    obtain ⟨f, hf, hfne, hmult⟩ := exists_form_of_rank_bound P d1 (fun _ => 1) hlt
    have hMpos : 0 < ∑ i : Fin r, projMult (P i) f := by
      have hle : r ≤ ∑ i : Fin r, projMult (P i) f := by
        calc r = ∑ _i : Fin r, 1 := by simp
          _ ≤ ∑ i : Fin r, projMult (P i) f := by
              apply Finset.sum_le_sum
              intro i _
              have hbdd : BddAbove {t : ℕ | projHasMultGe (P i) t f} :=
                ⟨d1, fun t ht => projHasMultGe_le_deg (P i) hf hfne ht⟩
              exact le_csSup hbdd (hmult i)
      omega
    obtain ⟨dq, q, hdq, hq, hqirr, _, hMq, _⟩ :=
      exists_irreducible_factor_ratio_le P d1 (by omega) hf hfne hMpos
    exact ⟨_, dq, q, hdq, hq, hqirr, hMq, rfl⟩
  have hge : 1 / Real.sqrt r ≤ seshadriConst P :=
    le_csInf hne (fun x hx => le_of_lt (hstrict_mem x hx))
  have hle : seshadriConst P ≤ 1 / Real.sqrt r := seshadriConst_le_inv_sqrt hr P
  refine ⟨le_antisymm hle hge, hstrict_mem, ?_⟩
  intro hmem
  exact lt_irrefl _ (hstrict_mem _ hmem)

/-- **Seshadri constant at the geometric generic `r`-tuple** (Section 1.1 & Abstract):
For any field `k` of arbitrary characteristic and `r ≥ 10`, at the geometric generic `r`-tuple
`P_i = (X_i : Y_i : 1) ∈ ℙ²(F̄)`, `ε(ℙ²; P₁, …, P_r) = 1 / √r` and the infimum is unattained. -/
theorem seshadriConst_generic (k : Type*) [Field k] {r : ℕ} (hr : 10 ≤ r) :
    let P : Fin r → ProjPlane (GenericAlgClosure k r) :=
      fun i => ProjPlane.chart2 (genericPoints k r i).1 (genericPoints k r i).2
    seshadriConst P = 1 / Real.sqrt r ∧ (1 / Real.sqrt r ∉ seshadriSet P) := by
  intro P
  have h := seshadriConst_eq_and_unattained (by omega : 1 ≤ r) P (by
    intro d hd f hf hfne
    have hlt := theorem1_2_strict_nagata k hr hd hf hfne
    have heq : ∑ i : Fin r, projMult (P i) f =
        ∑ i : Fin r, mult (genericPoints k r i).1 (genericPoints k r i).2 f := by
      apply Finset.sum_congr rfl
      intro i _
      exact projMult_chart2 (genericPoints k r i).1 (genericPoints k r i).2 hf hfne
    rw [heq]
    exact hlt)
  exact ⟨h.1, h.2.2⟩

/-- **Seshadri constant for very general `k`-rational tuples** (Section 1.1 & Abstract):
For any uncountable field `k` and `r ≥ 10`, for very general `Q ∈ 𝒰_r(k)`,
`ε(ℙ²; Q₁, …, Q_r) = 1 / √r` and the infimum is unattained. -/
theorem seshadriConst_very_general (k : Type*) [Field k] [Uncountable k] {r : ℕ} (hr : 10 ≤ r) :
    @IsVeryGeneral (ConfigSpace k r) (configZariskiTopology k r)
      (fun Q =>
        seshadriConst (configEmbed k r Q) = 1 / Real.sqrt r ∧
        (1 / Real.sqrt r ∉ seshadriSet (configEmbed k r Q))) := by
  obtain ⟨ι, hι, S, hSclosed, hSprop, hSsub⟩ := theorem1_2_very_general k hr
  refine ⟨ι, hι, S, hSclosed, hSprop, ?_⟩
  intro Q hQ
  have h := seshadriConst_eq_and_unattained (by omega : 1 ≤ r) (configEmbed k r Q)
    (fun {_} hd {_} hf hfne => hSsub Q hQ hd hf hfne)
  exact ⟨h.1, h.2.2⟩

end SeshadriConstant

end NagataElementary
