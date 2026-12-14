/-
Lean 4 formalization of Proposition 3.2 (Basis, formal cubic G, and leading-term lifting L_{e,ℓ})
of "Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf; revised from v9-edited).
-/
module

public import PaperLib.AlgebraicGeometry.Nagata.Section3

public section

open Finset MvPolynomial LaurentPolynomial

namespace NagataElementary

section Prop3_2

/-- The triple `A = (T_{3,0}(z), T_{3,1}(z), T_{3,2}(z))` in `Θ_3`. -/
@[expose] noncomputable def thetaA (κ : Type*) [Field κ] (N : ℕ) (hN : 0 < N) :
    Fin 3 → LSeries κ :=
  fun i => thetaSeries κ N 3 hN (by omega) (i.1 : ℤ)

/-- The scaled triple `B = (T_{3,0}(t^b u), T_{3,1}(t^b u), T_{3,2}(t^b u))`. -/
@[expose] noncomputable def thetaB (κ : Type*) [Field κ] (N : ℕ) (hN : 0 < N) (b : ℤ) :
    Fin 3 → LSeries κ :=
  fun i => thetaSeriesScaled κ N 3 hN (by omega) b (i.1 : ℤ)

/-- The mod-`t` reduction `Ā = (1 + z^3, z, z^2)` in `κ[z, z⁻¹]`. -/
@[expose] noncomputable def thetaAbar (κ : Type*) [Field κ] : Fin 3 → LaurentPolynomial κ
  | ⟨0, _⟩ => 1 + LaurentPolynomial.T 3
  | ⟨1, _⟩ => LaurentPolynomial.T 1
  | ⟨2, _⟩ => LaurentPolynomial.T 2

theorem thetaA_mem_ThetaSpace {κ : Type*} [Field κ] {N : ℕ} (hN : 0 < N) (i : Fin 3) :
    thetaA κ N hN i ∈ ThetaSpace κ N 3 :=
  thetaSeries_mem_ThetaSpace hN (by omega) _

theorem thetaExp_three_nonneg {N : ℕ} (hN : 0 < N) (i : Fin 3) (ν : ℤ) :
    0 ≤ thetaExp N 3 0 (i.1 : ℤ) ν := by
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  fin_cases i
  · change 0 ≤ thetaExp N 3 0 0 ν
    have h2 := two_mul_thetaExp N 3 0 0 ν
    have hnn : 0 ≤ ν * (ν - 1) := by rcases le_or_gt ν 0 with hle | hgt <;> nlinarith
    have h3 : 2 * thetaExp N 3 0 0 ν = 3 * (N : ℤ) * (ν * (ν - 1)) := by
      push_cast at h2; linarith
    nlinarith
  · change 0 ≤ thetaExp N 3 0 1 ν
    have h2 := two_mul_thetaExp N 3 0 1 ν
    have hnn : 0 ≤ 3 * ν ^ 2 - ν := by rcases le_or_gt ν 0 with hle | hgt <;> nlinarith
    have h3 : 2 * thetaExp N 3 0 1 ν = (N : ℤ) * (3 * ν ^ 2 - ν) := by
      push_cast at h2; linarith
    nlinarith
  · change 0 ≤ thetaExp N 3 0 2 ν
    have h2 := two_mul_thetaExp N 3 0 2 ν
    have hnn : 0 ≤ 3 * ν ^ 2 + ν := by rcases le_or_gt ν 0 with hle | hgt <;> nlinarith
    have h3 : 2 * thetaExp N 3 0 2 ν = (N : ℤ) * (3 * ν ^ 2 + ν) := by
      push_cast at h2; linarith
    nlinarith

theorem isIntegralSeries_thetaA {κ : Type*} [Field κ] {N : ℕ} (hN : 0 < N) (i : Fin 3) :
    isIntegralSeries (thetaA κ N hN i) := by
  classical
  intro d hd
  ext k
  rw [thetaA, thetaSeries, coeff_thetaSeriesScaled_z]
  change (if ∃ ν : ℤ, (i.1 : ℤ) + (3 : ℕ) * ν = k ∧
      thetaExp N 3 0 (i.1 : ℤ) ν = d then (1 : κ) else 0) = 0
  rw [ite_eq_right_iff]
  rintro ⟨ν, _, hνd⟩
  have hge := thetaExp_three_nonneg hN i ν
  omega

theorem coeff_zero_thetaA {κ : Type*} [Field κ] {N : ℕ} (hN : 0 < N) (i : Fin 3) :
    (thetaA κ N hN i).coeff 0 = thetaAbar κ i := by
  classical
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  ext k
  rw [thetaA, thetaSeries, coeff_thetaSeriesScaled_z]
  fin_cases i
  · change (if ∃ ν : ℤ, 0 + 3 * ν = k ∧ thetaExp N 3 0 0 ν = 0 then (1 : κ) else 0) =
      (1 + LaurentPolynomial.T 3 : LaurentPolynomial κ).coeff k
    have hiff : (∃ ν : ℤ, 0 + 3 * ν = k ∧ thetaExp N 3 0 0 ν = 0) ↔ (k = 0 ∨ k = 3) := by
      constructor
      · rintro ⟨ν, hk, hd⟩
        have h2 := two_mul_thetaExp N 3 0 0 ν
        have h3 : 2 * thetaExp N 3 0 0 ν = 3 * (N : ℤ) * (ν * (ν - 1)) := by
          push_cast at h2; linarith
        have hprod : ν * (ν - 1) = 0 := by nlinarith
        rcases mul_eq_zero.mp hprod with rfl | h1
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨0, by simp, by simp [thetaExp]⟩
        · exact ⟨1, by simp, by simp [thetaExp]⟩
    have h1 : ((1 : LaurentPolynomial κ) + LaurentPolynomial.T 3).coeff k =
        if k = 0 ∨ k = 3 then 1 else 0 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have c0 : (1 : LaurentPolynomial κ).coeff k = if (0 : ℤ) = k then 1 else 0 := by
        change (Finsupp.single (0 : ℤ) (1 : κ)) k = _
        simp [Finsupp.single_apply]
      have c3 : (LaurentPolynomial.T 3 : LaurentPolynomial κ).coeff k =
          if (3 : ℤ) = k then 1 else 0 := by
        change (Finsupp.single (3 : ℤ) (1 : κ)) k = _
        simp [Finsupp.single_apply]
      rw [c0, c3]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk3 : k = 3
        · subst hk3; simp
        · simp [Ne.symm hk0, Ne.symm hk3, hk0, hk3]
    rw [h1]
    simp only [hiff]
  · change (if ∃ ν : ℤ, 1 + 3 * ν = k ∧ thetaExp N 3 0 1 ν = 0 then (1 : κ) else 0) =
      (LaurentPolynomial.T 1 : LaurentPolynomial κ).coeff k
    have hiff : (∃ ν : ℤ, 1 + 3 * ν = k ∧ thetaExp N 3 0 1 ν = 0) ↔ k = 1 := by
      constructor
      · rintro ⟨ν, hk, hd⟩
        have h2 := two_mul_thetaExp N 3 0 1 ν
        have h3 : 2 * thetaExp N 3 0 1 ν = (N : ℤ) * (3 * ν ^ 2 - ν) := by
          push_cast at h2; linarith
        have hν0 : ν = 0 := by
          have hz : 3 * ν ^ 2 - ν = 0 := by nlinarith
          rcases lt_trichotomy ν 0 with hlt | rfl | hgt
          · nlinarith
          · rfl
          · nlinarith
        omega
      · rintro rfl; exact ⟨0, by simp, by simp [thetaExp]⟩
    have c1 : (LaurentPolynomial.T 1 : LaurentPolynomial κ).coeff k =
        if k = 1 then 1 else 0 := by
      change (Finsupp.single (1 : ℤ) (1 : κ)) k = _
      simp [Finsupp.single_apply, eq_comm]
    rw [c1]
    simp only [hiff]
  · change (if ∃ ν : ℤ, 2 + 3 * ν = k ∧ thetaExp N 3 0 2 ν = 0 then (1 : κ) else 0) =
      (LaurentPolynomial.T 2 : LaurentPolynomial κ).coeff k
    have hiff : (∃ ν : ℤ, 2 + 3 * ν = k ∧ thetaExp N 3 0 2 ν = 0) ↔ k = 2 := by
      constructor
      · rintro ⟨ν, hk, hd⟩
        have h2 := two_mul_thetaExp N 3 0 2 ν
        have h3 : 2 * thetaExp N 3 0 2 ν = (N : ℤ) * (3 * ν ^ 2 + ν) := by
          push_cast at h2; linarith
        have hν0 : ν = 0 := by
          have hz : 3 * ν ^ 2 + ν = 0 := by nlinarith
          rcases lt_trichotomy ν 0 with hlt | rfl | hgt
          · nlinarith
          · rfl
          · nlinarith
        omega
      · rintro rfl; exact ⟨0, by simp, by simp [thetaExp]⟩
    have c2 : (LaurentPolynomial.T 2 : LaurentPolynomial κ).coeff k =
        if k = 2 then 1 else 0 := by
      change (Finsupp.single (2 : ℤ) (1 : κ)) k = _
      simp [Finsupp.single_apply, eq_comm]
    rw [c2]
    simp only [hiff]

theorem isIntegralSeries_zero {κ : Type*} [Field κ] : isIntegralSeries (0 : LSeries κ) := by
  intro d _; simp

theorem isIntegralSeries_one {κ : Type*} [Field κ] : isIntegralSeries (1 : LSeries κ) := by
  intro d hd
  rw [HahnSeries.coeff_one]; split_ifs with h0 <;> [omega; rfl]

theorem isIntegralSeries_add {κ : Type*} [Field κ] {F G : LSeries κ}
    (hF : isIntegralSeries F) (hG : isIntegralSeries G) : isIntegralSeries (F + G) := by
  intro d hd; simp [hF d hd, hG d hd]

theorem isIntegralSeries_mul {κ : Type*} [Field κ] {F G : LSeries κ}
    (hF : isIntegralSeries F) (hG : isIntegralSeries G) : isIntegralSeries (F * G) := by
  intro d hd
  rw [HahnSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_antidiagonal] at hx
  rcases lt_or_ge x.1 0 with h1 | h1
  · simp [hF x.1 h1]
  · have h2 : x.2 < 0 := by omega
    simp [hG x.2 h2]

theorem coeff_zero_mul_of_isIntegral {κ : Type*} [Field κ] {F G : LSeries κ}
    (hF : isIntegralSeries F) (hG : isIntegralSeries G) :
    (F * G).coeff 0 = F.coeff 0 * G.coeff 0 := by
  classical
  rw [HahnSeries.coeff_mul]
  by_cases h0 : (0, 0) ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support 0
  · rw [Finset.sum_eq_single (0, 0)]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      rcases lt_or_ge x.1 0 with h1 | h1
      · simp [hF x.1 h1]
      · rcases lt_or_ge x.2 0 with h2 | h2
        · simp [hG x.2 h2]
        · exfalso; apply hne; ext <;> omega
    · intro hnot; exact absurd h0 hnot
  · rw [Finset.mem_antidiagonal] at h0
    have hzero : F.coeff 0 = 0 ∨ G.coeff 0 = 0 := by
      by_contra hboth
      push Not at hboth
      exact h0 ⟨hboth.1, hboth.2, add_zero 0⟩
    have hsum : ∑ x ∈ Finset.antidiagonal F.isPWO_support G.isPWO_support 0,
        F.coeff x.1 * G.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      rcases lt_or_ge x.1 0 with h1 | h1
      · simp [hF x.1 h1]
      · rcases lt_or_ge x.2 0 with h2 | h2
        · simp [hG x.2 h2]
        · have hx0 : x = (0, 0) := by ext <;> omega
          rw [hx0]
          rcases hzero with h | h <;> simp [h]
    rw [hsum]
    rcases hzero with h | h <;> simp [h]

theorem isIntegralSeries_pow {κ : Type*} [Field κ] {F : LSeries κ}
    (hF : isIntegralSeries F) (n : ℕ) : isIntegralSeries (F ^ n) := by
  induction n with
  | zero => simpa using isIntegralSeries_one
  | succ n ih => rw [pow_succ]; exact isIntegralSeries_mul ih hF

theorem coeff_zero_pow_of_isIntegral {κ : Type*} [Field κ] {F : LSeries κ}
    (hF : isIntegralSeries F) (n : ℕ) : (F ^ n).coeff 0 = F.coeff 0 ^ n := by
  induction n with
  | zero => simp [HahnSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, coeff_zero_mul_of_isIntegral (isIntegralSeries_pow hF n) hF, ih]

/-- A scalar `c ∈ K = κ((t))` is integral (lies in `κ[[t]]`) if all negative coefficients vanish. -/
@[expose] def isIntegralK {κ : Type*} [Field κ] (c : KField κ) : Prop :=
  ∀ d : ℤ, d < 0 → c.coeff d = 0

theorem isIntegralSeries_embedK_iff {κ : Type*} [Field κ] (c : KField κ) :
    isIntegralSeries (embedK κ c) ↔ isIntegralK c := by
  constructor
  · intro h d hd
    have h0 := h d hd
    have hc := congrArg (fun p : LaurentPolynomial κ => p.coeff 0) h0
    simpa [coeff_embedK] using hc
  · intro h d hd
    simp [coeff_embedK, h d hd]

theorem isIntegralSeries_smul {κ : Type*} [Field κ] {c : KField κ} {F : LSeries κ}
    (hc : isIntegralK c) (hF : isIntegralSeries F) : isIntegralSeries (c • F) :=
  isIntegralSeries_mul ((isIntegralSeries_embedK_iff c).mpr hc) hF

theorem coeff_zero_smul_of_isIntegral {κ : Type*} [Field κ] {c : KField κ} {F : LSeries κ}
    (hc : isIntegralK c) (hF : isIntegralSeries F) :
    (c • F).coeff 0 = c.coeff 0 • F.coeff 0 := by
  change (embedK κ c * F).coeff 0 = _
  rw [coeff_zero_mul_of_isIntegral ((isIntegralSeries_embedK_iff c).mpr hc) hF,
    coeff_embedK, LaurentPolynomial.smul_eq_C_mul]

/-- The `3D` degree-`D` standard monomials of `⟨G_0⟩ = ⟨x_0 x_1 x_2 - x_1^3 - x_2^3⟩`
for `D ≥ 1`, indexed by `Fin (3 * D)`. -/
@[expose] noncomputable def stdMonom (R : Type*) [CommSemiring R] (D : ℕ) (idx : Fin (3 * D)) :
    MvPolynomial (Fin 3) R :=
  if idx.1 = 0 then
    MvPolynomial.X 0 ^ D
  else if idx.1 < D then
    MvPolynomial.X 0 ^ (D - idx.1) * MvPolynomial.X 1 ^ idx.1
  else if idx.1 < 2 * D - 1 then
    let k := idx.1 - (D - 1)
    MvPolynomial.X 0 ^ (D - k) * MvPolynomial.X 2 ^ k
  else
    let j := idx.1 - (2 * D - 1)
    MvPolynomial.X 1 ^ (D - j) * MvPolynomial.X 2 ^ j

theorem stdMonom_isHomogeneous {R : Type*} [CommSemiring R] {D : ℕ} (hD : 0 < D)
    (idx : Fin (3 * D)) : (stdMonom R D idx).IsHomogeneous D := by
  unfold stdMonom
  split_ifs with h0 h1 h2
  · simpa using (MvPolynomial.isHomogeneous_X R (0 : Fin 3)).pow D
  · have h := ((MvPolynomial.isHomogeneous_X R (0 : Fin 3)).pow (D - idx.1)).mul
      ((MvPolynomial.isHomogeneous_X R (1 : Fin 3)).pow idx.1)
    rwa [show 1 * (D - idx.1) + 1 * idx.1 = D by omega] at h
  · have h := ((MvPolynomial.isHomogeneous_X R (0 : Fin 3)).pow (D - (idx.1 - (D - 1)))).mul
      ((MvPolynomial.isHomogeneous_X R (2 : Fin 3)).pow (idx.1 - (D - 1)))
    rwa [show 1 * (D - (idx.1 - (D - 1))) + 1 * (idx.1 - (D - 1)) = D by omega] at h
  · have h := ((MvPolynomial.isHomogeneous_X R (1 : Fin 3)).pow (D - (idx.1 - (2 * D - 1)))).mul
      ((MvPolynomial.isHomogeneous_X R (2 : Fin 3)).pow (idx.1 - (2 * D - 1)))
    rwa [show 1 * (D - (idx.1 - (2 * D - 1))) + 1 * (idx.1 - (2 * D - 1)) = D by omega] at h

theorem aeval_thetaA_mem_ThetaSpace_of_homog {κ : Type*} [Field κ] {N D : ℕ} (hN : 0 < N)
    (f : MvPolynomial (Fin 3) (KField κ)) (hf : f.IsHomogeneous D) :
    MvPolynomial.aeval (thetaA κ N hN) f ∈ ThetaSpace κ N (3 * D) := by
  classical
  have hdecom : f = ∑ s ∈ f.support, MvPolynomial.monomial s (f.coeff s) := f.as_sum
  rw [hdecom, map_sum]
  apply Submodule.sum_mem
  intro s hs
  have hdeg : ∑ i : Fin 3, s i = D := by
    have hcoeff : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hsum := hf hcoeff
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsum
    simpa using hsum
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  apply (ThetaSpace κ N (3 * D)).smul_mem
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : (∏ i : Fin 3, thetaA κ N hN i ^ s i) =
      thetaA κ N hN 0 ^ s 0 * (thetaA κ N hN 1 ^ s 1 * thetaA κ N hN 2 ^ s 2) := by
    simp [Fin.prod_univ_three, mul_assoc]
  rw [hprod]
  have hpow : ∀ (i : Fin 3) (k : ℕ), thetaA κ N hN i ^ k ∈ ThetaSpace κ N (3 * k) := by
    intro i k
    induction k with
    | zero =>
      simp only [pow_zero, mul_zero]
      intro j
      ext d
      have hsm : (HahnSeries.single ((N : ℤ) * j) (1 : κ) * zCoeff (1 : LSeries κ) j).coeff d =
          (zCoeff (1 : LSeries κ) j).coeff (d - (N : ℤ) * j) := by
        have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
          (x := zCoeff (1 : LSeries κ) j) (a := d - (N : ℤ) * j) (b := (N : ℤ) * j)
        simpa [sub_add_cancel] using this
      rw [hsm]
      simp only [coeff_zCoeff, Nat.cast_zero, add_zero]
      by_cases hj : j = 0
      · subst hj; simp
      · have h1 : ∀ e : ℤ, ((1 : LSeries κ).coeff e).coeff j = 0 := by
          intro e
          rw [HahnSeries.coeff_one]
          split_ifs
          · change (Finsupp.single (0 : ℤ) (1 : κ)) j = 0
            simp [Ne.symm hj]
          · simp
        rw [h1, h1]
    | succ k ih =>
      rw [pow_succ, show 3 * (k + 1) = 3 * k + 3 by omega]
      exact mul_mem_ThetaSpace ih (thetaA_mem_ThetaSpace hN i)
  have hsum3 : 3 * D = 3 * s 0 + (3 * s 1 + 3 * s 2) := by
    simp [Fin.sum_univ_three] at hdeg; omega
  rw [hsum3]
  exact mul_mem_ThetaSpace (hpow 0 (s 0))
    (mul_mem_ThetaSpace (hpow 1 (s 1)) (hpow 2 (s 2)))

/-! #### Helper lemmas on coefficients of `(1 + T 3)^m * T a` -/

theorem coeff_mul_T {κ : Type*} [Field κ] (p : LaurentPolynomial κ) (a r : ℤ) :
    (p * LaurentPolynomial.T a).coeff r = p.coeff (r - a) := by
  have h1 : (LaurentPolynomial.T a : LaurentPolynomial κ) = AddMonoidAlgebra.single a 1 := rfl
  rw [h1, AddMonoidAlgebra.coeff_mul]
  have hsupp : (AddMonoidAlgebra.single a (1 : κ) : LaurentPolynomial κ).coeff.support = {a} := by
    change (Finsupp.single a (1 : κ)).support = {a}
    exact Finsupp.support_single a one_ne_zero
  simp only [Finsupp.sum, hsupp, Finset.sum_singleton]
  have hc1 : (AddMonoidAlgebra.single a (1 : κ) : LaurentPolynomial κ).coeff a = 1 := by
    change (Finsupp.single a (1 : κ)) a = 1
    simp
  simp only [hc1, mul_one]
  by_cases hmem : r - a ∈ p.coeff.support
  · rw [Finset.sum_eq_single (r - a)]
    · simp
    · intro x _ hne
      rw [ite_eq_right_iff]; intro hEq; exfalso; apply hne; omega
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · symm
      simpa [Finsupp.mem_support_iff] using hmem
    · intro x hx
      rw [ite_eq_right_iff]
      intro hEq
      have : x = r - a := by omega
      exact absurd (this ▸ hx) hmem

theorem coeff_one_add_T3_pow_eq_zero_of_lt {κ : Type*} [Field κ] (m : ℕ) {r : ℤ} (hr : r < 0) :
    ((1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ m).coeff r = 0 := by
  induction m generalizing r with
  | zero =>
    change (Finsupp.single (0 : ℤ) (1 : κ)) r = 0
    simp [ne_of_gt hr]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_T]
    rw [ih hr, ih (by omega), add_zero]

theorem coeff_one_add_T3_pow_eq_zero_of_gt {κ : Type*} [Field κ] (m : ℕ) {r : ℤ}
    (hr : 3 * (m : ℤ) < r) :
    ((1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ m).coeff r = 0 := by
  induction m generalizing r with
  | zero =>
    change (Finsupp.single (0 : ℤ) (1 : κ)) r = 0
    simp only [Nat.cast_zero, mul_zero] at hr
    simp [ne_of_lt hr]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_T]
    push_cast at hr
    rw [ih (by omega), ih (by omega), add_zero]

theorem coeff_one_add_T3_pow_zero {κ : Type*} [Field κ] (m : ℕ) :
    ((1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ m).coeff 0 = 1 := by
  induction m with
  | zero =>
    change (Finsupp.single (0 : ℤ) (1 : κ)) 0 = 1
    simp
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_T, ih,
      coeff_one_add_T3_pow_eq_zero_of_lt m (by omega), add_zero]

theorem coeff_one_add_T3_pow_top {κ : Type*} [Field κ] (m : ℕ) :
    ((1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ m).coeff (3 * (m : ℤ)) = 1 := by
  induction m with
  | zero =>
    change (Finsupp.single (0 : ℤ) (1 : κ)) 0 = 1
    simp
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_T]
    have hgt : 3 * (m : ℤ) < 3 * ((m + 1 : ℕ) : ℤ) := by push_cast; omega
    have hsub : 3 * ((m + 1 : ℕ) : ℤ) - 3 = 3 * (m : ℤ) := by push_cast; ring
    rw [coeff_one_add_T3_pow_eq_zero_of_gt m hgt, hsub, ih, zero_add]

theorem evalBar_stdMonom {κ : Type*} [Field κ] {D : ℕ} (idx : Fin (3 * D)) :
    MvPolynomial.aeval (thetaAbar κ) (stdMonom κ D idx) =
      if idx.1 = 0 then
        (1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ D
      else if idx.1 < D then
        (1 + LaurentPolynomial.T 3) ^ (D - idx.1) * LaurentPolynomial.T (idx.1 : ℤ)
      else if idx.1 < 2 * D - 1 then
        let k := idx.1 - (D - 1)
        (1 + LaurentPolynomial.T 3) ^ (D - k) * LaurentPolynomial.T (2 * (k : ℤ))
      else
        let j := idx.1 - (2 * D - 1)
        LaurentPolynomial.T ((D : ℤ) + (j : ℤ)) := by
  have hTpow : ∀ (a : ℤ) (n : ℕ),
      (LaurentPolynomial.T a : LaurentPolynomial κ) ^ n = LaurentPolynomial.T ((n : ℤ) * a) := by
    intro a n
    induction n with
    | zero => simp [LaurentPolynomial.T_zero]
    | succ n ih =>
      rw [pow_succ, ih, ← LaurentPolynomial.T_add]
      congr 1; push_cast; ring
  unfold stdMonom
  split_ifs with h0 h1 h2
  · simp only [map_pow, MvPolynomial.aeval_X, thetaAbar]
  · simp only [map_mul, map_pow, MvPolynomial.aeval_X, thetaAbar, hTpow, mul_one]
  · simp only [map_mul, map_pow, MvPolynomial.aeval_X, thetaAbar, hTpow]
    congr 2; ring
  · simp only [map_mul, map_pow, MvPolynomial.aeval_X, thetaAbar, hTpow, ← LaurentPolynomial.T_add]
    congr 1
    have hle : idx.1 - (2 * D - 1) ≤ D := by omega
    omega

/-- **Proposition 3.2(i) (mod `t`)**: The `3D` degree-`D` standard monomials of `⟨G_0⟩`
evaluate at `Ā = (1 + z^3, z, z^2)` to a `κ`-linearly independent family in `κ[z, z⁻¹]`. -/
theorem linearIndependent_evalBar_stdMonom {κ : Type*} [Field κ] {D : ℕ} (hD : 0 < D) :
    LinearIndependent κ (fun idx : Fin (3 * D) =>
      MvPolynomial.aeval (thetaAbar κ) (stdMonom κ D idx)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoeff : ∀ r : ℤ,
      ∑ idx : Fin (3 * D), c idx * (MvPolynomial.aeval (thetaAbar κ) (stdMonom κ D idx)).coeff r =
        0 := by
    intro r
    have h := congrArg (fun p : LaurentPolynomial κ => p.coeff r) hc
    rw [laurentCoeff_sum] at h
    simpa [AddMonoidAlgebra.coeff_smul] using h
  -- Step 1: c 0 = 0 from coeff 0.
  have hc0 : c ⟨0, by omega⟩ = 0 := by
    have h0 := hcoeff 0
    rw [Finset.sum_eq_single ⟨0, by omega⟩] at h0
    · rw [evalBar_stdMonom] at h0
      simp only [↓reduceIte, coeff_one_add_T3_pow_zero, mul_one] at h0
      exact h0
    · intro idx _ hne
      have hidx0 : idx.1 ≠ 0 := fun h => hne (Fin.ext h)
      rw [evalBar_stdMonom]
      split_ifs with h1 h2 h3
      · exact absurd h1 hidx0
      · rw [coeff_mul_T, coeff_one_add_T3_pow_eq_zero_of_lt _ (by omega), mul_zero]
      · rw [coeff_mul_T, coeff_one_add_T3_pow_eq_zero_of_lt _ (by omega), mul_zero]
      · have : (LaurentPolynomial.T ((D : ℤ) + ((idx.1 - (2 * D - 1) : ℕ) : ℤ)) :
            LaurentPolynomial κ).coeff 0 = 0 := by
          change (Finsupp.single _ (1 : κ)) 0 = 0
          simp [Finsupp.single_apply]; omega
        rw [this, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Step 2: By strong induction on k ∈ {1, ..., D-1}, both c(k) = 0 and c(D - 1 + k) = 0.
  have hmid : ∀ k : ℕ, 1 ≤ k → ∀ hkD : k < D,
      c ⟨k, by omega⟩ = 0 ∧ c ⟨D - 1 + k, by omega⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkD
      have hck : c ⟨k, by omega⟩ = 0 := by
        have hk := hcoeff (k : ℤ)
        rw [Finset.sum_eq_single ⟨k, by omega⟩] at hk
        · rw [evalBar_stdMonom] at hk
          have hne0 : ¬(k = 0) := by omega
          simp only [hne0, hkD, ↓reduceIte, coeff_mul_T, sub_self,
            coeff_one_add_T3_pow_zero, mul_one] at hk
          exact hk
        · intro idx _ hne
          by_cases h0 : idx.1 = 0
          · have : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [this, hc0, zero_mul]
          · by_cases hlt1 : idx.1 < D
            · by_cases hlt_k : idx.1 < k
              · have hprev := (ih idx.1 hlt_k (by omega) hlt1).1
                have : idx = ⟨idx.1, by omega⟩ := Fin.ext rfl
                rw [this, hprev, zero_mul]
              · have hgt_k : k < idx.1 := by
                  have : idx.1 ≠ k := fun h => hne (Fin.ext h)
                  omega
                rw [evalBar_stdMonom]
                simp only [h0, hlt1, ↓reduceIte, coeff_mul_T]
                rw [coeff_one_add_T3_pow_eq_zero_of_lt _ (by omega), mul_zero]
            · by_cases hlt2 : idx.1 < 2 * D - 1
              · let k' := idx.1 - (D - 1)
                have hk'def : k' = idx.1 - (D - 1) := rfl
                by_cases hlt_k : k' < k
                · have hprev := (ih k' hlt_k (by omega) (by omega)).2
                  have : idx = ⟨D - 1 + k', by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [this, hprev, zero_mul]
                · rw [evalBar_stdMonom]
                  simp only [h0, hlt1, hlt2, ↓reduceIte, coeff_mul_T]
                  rw [coeff_one_add_T3_pow_eq_zero_of_lt _ (by omega), mul_zero]
              · rw [evalBar_stdMonom]
                simp only [h0, hlt1, hlt2, ↓reduceIte]
                have : (LaurentPolynomial.T ((D : ℤ) + ((idx.1 - (2 * D - 1) : ℕ) : ℤ)) :
                    LaurentPolynomial κ).coeff (k : ℤ) = 0 := by
                  change (Finsupp.single _ (1 : κ)) (k : ℤ) = 0
                  simp [Finsupp.single_apply]; omega
                rw [this, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      have hc2k : c ⟨D - 1 + k, by omega⟩ = 0 := by
        have htop := hcoeff (3 * (D : ℤ) - (k : ℤ))
        rw [Finset.sum_eq_single ⟨D - 1 + k, by omega⟩] at htop
        · rw [evalBar_stdMonom] at htop
          have h1 : ¬(D - 1 + k = 0) := by omega
          have h2 : ¬(D - 1 + k < D) := by omega
          have h3 : D - 1 + k < 2 * D - 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte, coeff_mul_T] at htop
          have hsub1 : D - 1 + k - (D - 1) = k := by omega
          rw [hsub1] at htop
          have hsub2 : 3 * (D : ℤ) - (k : ℤ) - 2 * (k : ℤ) = 3 * ((D - k : ℕ) : ℤ) := by
            have : (D - k : ℕ) + k = D := Nat.sub_add_cancel (le_of_lt hkD)
            omega
          rw [hsub2, coeff_one_add_T3_pow_top, mul_one] at htop
          exact htop
        · intro idx _ hne
          by_cases h0 : idx.1 = 0
          · have : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [this, hc0, zero_mul]
          · by_cases hlt1 : idx.1 < D
            · by_cases hle_k : idx.1 ≤ k
              · rcases eq_or_lt_of_le hle_k with rfl | hlt_k
                · have : idx = ⟨idx.1, by omega⟩ := Fin.ext rfl
                  rw [this, hck, zero_mul]
                · have hprev := (ih idx.1 hlt_k (by omega) hlt1).1
                  have : idx = ⟨idx.1, by omega⟩ := Fin.ext rfl
                  rw [this, hprev, zero_mul]
              · rw [evalBar_stdMonom]
                simp only [h0, hlt1, ↓reduceIte, coeff_mul_T]
                rw [coeff_one_add_T3_pow_eq_zero_of_gt _ (by omega), mul_zero]
            · by_cases hlt2 : idx.1 < 2 * D - 1
              · let k' := idx.1 - (D - 1)
                have hk'def : k' = idx.1 - (D - 1) := rfl
                by_cases hlt_k : k' < k
                · have hprev := (ih k' hlt_k (by omega) (by omega)).2
                  have : idx = ⟨D - 1 + k', by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [this, hprev, zero_mul]
                · have hgt_k : k < k' := by
                    have : idx.1 ≠ D - 1 + k := fun h => hne (Fin.ext h)
                    omega
                  rw [evalBar_stdMonom]
                  simp only [h0, hlt1, hlt2, ↓reduceIte, coeff_mul_T]
                  rw [coeff_one_add_T3_pow_eq_zero_of_gt _ (by omega), mul_zero]
              · rw [evalBar_stdMonom]
                simp only [h0, hlt1, hlt2, ↓reduceIte]
                have : (LaurentPolynomial.T ((D : ℤ) + ((idx.1 - (2 * D - 1) : ℕ) : ℤ)) :
                    LaurentPolynomial κ).coeff (3 * (D : ℤ) - (k : ℤ)) = 0 := by
                  change (Finsupp.single _ (1 : κ)) _ = 0
                  simp [Finsupp.single_apply]; omega
                rw [this, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      exact ⟨hck, hc2k⟩
  -- Step 3: All remaining indices idx ≥ 2*D - 1 vanish via coeff (D + j).
  intro idx
  by_cases h0 : idx.1 = 0
  · exact (Fin.ext h0 : idx = ⟨0, by omega⟩) ▸ hc0
  · by_cases hlt1 : idx.1 < D
    · exact (Fin.ext rfl : idx = ⟨idx.1, by omega⟩) ▸ (hmid idx.1 (by omega) hlt1).1
    · by_cases hlt2 : idx.1 < 2 * D - 1
      · let k := idx.1 - (D - 1)
        have hkdef : k = idx.1 - (D - 1) := rfl
        have hEq : idx = ⟨D - 1 + k, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact hEq ▸ (hmid k (by omega) (by omega)).2
      · let j := idx.1 - (2 * D - 1)
        have hj := hcoeff ((D : ℤ) + (j : ℤ))
        rw [Finset.sum_eq_single idx] at hj
        · rw [evalBar_stdMonom] at hj
          simp only [h0, hlt1, hlt2, ↓reduceIte] at hj
          have hT : (LaurentPolynomial.T ((D : ℤ) + (j : ℤ)) : LaurentPolynomial κ).coeff
              ((D : ℤ) + (j : ℤ)) = 1 := by
            change (Finsupp.single _ (1 : κ)) _ = 1
            simp
          simpa [j, hT] using hj
        · intro idx' _ hne
          by_cases h0' : idx'.1 = 0
          · exact (Fin.ext h0' : idx' = ⟨0, by omega⟩) ▸ by simp [hc0]
          · by_cases hlt1' : idx'.1 < D
            · have := (hmid idx'.1 (by omega) hlt1').1
              exact (Fin.ext rfl : idx' = ⟨idx'.1, by omega⟩) ▸ by simp [this]
            · by_cases hlt2' : idx'.1 < 2 * D - 1
              · let k' := idx'.1 - (D - 1)
                have hk'def : k' = idx'.1 - (D - 1) := rfl
                have := (hmid k' (by omega) (by omega)).2
                have hEq : idx' = ⟨D - 1 + k', by omega⟩ := Fin.ext (by dsimp only; omega)
                exact hEq ▸ by simp [this]
              · rw [evalBar_stdMonom]
                simp only [h0', hlt1', hlt2', ↓reduceIte]
                have hne_val : idx'.1 ≠ idx.1 := fun h => hne (Fin.ext h)
                have hT : (LaurentPolynomial.T ((D : ℤ) + ((idx'.1 - (2 * D - 1) : ℕ) : ℤ)) :
                    LaurentPolynomial κ).coeff ((D : ℤ) + (j : ℤ)) = 0 := by
                  change (Finsupp.single _ (1 : κ)) _ = 0
                  simp [Finsupp.single_apply]; omega
                rw [hT, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Lifting mod-`t` `κ`-linear independence of integral series in `LSeries κ` to
`K`-linear independence. -/
theorem linearIndependent_K_of_mod_t {κ : Type*} [Field κ] {ι : Type*} [Finite ι]
    (v : ι → LSeries κ) (hint : ∀ i, isIntegralSeries (v i))
    (hli : LinearIndependent κ (fun i => (v i).coeff 0)) :
    LinearIndependent (KField κ) v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  by_contra hne
  let S : Finset ι := Finset.univ.filter (fun j => c j ≠ 0)
  have hSne : S.Nonempty := ⟨i, by simp [S, hne]⟩
  obtain ⟨i₀, hi₀S, hi₀min⟩ := S.exists_min_image (fun j => (c j).order) hSne
  let d₀ : ℤ := (c i₀).order
  have hi₀ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
  let c' : ι → KField κ := fun j => HahnSeries.single (-d₀) 1 * c j
  have hc'int : ∀ j, isIntegralK (c' j) := by
    intro j d hd
    have hsm : (c' j).coeff d = (c j).coeff (d + d₀) := by
      have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
        (x := c j) (a := d + d₀) (b := -d₀)
      simpa [c', neg_add_cancel_right, add_comm] using this
    rw [hsm]
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hle : d₀ ≤ (c j).order := hi₀min j (by simp [S, hcj])
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have hc'i₀ : (c' i₀).coeff 0 ≠ 0 := by
    have hsm : (c' i₀).coeff 0 = (c i₀).coeff d₀ := by
      have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
        (x := c i₀) (a := d₀) (b := -d₀)
      simpa [c', add_neg_cancel, neg_add_cancel] using this
    rw [hsm]
    intro h0
    have hlc : (c i₀).leadingCoeff = 0 := by rw [HahnSeries.leadingCoeff_eq]; exact h0
    exact hi₀ne (HahnSeries.leadingCoeff_eq_zero.mp hlc)
  have hsum' : ∑ j, c' j • v j = 0 := by
    have h1 := congrArg (fun F : LSeries κ => HahnSeries.single (-d₀) (1 : κ) • F) hsum
    rw [Finset.smul_sum, smul_zero] at h1
    simpa [c', smul_smul] using h1
  have hcoeff0 : ∑ j, (c' j).coeff 0 • (v j).coeff 0 = 0 := by
    have h := congrArg (fun G : LSeries κ => G.coeff 0) hsum'
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (coeff_zero_smul_of_isIntegral (hc'int j) (hint j)).symm
  rw [Fintype.linearIndependent_iff] at hli
  exact hc'i₀ (hli (fun j => (c' j).coeff 0) hcoeff0 i₀)

/-- **Proposition 3.2(i)**: For every `D ≥ 1`, the `3D` standard monomials of `⟨G_0⟩`
evaluate at `A` to a `K`-basis of `Θ_{3D}`. -/
theorem prop3_2_i_basis {κ : Type*} [Field κ] {N D : ℕ} (hN : 0 < N) (hD : 0 < D) :
    let v : Fin (3 * D) → ThetaSpace κ N (3 * D) :=
      fun idx => ⟨MvPolynomial.aeval (thetaA κ N hN) (stdMonom (KField κ) D idx),
        aeval_thetaA_mem_ThetaSpace_of_homog hN _ (stdMonom_isHomogeneous hD idx)⟩
    LinearIndependent (KField κ) v ∧
      (∀ F : ThetaSpace κ N (3 * D),
        ∃ c : Fin (3 * D) → KField κ,
          F.1 = ∑ idx : Fin (3 * D), c idx • (v idx).1) := by
  intro v
  have hv_int : ∀ idx : Fin (3 * D), isIntegralSeries (v idx).1 := by
    intro idx
    simp only [v, stdMonom]
    split_ifs
    · simpa using isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) D
    · simpa using isIntegralSeries_mul
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) _)
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 1) _)
    · simpa using isIntegralSeries_mul
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) _)
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 2) _)
    · simpa using isIntegralSeries_mul
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 1) _)
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 2) _)
  have hv_bar : ∀ idx : Fin (3 * D),
      (v idx).1.coeff 0 = MvPolynomial.aeval (thetaAbar κ) (stdMonom κ D idx) := by
    intro idx
    simp only [v, stdMonom]
    split_ifs
    · simp [coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 0), coeff_zero_thetaA]
    · simp [coeff_zero_mul_of_isIntegral
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) _)
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 1) _),
        coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 0),
        coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 1), coeff_zero_thetaA]
    · simp [coeff_zero_mul_of_isIntegral
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) _)
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 2) _),
        coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 0),
        coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 2), coeff_zero_thetaA]
    · simp [coeff_zero_mul_of_isIntegral
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 1) _)
        (isIntegralSeries_pow (isIntegralSeries_thetaA hN 2) _),
        coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 1),
        coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 2), coeff_zero_thetaA]
  have hli_bar : LinearIndependent κ (fun idx : Fin (3 * D) => (v idx).1.coeff 0) := by
    have hEq : (fun idx : Fin (3 * D) => (v idx).1.coeff 0) =
        (fun idx : Fin (3 * D) => MvPolynomial.aeval (thetaAbar κ) (stdMonom κ D idx)) :=
      funext hv_bar
    rw [hEq]
    exact linearIndependent_evalBar_stdMonom hD
  have hli_val :=
    linearIndependent_K_of_mod_t (fun idx => (v idx).1) hv_int hli_bar
  have hli_sub : LinearIndependent (KField κ) v := by
    rw [Fintype.linearIndependent_iff] at hli_val ⊢
    intro c hc
    exact hli_val c (by simpa using congrArg Subtype.val hc)
  have hcard : Fintype.card (Fin (3 * D)) = Module.finrank (KField κ) (ThetaSpace κ N (3 * D)) := by
    rw [Fintype.card_fin, finrank_thetaSpace hN (by omega)]
  have : Nonempty (Fin (3 * D)) := ⟨⟨0, by omega⟩⟩
  let b : Module.Basis (Fin (3 * D)) (KField κ) (ThetaSpace κ N (3 * D)) :=
    basisOfLinearIndependentOfCardEqFinrank hli_sub hcard
  refine ⟨hli_sub, fun F => ⟨fun idx => b.repr F idx, ?_⟩⟩
  have hsum := b.sum_repr F
  have hval := congrArg Subtype.val hsum
  simpa [b, coe_basisOfLinearIndependentOfCardEqFinrank] using hval.symm

/-- Explicit `3 × 3` determinant of three column vectors over a commutative ring. -/
private def det3 {R : Type*} [CommRing R] (a b c : Fin 3 → R) : R :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private lemma isIntegralK_add {κ : Type*} [Field κ] {a b : KField κ}
    (ha : isIntegralK a) (hb : isIntegralK b) : isIntegralK (a + b) := fun d hd => by
  rw [HahnSeries.coeff_add, ha d hd, hb d hd, add_zero]

private lemma isIntegralK_sub {κ : Type*} [Field κ] {a b : KField κ}
    (ha : isIntegralK a) (hb : isIntegralK b) : isIntegralK (a - b) := fun d hd => by
  rw [HahnSeries.coeff_sub, ha d hd, hb d hd, sub_zero]

private lemma isIntegralK_mul {κ : Type*} [Field κ] {a b : KField κ}
    (ha : isIntegralK a) (hb : isIntegralK b) : isIntegralK (a * b) := fun d hd => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases lt_or_ge x.1 0 with h1 | h1
  · simp [ha x.1 h1]
  · simp [hb x.2 (by omega)]

private lemma coeff_zero_mul_isIntegralK {κ : Type*} [Field κ] {a b : KField κ}
    (ha : isIntegralK a) (hb : isIntegralK b) : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rcases lt_or_gt_of_ne (show x.1 ≠ 0 by intro h0; exact hne (Prod.ext h0 (by omega))) with h | h
    · simp [ha x.1 h]
    · simp [hb x.2 (by omega)]
  · intro hnot
    by_cases ha0 : a.coeff 0 = 0
    · simp [ha0]
    · by_cases hb0 : b.coeff 0 = 0
      · simp [hb0]
      · exfalso; exact hnot (by simp [Finset.mem_antidiagonal, ha0, hb0])

private lemma isIntegralK_det3 {κ : Type*} [Field κ] {a b c : Fin 3 → KField κ}
    (ha : ∀ r, isIntegralK (a r)) (hb : ∀ r, isIntegralK (b r)) (hc : ∀ r, isIntegralK (c r)) :
    isIntegralK (det3 a b c) :=
  isIntegralK_add
    (isIntegralK_sub
      (isIntegralK_mul (ha 0) (isIntegralK_sub (isIntegralK_mul (hb 1) (hc 2))
        (isIntegralK_mul (hb 2) (hc 1))))
      (isIntegralK_mul (ha 1) (isIntegralK_sub (isIntegralK_mul (hb 0) (hc 2))
        (isIntegralK_mul (hb 2) (hc 0)))))
    (isIntegralK_mul (ha 2) (isIntegralK_sub (isIntegralK_mul (hb 0) (hc 1))
      (isIntegralK_mul (hb 1) (hc 0))))

private lemma coeff_zero_det3 {κ : Type*} [Field κ] {a b c : Fin 3 → KField κ}
    (ha : ∀ r, isIntegralK (a r)) (hb : ∀ r, isIntegralK (b r)) (hc : ∀ r, isIntegralK (c r)) :
    (det3 a b c).coeff 0 =
      det3 (fun r => (a r).coeff 0) (fun r => (b r).coeff 0) (fun r => (c r).coeff 0) := by
  simp only [det3, HahnSeries.coeff_add, HahnSeries.coeff_sub,
    coeff_zero_mul_isIntegralK (ha _)
      (isIntegralK_sub (isIntegralK_mul (hb _) (hc _)) (isIntegralK_mul (hb _) (hc _))),
    coeff_zero_mul_isIntegralK (hb _) (hc _)]

/-- A formal Laurent series `F ∈ κ[z, z⁻¹]((t))` is supported on `z`-exponents `≡ r (mod 3)`. -/
private def SuppMod3 {κ : Type*} [Field κ] (r : ℤ) (F : LSeries κ) : Prop :=
  ∀ k : ℤ, k % 3 ≠ r % 3 → zCoeff F k = 0

private lemma suppMod3_thetaA {κ : Type*} [Field κ] {N : ℕ} (hN : 0 < N) (i : Fin 3) :
    SuppMod3 (i.1 : ℤ) (thetaA κ N hN i) := by
  intro k hk
  ext d
  rw [coeff_zCoeff, HahnSeries.coeff_zero]
  change ((thetaSeriesScaled κ N 3 hN (by omega) 0 (i.1 : ℤ)).coeff d).coeff k = 0
  rw [coeff_thetaSeriesScaled_z]
  split_ifs with h
  · exfalso
    obtain ⟨ν, hν, _⟩ := h
    have : k % 3 = (i.1 : ℤ) % 3 := by omega
    exact hk this
  · rfl

private lemma suppMod3_mul {κ : Type*} [Field κ] {r s : ℤ} {F G : LSeries κ}
    (hF : SuppMod3 r F) (hG : SuppMod3 s G) : SuppMod3 (r + s) (F * G) := by
  intro k hk
  ext d
  rw [coeff_zCoeff, HahnSeries.coeff_zero, HahnSeries.coeff_mul, laurentCoeff_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hab
  · by_cases ha : a % 3 = r % 3
    · have hb : b % 3 ≠ s % 3 := by omega
      have h0 := congrArg (fun u : KField κ => u.coeff x.2) (hG b hb)
      simp only [coeff_zCoeff, HahnSeries.coeff_zero] at h0
      simp [h0]
    · have h0 := congrArg (fun u : KField κ => u.coeff x.1) (hF a ha)
      simp only [coeff_zCoeff, HahnSeries.coeff_zero] at h0
      simp [h0]
  · rfl

private lemma suppMod3_smul {κ : Type*} [Field κ] {r : ℤ} (c : KField κ) {F : LSeries κ}
    (hF : SuppMod3 r F) : SuppMod3 r (c • F) := fun k hk => by
  rw [zCoeff_smul, hF k hk, mul_zero]

private lemma suppMod3_sub {κ : Type*} [Field κ] {r : ℤ} {F G : LSeries κ}
    (hF : SuppMod3 r F) (hG : SuppMod3 r G) : SuppMod3 r (F - G) := fun k hk => by
  rw [sub_eq_add_neg, zCoeff_add, hF k hk, zero_add]
  ext d
  rw [coeff_zCoeff, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    ← coeff_zCoeff, hG k hk]
  simp

private lemma isIntegralK_zCoeff {κ : Type*} [Field κ] {F : LSeries κ}
    (hF : isIntegralSeries F) (k : ℤ) : isIntegralK (zCoeff F k) := fun d hd => by
  rw [coeff_zCoeff, hF d hd]; rfl

/-- **Proposition 3.2(ii)**: Existence of the integral homogeneous cubic
`G ∈ κ[[t]][x_0, x_1, x_2]` with `G(A) = 0`, `G(B) = 0`, `∂G/∂x_0(B) ≠ 0`, and `B_2 ≠ 0`,
constructed directly via the four `3 × 3` minors of the `(z^0, z^3, z^6)`-coefficient matrix
of `(A_0^3, A_1^3, A_2^3, A_0 A_1 A_2)`. -/
theorem prop3_2_ii_formal_cubic {κ : Type*} [Field κ] {N : ℕ} (hN : 0 < N) (b : ℤ) :
    ∃ G : MvPolynomial (Fin 3) (KField κ),
      G.IsHomogeneous 3 ∧
      (∀ α, isIntegralK (G.coeff α)) ∧
      (∀ α, (G.coeff α).coeff 0 =
        (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
          MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) κ).coeff α) ∧
      MvPolynomial.aeval (thetaA κ N hN) G = 0 ∧
      MvPolynomial.aeval (thetaA κ N hN) (MvPolynomial.pderiv 0 G) ≠ 0 ∧
      MvPolynomial.aeval (thetaB κ N hN b) G = 0 ∧
      MvPolynomial.aeval (thetaB κ N hN b) (MvPolynomial.pderiv 0 G) ≠ 0 ∧
      thetaB κ N hN b 2 ≠ 0 := by
  let A : Fin 3 → LSeries κ := thetaA κ N hN
  let H0 : LSeries κ := A 0 ^ 3
  let H1 : LSeries κ := A 1 ^ 3
  let H2 : LSeries κ := A 2 ^ 3
  let H3 : LSeries κ := A 0 * A 1 * A 2
  have hH0_int : isIntegralSeries H0 := isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) 3
  have hH1_int : isIntegralSeries H1 := isIntegralSeries_pow (isIntegralSeries_thetaA hN 1) 3
  have hH2_int : isIntegralSeries H2 := isIntegralSeries_pow (isIntegralSeries_thetaA hN 2) 3
  have hH3_int : isIntegralSeries H3 :=
    isIntegralSeries_mul (isIntegralSeries_mul (isIntegralSeries_thetaA hN 0)
      (isIntegralSeries_thetaA hN 1)) (isIntegralSeries_thetaA hN 2)
  let v0 : Fin 3 → KField κ := fun r => zCoeff H0 (3 * (r.1 : ℤ))
  let v1 : Fin 3 → KField κ := fun r => zCoeff H1 (3 * (r.1 : ℤ))
  let v2 : Fin 3 → KField κ := fun r => zCoeff H2 (3 * (r.1 : ℤ))
  let v3 : Fin 3 → KField κ := fun r => zCoeff H3 (3 * (r.1 : ℤ))
  have hv0_int : ∀ r, isIntegralK (v0 r) := fun r => isIntegralK_zCoeff hH0_int _
  have hv1_int : ∀ r, isIntegralK (v1 r) := fun r => isIntegralK_zCoeff hH1_int _
  have hv2_int : ∀ r, isIntegralK (v2 r) := fun r => isIntegralK_zCoeff hH2_int _
  have hv3_int : ∀ r, isIntegralK (v3 r) := fun r => isIntegralK_zCoeff hH3_int _
  let D : KField κ := det3 v0 v1 v2
  let D0 : KField κ := det3 v3 v1 v2
  let D1 : KField κ := det3 v0 v3 v2
  let D2 : KField κ := det3 v0 v1 v3
  have hD_int : isIntegralK D := isIntegralK_det3 hv0_int hv1_int hv2_int
  have hD0_int : isIntegralK D0 := isIntegralK_det3 hv3_int hv1_int hv2_int
  have hD1_int : isIntegralK D1 := isIntegralK_det3 hv0_int hv3_int hv2_int
  have hD2_int : isIntegralK D2 := isIntegralK_det3 hv0_int hv1_int hv3_int
  have hH0_0 : H0.coeff 0 = (1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ 3 := by
    simp only [H0, A, coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 0),
      coeff_zero_thetaA]; rfl
  have hH1_0 : H1.coeff 0 = (LaurentPolynomial.T 3 : LaurentPolynomial κ) := by
    simp only [H1, A, coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 1),
      coeff_zero_thetaA]
    change (LaurentPolynomial.T 1 : LaurentPolynomial κ) ^ 3 = LaurentPolynomial.T 3
    rw [pow_three, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
  have hH2_0 : H2.coeff 0 = (LaurentPolynomial.T 6 : LaurentPolynomial κ) := by
    simp only [H2, A, coeff_zero_pow_of_isIntegral (isIntegralSeries_thetaA hN 2),
      coeff_zero_thetaA]
    change (LaurentPolynomial.T 2 : LaurentPolynomial κ) ^ 3 = LaurentPolynomial.T 6
    rw [pow_three, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
  have hH3_0 : H3.coeff 0 =
      (LaurentPolynomial.T 3 + LaurentPolynomial.T 6 : LaurentPolynomial κ) := by
    simp only [H3, A]
    rw [coeff_zero_mul_of_isIntegral
      (isIntegralSeries_mul (isIntegralSeries_thetaA hN 0) (isIntegralSeries_thetaA hN 1))
      (isIntegralSeries_thetaA hN 2),
      coeff_zero_mul_of_isIntegral (isIntegralSeries_thetaA hN 0) (isIntegralSeries_thetaA hN 1),
      coeff_zero_thetaA, coeff_zero_thetaA, coeff_zero_thetaA]
    change (1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) *
      LaurentPolynomial.T 1 * LaurentPolynomial.T 2 =
      LaurentPolynomial.T 3 + LaurentPolynomial.T 6
    rw [add_mul, one_mul, add_mul, mul_assoc, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add]; norm_num
  have hH0_exp : (1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ 3 =
      LaurentPolynomial.T 0 + (3 : κ) • LaurentPolynomial.T 3 +
        (3 : κ) • LaurentPolynomial.T 6 + LaurentPolynomial.T 9 := by
    have hT0 : (1 : LaurentPolynomial κ) = LaurentPolynomial.T 0 := LaurentPolynomial.T_zero.symm
    have hT6 : (LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ 2 = LaurentPolynomial.T 6 := by
      rw [sq, ← LaurentPolynomial.T_add]; norm_num
    have hT9 : (LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ 3 = LaurentPolynomial.T 9 := by
      rw [pow_three, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
    have hsm : ∀ (p : LaurentPolynomial κ), (3 : LaurentPolynomial κ) * p = (3 : κ) • p := by
      intro p; rw [Algebra.smul_def, map_ofNat]
    calc (1 + LaurentPolynomial.T 3 : LaurentPolynomial κ) ^ 3
        = 1 + 3 * LaurentPolynomial.T 3 + 3 * LaurentPolynomial.T 3 ^ 2 +
            LaurentPolynomial.T 3 ^ 3 := by ring
      _ = LaurentPolynomial.T 0 + (3 : κ) • LaurentPolynomial.T 3 +
            (3 : κ) • LaurentPolynomial.T 6 + LaurentPolynomial.T 9 := by
          rw [hT0, hT6, hT9, hsm, hsm]
  have hv0_bar : (fun r => (v0 r).coeff 0) = ![1, 3, 3] := by
    have hT0c : ∀ k : ℤ, (1 : LaurentPolynomial κ).coeff k = if k = 0 then 1 else 0 := by
      intro k; change (Finsupp.single (0 : ℤ) (1 : κ)) k = _; rw [Finsupp.single_apply]
      split_ifs with h1 h2 <;> first | rfl | omega
    ext r; fin_cases r <;> simp [v0, coeff_zCoeff, hH0_0, hH0_exp, hT0c]
  have hv1_bar : (fun r => (v1 r).coeff 0) = ![0, 1, 0] := by
    ext r; fin_cases r <;> simp [v1, coeff_zCoeff, hH1_0]
  have hv2_bar : (fun r => (v2 r).coeff 0) = ![0, 0, 1] := by
    ext r; fin_cases r <;> simp [v2, coeff_zCoeff, hH2_0]
  have hv3_bar : (fun r => (v3 r).coeff 0) = ![0, 1, 1] := by
    ext r; fin_cases r <;> simp [v3, coeff_zCoeff, hH3_0]
  have hD_bar : D.coeff 0 = 1 := by
    rw [coeff_zero_det3 hv0_int hv1_int hv2_int, hv0_bar, hv1_bar, hv2_bar]; simp [det3]
  have hD0_bar : D0.coeff 0 = 0 := by
    rw [coeff_zero_det3 hv3_int hv1_int hv2_int, hv3_bar, hv1_bar, hv2_bar]; simp [det3]
  have hD1_bar : D1.coeff 0 = 1 := by
    rw [coeff_zero_det3 hv0_int hv3_int hv2_int, hv0_bar, hv3_bar, hv2_bar]; simp [det3]
  have hD2_bar : D2.coeff 0 = 1 := by
    rw [coeff_zero_det3 hv0_int hv1_int hv3_int, hv0_bar, hv1_bar, hv3_bar]; simp [det3]
  let G : MvPolynomial (Fin 3) (KField κ) :=
    MvPolynomial.C D * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) -
    MvPolynomial.C D0 * MvPolynomial.X 0 ^ 3 -
    MvPolynomial.C D1 * MvPolynomial.X 1 ^ 3 -
    MvPolynomial.C D2 * MvPolynomial.X 2 ^ 3
  have hGhom : G.IsHomogeneous 3 := by
    have h0 := MvPolynomial.isHomogeneous_X (KField κ) (0 : Fin 3)
    have h1 := MvPolynomial.isHomogeneous_X (KField κ) (1 : Fin 3)
    have h2 := MvPolynomial.isHomogeneous_X (KField κ) (2 : Fin 3)
    refine ((((MvPolynomial.isHomogeneous_C (Fin 3) D).mul ((h0.mul h1).mul h2)).sub
      ((MvPolynomial.isHomogeneous_C (Fin 3) D0).mul (h0.pow 3))).sub
      ((MvPolynomial.isHomogeneous_C (Fin 3) D1).mul (h1.pow 3))).sub
      ((MvPolynomial.isHomogeneous_C (Fin 3) D2).mul (h2.pow 3))
  have hmono_int : ∀ (a₀ a₁ a₂ : ℕ) (α : Fin 3 →₀ ℕ),
      isIntegralK ((MvPolynomial.X 0 ^ a₀ * MvPolynomial.X 1 ^ a₁ * MvPolynomial.X 2 ^ a₂ :
        MvPolynomial (Fin 3) (KField κ)).coeff α) := by
    intro a₀ a₁ a₂ α e he
    let m : Fin 3 →₀ ℕ := Finsupp.single 0 a₀ + Finsupp.single 1 a₁ + Finsupp.single 2 a₂
    have hEq : (MvPolynomial.X 0 ^ a₀ * MvPolynomial.X 1 ^ a₁ * MvPolynomial.X 2 ^ a₂ :
        MvPolynomial (Fin 3) (KField κ)) = MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
      simp [m]
    rw [hEq, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [HahnSeries.coeff_one]; split_ifs with h0 <;> [omega; rfl]
    · simp
  have hGint : ∀ α, isIntegralK (G.coeff α) := by
    intro α
    simp only [G, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
    refine isIntegralK_sub (isIntegralK_sub (isIntegralK_sub ?_ ?_) ?_) ?_
    · exact isIntegralK_mul hD_int (by simpa using hmono_int 1 1 1 α)
    · exact isIntegralK_mul hD0_int (by simpa using hmono_int 3 0 0 α)
    · exact isIntegralK_mul hD1_int (by simpa using hmono_int 0 3 0 α)
    · exact isIntegralK_mul hD2_int (by simpa using hmono_int 0 0 3 α)
  have hGbar : ∀ α, (G.coeff α).coeff 0 =
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
        MvPolynomial.X 1 ^ 3 - MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) κ).coeff α := by
    intro α
    have hcoeff_map : ∀ (c : KField κ) (p : MvPolynomial (Fin 3) κ),
        (c * (MvPolynomial.map HahnSeries.C p).coeff α).coeff 0 = c.coeff 0 * p.coeff α := by
      intro c p
      rw [MvPolynomial.coeff_map, mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
        smul_eq_mul, mul_comm]
    have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
        MvPolynomial (Fin 3) (KField κ)) =
        MvPolynomial.map HahnSeries.C (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      simp
    have h2 : (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 3) (KField κ)) =
        MvPolynomial.map HahnSeries.C (MvPolynomial.X 0 ^ 3) := by simp
    have h3 : (MvPolynomial.X 1 ^ 3 : MvPolynomial (Fin 3) (KField κ)) =
        MvPolynomial.map HahnSeries.C (MvPolynomial.X 1 ^ 3) := by simp
    have h4 : (MvPolynomial.X 2 ^ 3 : MvPolynomial (Fin 3) (KField κ)) =
        MvPolynomial.map HahnSeries.C (MvPolynomial.X 2 ^ 3) := by simp
    simp only [G, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, HahnSeries.coeff_sub]
    rw [h1, h2, h3, h4, hcoeff_map, hcoeff_map, hcoeff_map, hcoeff_map,
      hD_bar, hD0_bar, hD1_bar, hD2_bar]
    simp only [one_mul, zero_mul, sub_zero]
  have hGA_mem : MvPolynomial.aeval A G ∈ ThetaSpace κ N 9 := by
    simpa [A] using aeval_thetaA_mem_ThetaSpace_of_homog hN G hGhom
  have hGA_eq : MvPolynomial.aeval A G = D • H3 - D0 • H0 - D1 • H1 - D2 • H2 := by
    simp only [G, H0, H1, H2, H3, map_sub, map_mul, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Algebra.smul_def]
  have hGA_supp : SuppMod3 0 (MvPolynomial.aeval A G) := by
    rw [hGA_eq]
    have hA0 := suppMod3_thetaA (κ := κ) hN 0
    have hA1 := suppMod3_thetaA (κ := κ) hN 1
    have hA2 := suppMod3_thetaA (κ := κ) hN 2
    have hS0 : SuppMod3 0 H0 := by
      rw [show H0 = A 0 * (A 0 * A 0) from pow_three (A 0)]
      exact suppMod3_mul hA0 (suppMod3_mul hA0 hA0)
    have hS1 : SuppMod3 0 H1 := by
      rw [show H1 = A 1 * (A 1 * A 1) from pow_three (A 1)]
      have h := suppMod3_mul hA1 (suppMod3_mul hA1 hA1)
      intro k hk; exact h k (by omega)
    have hS2 : SuppMod3 0 H2 := by
      rw [show H2 = A 2 * (A 2 * A 2) from pow_three (A 2)]
      have h := suppMod3_mul hA2 (suppMod3_mul hA2 hA2)
      intro k hk; exact h k (by omega)
    have hS3 : SuppMod3 0 H3 := by
      have h := suppMod3_mul (suppMod3_mul hA0 hA1) hA2
      intro k hk; exact h k (by omega)
    exact suppMod3_sub (suppMod3_sub (suppMod3_sub (suppMod3_smul D hS3) (suppMod3_smul D0 hS0))
      (suppMod3_smul D1 hS1)) (suppMod3_smul D2 hS2)
  have hGA : MvPolynomial.aeval (thetaA κ N hN) G = 0 := by
    have hspan := thetaSpace_eq_span hN (show 0 < 9 by omega) _ hGA_mem
    rw [hspan]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : zCoeff (MvPolynomial.aeval A G) (j.1 : ℤ) = 0 := by
      by_cases h3 : (j.1 : ℤ) % 3 = 0
      · have hsub : ∀ (r : Fin 3),
            zCoeff (MvPolynomial.aeval A G) (3 * (r.1 : ℤ)) = 0 := by
          intro r
          rw [hGA_eq]
          have hzs : ∀ (X Y : LSeries κ) (k : ℤ),
              zCoeff (X - Y) k = zCoeff X k - zCoeff Y k := fun X Y k => by
            ext d; simp [coeff_zCoeff]
          rw [hzs, hzs, hzs, zCoeff_smul, zCoeff_smul, zCoeff_smul, zCoeff_smul]
          change D * v3 r - D0 * v0 r - D1 * v1 r - D2 * v2 r = 0
          fin_cases r <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, D, D0, D1, D2, det3] <;> ring
        have hcases : j.1 = 0 ∨ j.1 = 3 ∨ j.1 = 6 := by omega
        rcases hcases with h0 | h3' | h6
        · simpa [h0] using hsub 0
        · simpa [h3'] using hsub 1
        · simpa [h6] using hsub 2
      · exact hGA_supp (j.1 : ℤ) (by simpa using h3)
    simp [hz]
  have hAB : ∀ i : Fin 3, HasScaledZ b (thetaA κ N hN i) (thetaB κ N hN b i) :=
    fun i => hasScaledZ_thetaSeries hN (by omega) b (i.1 : ℤ)
  have hGB : MvPolynomial.aeval (thetaB κ N hN b) G = 0 :=
    (hasScaledZ_eq_zero_iff (hasScaledZ_aeval hAB G)).mp hGA
  have hpderivA_ne : MvPolynomial.aeval (thetaA κ N hN) (MvPolynomial.pderiv 0 G) ≠ 0 := by
    have hpG : MvPolynomial.pderiv 0 G =
        MvPolynomial.C D * (MvPolynomial.X 1 * MvPolynomial.X 2) -
        3 • (MvPolynomial.C D0 * MvPolynomial.X 0 ^ 2) := by
      simp only [G, map_sub, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_C,
        MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        MvPolynomial.pderiv_X_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, smul_zero, sub_zero]
      ring
    have hp0 : (MvPolynomial.aeval A (MvPolynomial.pderiv 0 G)).coeff 0 =
        LaurentPolynomial.T 3 := by
      rw [hpG, map_sub, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, map_nsmul, map_mul, map_pow, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, ← Algebra.smul_def, ← Algebra.smul_def, HahnSeries.coeff_sub,
        HahnSeries.coeff_nsmul, Pi.smul_apply,
        coeff_zero_smul_of_isIntegral hD_int
          (isIntegralSeries_mul (isIntegralSeries_thetaA hN 1) (isIntegralSeries_thetaA hN 2)),
        coeff_zero_smul_of_isIntegral hD0_int
          (isIntegralSeries_pow (isIntegralSeries_thetaA hN 0) 2),
        hD_bar, hD0_bar, one_smul, zero_smul, smul_zero, sub_zero,
        coeff_zero_mul_of_isIntegral (isIntegralSeries_thetaA hN 1) (isIntegralSeries_thetaA hN 2),
        coeff_zero_thetaA, coeff_zero_thetaA]
      change (LaurentPolynomial.T 1 : LaurentPolynomial κ) * LaurentPolynomial.T 2 =
        LaurentPolynomial.T 3
      rw [← LaurentPolynomial.T_add]; norm_num
    intro h0
    rw [h0] at hp0
    have h3 := congrArg (fun p : LaurentPolynomial κ => p.coeff 3) hp0
    simp at h3
  have hpderivB_ne : MvPolynomial.aeval (thetaB κ N hN b) (MvPolynomial.pderiv 0 G) ≠ 0 := by
    intro h0
    exact hpderivA_ne ((hasScaledZ_eq_zero_iff (hasScaledZ_aeval hAB _)).mpr h0)
  have hB2_ne : thetaB κ N hN b 2 ≠ 0 := by
    intro h0
    have hA2 : thetaA κ N hN 2 = 0 := (hasScaledZ_eq_zero_iff (hAB 2)).mpr h0
    have hc2 := congrArg (fun S : LSeries κ => (S.coeff 0).coeff 2) hA2
    rw [coeff_zero_thetaA] at hc2
    simp [thetaAbar] at hc2
  exact ⟨G, hGhom, hGint, hGbar, hGA, hpderivA_ne, hGB, hpderivB_ne, hB2_ne⟩

/-- **Proposition 3.2(iii)**: Leading-term lifting `L_{e,ℓ} ∈ S_{3e}(K)` for `(h - e, ℓ) ∈ ℰ`
with `1 ≤ e ≤ h`, `N = 18 h^2`, `b = 1 - 2 h (r m - 9 h)`. -/
theorem prop3_2_iii_lift {κ : Type*} [Field κ] {r h m e : ℕ} (hh : 0 < h)
    (he1 : 1 ≤ e) (heh : e ≤ h) (h9 : 9 * h ≤ r * m)
    {ℓ : ℕ} (hlo : (r * m - 9 * h) * e ≤ h * ℓ) (hhi : h * ℓ < r * m * e) :
    let N : ℕ := 18 * h ^ 2
    have hN : 0 < N := by positivity
    let b : ℤ := 1 - 2 * (h : ℤ) * ((r : ℤ) * m - 9 * h)
    ∃ L : MvPolynomial (Fin 3) (KField κ),
      L.IsHomogeneous (3 * e) ∧
      isIntegralSeries (MvPolynomial.aeval (thetaB κ N hN b) L) ∧
      (MvPolynomial.aeval (thetaB κ N hN b) L).coeff 0 = LaurentPolynomial.T (ℓ : ℤ) := by
  intro N hN b
  have hn : 0 < 9 * e := by omega
  have hloZ : ((r : ℤ) * m - 9 * h) * e ≤ (h : ℤ) * ℓ := by
    have : ((r * m - 9 * h : ℕ) : ℤ) = (r : ℤ) * m - 9 * h := by omega
    have hcast : (((r * m - 9 * h) * e : ℕ) : ℤ) ≤ ((h * ℓ : ℕ) : ℤ) := by exact_mod_cast hlo
    push_cast at hcast
    rw [this] at hcast
    exact hcast
  have hhiZ : (h : ℤ) * ℓ < (r : ℤ) * m * e := by exact_mod_cast hhi
  have hstep_pos : ∀ ν : ℤ, 0 ≤ ν →
      0 < thetaExp N (9 * e) b (ℓ : ℤ) (ν + 1) - thetaExp N (9 * e) b (ℓ : ℤ) ν := by
    intro ν hν
    rw [thetaExp_succ]
    have hEq : (N : ℤ) * ((ℓ : ℤ) + ((9 * e : ℕ) : ℤ) * ν) + b * ((9 * e : ℕ) : ℤ) =
        18 * (h : ℤ) * ((h : ℤ) * ℓ - ((r : ℤ) * m - 9 * h) * e) + 9 * (e : ℤ) +
          162 * (h : ℤ) ^ 2 * (e : ℤ) * ν := by
      simp only [N, b]; push_cast; ring
    rw [hEq]
    have h1 : (0 : ℤ) ≤ (h : ℤ) * ℓ - ((r : ℤ) * m - 9 * h) * e := by linarith
    have h2 : (0 : ℤ) < e := by exact_mod_cast (by omega : 0 < e)
    have h3 : (0 : ℤ) < h := by exact_mod_cast hh
    have h162 : (0 : ℤ) ≤ 162 * (h : ℤ) ^ 2 * (e : ℤ) * ν := by positivity
    nlinarith
  have hstep_neg : ∀ ν : ℤ, ν ≤ -1 →
      thetaExp N (9 * e) b (ℓ : ℤ) (ν + 1) - thetaExp N (9 * e) b (ℓ : ℤ) ν < 0 := by
    intro ν hν
    rw [thetaExp_succ]
    have hEq : (N : ℤ) * ((ℓ : ℤ) + ((9 * e : ℕ) : ℤ) * ν) + b * ((9 * e : ℕ) : ℤ) =
        18 * (h : ℤ) * ((h : ℤ) * ℓ - ((r : ℤ) * m - 9 * h) * e) + 9 * (e : ℤ) +
          162 * (h : ℤ) ^ 2 * (e : ℤ) * ν := by
      simp only [N, b]; push_cast; ring
    rw [hEq]
    have h1 : (h : ℤ) * ℓ - ((r : ℤ) * m - 9 * h) * e ≤ 9 * (h : ℤ) * e - 1 := by linarith
    have h2 : (0 : ℤ) < e := by exact_mod_cast (by omega : 0 < e)
    have h3 : (0 : ℤ) < h := by exact_mod_cast hh
    have h4 : (e : ℤ) ≤ h := by exact_mod_cast heh
    have hpos : (0 : ℤ) < 162 * (h : ℤ) ^ 2 * (e : ℤ) := by positivity
    have h5 : 162 * (h : ℤ) ^ 2 * (e : ℤ) * ν ≤ -162 * (h : ℤ) ^ 2 * (e : ℤ) := by nlinarith
    nlinarith
  have hexp_pos : ∀ ν : ℤ, ν ≠ 0 → b * (ℓ : ℤ) < thetaExp N (9 * e) b (ℓ : ℤ) ν := by
    intro ν hne
    have h0 : thetaExp N (9 * e) b (ℓ : ℤ) 0 = b * (ℓ : ℤ) := by simp [thetaExp]
    induction ν using Int.induction_on with
    | zero => exact absurd rfl hne
    | succ k ih =>
      have hs := hstep_pos (k : ℤ) (by omega)
      rcases eq_or_ne (k : ℤ) 0 with hk0 | hk0
      · rw [hk0] at hs ⊢; linarith
      · have := ih hk0; linarith
    | pred k ih =>
      have hs := hstep_neg (-(k : ℤ) - 1) (by omega)
      have hsub : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by ring
      rw [hsub] at hs
      rcases eq_or_ne (-(k : ℤ)) 0 with hk0 | hk0
      · rw [hk0] at hs ⊢; linarith
      · have := ih hk0; linarith
  let c0 : KField κ := HahnSeries.single (-(b * (ℓ : ℤ))) 1
  let F_unscaled : ThetaSpace κ N (3 * (3 * e)) :=
    ⟨c0 • thetaSeries κ N (9 * e) hN hn (ℓ : ℤ), by
      have hmem := (ThetaSpace κ N (9 * e)).smul_mem c0
        (thetaSeries_mem_ThetaSpace (κ := κ) hN hn (ℓ : ℤ))
      rwa [show 3 * (3 * e) = 9 * e by omega]⟩
  obtain ⟨_, hbasis⟩ := prop3_2_i_basis (κ := κ) hN (D := 3 * e) (by omega)
  obtain ⟨coords, hcoords⟩ := hbasis F_unscaled
  let L : MvPolynomial (Fin 3) (KField κ) :=
    ∑ idx : Fin (3 * (3 * e)), MvPolynomial.C (coords idx) * stdMonom (KField κ) (3 * e) idx
  have hLhom : L.IsHomogeneous (3 * e) := by
    apply MvPolynomial.IsHomogeneous.sum
    intro idx _
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (coords idx)).mul
      (stdMonom_isHomogeneous (D := 3 * e) (by omega) idx)
  have hLA : MvPolynomial.aeval (thetaA κ N hN) L =
      c0 • thetaSeries κ N (9 * e) hN hn (ℓ : ℤ) := by
    simp only [L, map_sum, map_mul, MvPolynomial.aeval_C, ← Algebra.smul_def]
    exact hcoords.symm
  have hAB : ∀ i : Fin 3, HasScaledZ b (thetaA κ N hN i) (thetaB κ N hN b i) :=
    fun i => hasScaledZ_thetaSeries hN (by omega) b (i.1 : ℤ)
  have hLB : MvPolynomial.aeval (thetaB κ N hN b) L =
      c0 • thetaSeriesScaled κ N (9 * e) hN hn b (ℓ : ℤ) := by
    have h1 := hasScaledZ_aeval hAB L
    rw [hLA] at h1
    have h2 := hasScaledZ_smul c0 (hasScaledZ_thetaSeries (κ := κ) hN hn b (ℓ : ℤ))
    apply zCoeff_ext
    intro i
    rw [h1 i, h2 i]
  have hcoeff_shift : ∀ d : ℤ,
      (c0 • thetaSeriesScaled κ N (9 * e) hN hn b (ℓ : ℤ)).coeff d =
        (thetaSeriesScaled κ N (9 * e) hN hn b (ℓ : ℤ)).coeff (d + b * (ℓ : ℤ)) := by
    intro d
    ext i
    change (zCoeff (c0 • thetaSeriesScaled κ N (9 * e) hN hn b (ℓ : ℤ)) i).coeff d =
      (zCoeff (thetaSeriesScaled κ N (9 * e) hN hn b (ℓ : ℤ)) i).coeff (d + b * (ℓ : ℤ))
    rw [zCoeff_smul]
    have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
      (x := zCoeff (thetaSeriesScaled κ N (9 * e) hN hn b (ℓ : ℤ)) i)
      (a := d + b * (ℓ : ℤ)) (b := -(b * (ℓ : ℤ)))
    simpa [c0, neg_add_cancel_right, add_comm] using this
  refine ⟨L, hLhom, ?_, ?_⟩
  · intro d hd
    rw [hLB, hcoeff_shift]
    classical
    ext i
    rw [coeff_thetaSeriesScaled_z]
    change (if ∃ ν : ℤ, (ℓ : ℤ) + ((9 * e : ℕ) : ℤ) * ν = i ∧
        thetaExp N (9 * e) b (ℓ : ℤ) ν = d + b * (ℓ : ℤ) then (1 : κ) else 0) = 0
    rw [ite_eq_right_iff]
    rintro ⟨ν, _, hνd⟩
    by_cases hν0 : ν = 0
    · subst hν0; simp [thetaExp] at hνd; omega
    · have := hexp_pos ν hν0; omega
  · rw [hLB, hcoeff_shift, zero_add]
    classical
    ext i
    rw [coeff_thetaSeriesScaled_z]
    have hiff : (∃ ν : ℤ, (ℓ : ℤ) + ((9 * e : ℕ) : ℤ) * ν = i ∧
        thetaExp N (9 * e) b (ℓ : ℤ) ν = b * (ℓ : ℤ)) ↔ i = (ℓ : ℤ) := by
      constructor
      · rintro ⟨ν, h1, h2⟩
        have hν0 : ν = 0 := by
          by_contra hne
          have := hexp_pos ν hne
          omega
        subst hν0; linarith
      · rintro rfl
        exact ⟨0, by simp, by simp [thetaExp]⟩
    have hT : (LaurentPolynomial.T (ℓ : ℤ) : LaurentPolynomial κ).coeff i =
        if i = (ℓ : ℤ) then 1 else 0 := by
      change (Finsupp.single (ℓ : ℤ) (1 : κ)) i = _
      simp [Finsupp.single_apply, eq_comm]
    rw [hT]
    simp only [hiff]

end Prop3_2

end NagataElementary
