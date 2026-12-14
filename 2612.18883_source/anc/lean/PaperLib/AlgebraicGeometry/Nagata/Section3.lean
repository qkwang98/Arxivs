/-
Lean 4 formalization of Section 3 (Lemma 3.1: Formal theta spaces and graded multiplication;
Proposition 3.2: Basis, formal cubic G, and leading-term lifting L_{e,ℓ})
of "Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf; revised from v9-edited).
-/
module

public import PaperLib.AlgebraicGeometry.Nagata.Lemma2_1
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MvPolynomial.PDeriv

public section

open Finset MvPolynomial LaurentPolynomial

namespace NagataElementary

section FormalTheta

variable (κ : Type*) [Field κ]

/-- The formal Laurent series field `K = κ((t))`. -/
abbrev KField := LaurentSeries κ

/-- The ring `κ[z, z⁻¹]((t))` of formal Laurent series in `t` with Laurent-polynomial
coefficients in `z`. -/
abbrev LSeries := LaurentSeries (LaurentPolynomial κ)

/-- A series `F ∈ κ[z, z⁻¹]((t))` is integral (lies in `κ[z, z⁻¹][[t]]`) if all negative
`t`-coefficients vanish. -/
@[expose] def isIntegralSeries {κ : Type*} [Field κ] (F : LSeries κ) : Prop :=
  ∀ d : ℤ, d < 0 → F.coeff d = 0

/-- Embedding `K = κ((t)) →+* κ[z, z⁻¹]((t))` via `LaurentPolynomial.C`. -/
@[expose] noncomputable def embedK : KField κ →+* LSeries κ where
  toFun c := c.map (LaurentPolynomial.C : κ →+* LaurentPolynomial κ)
  map_one' := by
    apply HahnSeries.ext; funext d
    simp [HahnSeries.coeff_one]
  map_mul' _ _ :=
    HahnSeries.map_mul (LaurentPolynomial.C : κ →+* LaurentPolynomial κ).toNonUnitalRingHom
  map_zero' := by apply HahnSeries.ext; funext d; simp
  map_add' a b := by apply HahnSeries.ext; funext d; simp

noncomputable instance instAlgebraKFieldLSeries : Algebra (KField κ) (LSeries κ) :=
  (embedK κ).toAlgebra

@[simp]
theorem coeff_embedK (c : KField κ) (d : ℤ) :
    (embedK κ c).coeff d = LaurentPolynomial.C (c.coeff d) := rfl

/-- Extract the `z^i`-coefficient as a formal Laurent series in `t`:
`(zCoeff F i).coeff d = (F.coeff d).coeff i`. -/
@[expose] noncomputable def zCoeff {κ : Type*} [Field κ] (F : LSeries κ) (i : ℤ) : KField κ where
  coeff d := (F.coeff d).coeff i
  isPWO_support' := by
    refine F.isPWO_support.mono fun d hd => ?_
    simp only [Function.mem_support, ne_eq] at hd ⊢
    intro h0
    exact hd (by rw [h0]; simp)

@[simp]
theorem coeff_zCoeff {κ : Type*} [Field κ] (F : LSeries κ) (i d : ℤ) :
    (zCoeff F i).coeff d = (F.coeff d).coeff i := rfl

theorem zCoeff_ext {κ : Type*} [Field κ] {F G : LSeries κ}
    (h : ∀ i : ℤ, zCoeff F i = zCoeff G i) : F = G := by
  ext d i
  exact congrArg (fun s : KField κ => s.coeff d) (h i)

@[simp]
theorem zCoeff_zero {κ : Type*} [Field κ] (i : ℤ) : zCoeff (0 : LSeries κ) i = 0 := by
  ext d; simp

theorem zCoeff_add {κ : Type*} [Field κ] (F G : LSeries κ) (i : ℤ) :
    zCoeff (F + G) i = zCoeff F i + zCoeff G i := by
  ext d; simp

theorem laurentCoeff_sum {κ α : Type*} [Field κ] (s : Finset α)
    (f : α → LaurentPolynomial κ) (i : ℤ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

theorem zCoeff_smul {κ : Type*} [Field κ] (c : KField κ) (F : LSeries κ) (i : ℤ) :
    zCoeff (c • F) i = c * zCoeff F i := by
  ext d
  change ((embedK κ c * F).coeff d).coeff i = (c * zCoeff F i).coeff d
  rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul]
  change (∑ x ∈ Finset.antidiagonal (embedK κ c).isPWO_support F.isPWO_support d,
      LaurentPolynomial.C (c.coeff x.1) * F.coeff x.2).coeff i = _
  rw [laurentCoeff_sum]
  have hterm : ∀ x : ℤ × ℤ,
      (LaurentPolynomial.C (c.coeff x.1) * F.coeff x.2).coeff i =
        c.coeff x.1 * (F.coeff x.2).coeff i := by
    intro x
    rw [← LaurentPolynomial.smul_eq_C_mul]
    simp
  simp_rw [hterm]
  refine (Finset.sum_subset ?_ ?_).symm
  · intro x hx
    rw [Finset.mem_antidiagonal] at hx ⊢
    refine ⟨?_, ?_, hx.2.2⟩
    · intro h0; exact hx.1 (by simpa [coeff_embedK] using h0)
    · intro h0; exact hx.2.1 (by simp [coeff_zCoeff, h0])
  · intro x hx hnot
    rw [Finset.mem_antidiagonal] at hx hnot
    by_cases h1 : c.coeff x.1 = 0
    · simp [h1]
    · have h2 : (F.coeff x.2).coeff i = 0 := by
        by_contra hne
        exact hnot ⟨h1, hne, hx.2.2⟩
      simp [h2]

/-! ### Quadratic theta exponents and formal theta series `T_{n,ℓ}(t^b u)` -/

/-- The quadratic `t`-exponent `N * (ν * ℓ + n * ν * (ν - 1) / 2) + b * (ℓ + n * ν)`. -/
@[expose] def thetaExp (N n : ℕ) (b ℓ ν : ℤ) : ℤ :=
  (N : ℤ) * (ν * ℓ + (n : ℤ) * (ν * (ν - 1) / 2)) + b * (ℓ + (n : ℤ) * ν)

theorem two_mul_thetaExp (N n : ℕ) (b ℓ ν : ℤ) :
    2 * thetaExp N n b ℓ ν =
      (N : ℤ) * (n : ℤ) * ν ^ 2 +
        (2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν + 2 * b * ℓ := by
  have heven : 2 ∣ ν * (ν - 1) := by
    rcases Int.even_or_odd ν with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by ring⟩
  have h1 : 2 * (ν * (ν - 1) / 2) = ν * (ν - 1) := Int.mul_ediv_cancel' heven
  simp only [thetaExp]
  calc
    2 * ((N : ℤ) * (ν * ℓ + (n : ℤ) * (ν * (ν - 1) / 2)) + b * (ℓ + (n : ℤ) * ν))
        = 2 * (N : ℤ) * ν * ℓ + (N : ℤ) * (n : ℤ) * (2 * (ν * (ν - 1) / 2)) +
            2 * b * (ℓ + (n : ℤ) * ν) := by ring
    _ = 2 * (N : ℤ) * ν * ℓ + (N : ℤ) * (n : ℤ) * (ν * (ν - 1)) +
            2 * b * (ℓ + (n : ℤ) * ν) := by rw [h1]
    _ = (N : ℤ) * (n : ℤ) * ν ^ 2 +
          (2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν + 2 * b * ℓ := by ring

theorem thetaExp_succ (N n : ℕ) (b ℓ ν : ℤ) :
    thetaExp N n b ℓ (ν + 1) - thetaExp N n b ℓ ν =
      (N : ℤ) * (ℓ + (n : ℤ) * ν) + b * (n : ℤ) := by
  have h1 := two_mul_thetaExp N n b ℓ (ν + 1)
  have h2 := two_mul_thetaExp N n b ℓ ν
  nlinarith

/-- Explicit bound on `|ν|` when `thetaExp N n b ℓ ν ≤ H`. -/
def thetaBound (N n : ℕ) (b ℓ H : ℤ) : ℤ :=
  |2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)| + |2 * b * ℓ| + 2 * |H| + 2

theorem abs_le_thetaBound_of_thetaExp_le {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    (b ℓ H ν : ℤ) (hle : thetaExp N n b ℓ ν ≤ H) :
    |ν| ≤ thetaBound N n b ℓ H := by
  set C := |2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)|
  set D := |2 * b * ℓ|
  have hNn : (1 : ℤ) ≤ (N : ℤ) * (n : ℤ) := by
    have h1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    have h2 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h2 := two_mul_thetaExp N n b ℓ ν
  have hC1 : -(C * |ν|) ≤ (2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν := by
    have habs : |((2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν)| = C * |ν| :=
      abs_mul _ _
    linarith [neg_abs_le ((2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν)]
  have hD1 : -D ≤ 2 * b * ℓ := neg_abs_le _
  have hνsq : |ν| ^ 2 = ν ^ 2 := sq_abs ν
  have hquad : |ν| ^ 2 - C * |ν| - D ≤ 2 * H := by
    have : |ν| ^ 2 ≤ (N : ℤ) * (n : ℤ) * ν ^ 2 := by
      rw [hνsq]; exact le_mul_of_one_le_left (sq_nonneg ν) hNn
    linarith
  by_contra hgt
  push Not at hgt
  simp only [thetaBound] at hgt
  have hCnonneg : 0 ≤ C := abs_nonneg _
  have hDnonneg : 0 ≤ D := abs_nonneg _
  have hHnonneg : 0 ≤ |H| := abs_nonneg _
  have hHle : H ≤ |H| := le_abs_self H
  have hstep : |ν| * (|ν| - C) ≥ |ν| := by nlinarith
  nlinarith

theorem thetaExp_bddBelow {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (b ℓ : ℤ) :
    ∃ M : ℤ, ∀ ν : ℤ, M ≤ thetaExp N n b ℓ ν := by
  set C := |2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)|
  set D := |2 * b * ℓ|
  refine ⟨-(C ^ 2 + D + 1), fun ν => ?_⟩
  have hNn : (1 : ℤ) ≤ (N : ℤ) * (n : ℤ) := by
    have h1 : (1 : ℤ) ≤ N := by exact_mod_cast hN
    have h2 : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h2 := two_mul_thetaExp N n b ℓ ν
  have hC1 : -(C * |ν|) ≤ (2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν := by
    have habs : |((2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν)| = C * |ν| :=
      abs_mul _ _
    linarith [neg_abs_le ((2 * (N : ℤ) * ℓ - (N : ℤ) * (n : ℤ) + 2 * b * (n : ℤ)) * ν)]
  have hD1 : -D ≤ 2 * b * ℓ := neg_abs_le _
  have hνsq : |ν| ^ 2 = ν ^ 2 := sq_abs ν
  have h1 : |ν| ^ 2 ≤ (N : ℤ) * (n : ℤ) * ν ^ 2 := by
    rw [hνsq]; exact le_mul_of_one_le_left (sq_nonneg ν) hNn
  have hsq : 0 ≤ (|ν| - C) ^ 2 := sq_nonneg _
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  have hD0 : 0 ≤ D := abs_nonneg _
  nlinarith

/-- Formal scaled theta series `T_{n,ℓ}(t^b u) = ∑_{ν ∈ ℤ} t^{thetaExp N n b ℓ ν} u^{ℓ + n*ν}`
in `κ[u, u⁻¹]((t))` (for `b = 0`, this is `T_{n,ℓ}(z)` of eq. (10)). -/
@[expose] noncomputable def thetaSeriesScaled (κ : Type*) [Field κ] (N n : ℕ)
    (hN : 0 < N) (hn : 0 < n) (b ℓ : ℤ) : LSeries κ where
  coeff d :=
    let B := thetaBound N n b ℓ d
    ∑ ν ∈ (Finset.Icc (-B) B).filter (fun ν => thetaExp N n b ℓ ν = d),
      LaurentPolynomial.T (ℓ + (n : ℤ) * ν)
  isPWO_support' := by
    obtain ⟨M, hM⟩ := thetaExp_bddBelow hN hn b ℓ
    have hbdd : BddBelow (Function.support fun d : ℤ =>
        let B := thetaBound N n b ℓ d
        ∑ ν ∈ (Finset.Icc (-B) B).filter (fun ν => thetaExp N n b ℓ ν = d),
          (LaurentPolynomial.T (ℓ + (n : ℤ) * ν) : LaurentPolynomial κ)) := by
      refine ⟨M, fun d hd => ?_⟩
      simp only [Function.mem_support, ne_eq] at hd
      by_contra hlt
      push Not at hlt
      apply hd
      apply Finset.sum_eq_zero
      intro ν hν
      simp only [Finset.mem_filter] at hν
      have := hM ν
      omega
    exact hbdd.isWF.isPWO

/-- Unscaled theta series `T_{n,ℓ}(z)` of eq. (10). -/
noncomputable abbrev thetaSeries (κ : Type*) [Field κ] (N n : ℕ)
    (hN : 0 < N) (hn : 0 < n) (ℓ : ℤ) : LSeries κ :=
  thetaSeriesScaled κ N n hN hn 0 ℓ

/-- Exact `z^i`-coefficient of `thetaSeriesScaled κ N n hN hn b ℓ`. -/
theorem coeff_thetaSeriesScaled_z {κ : Type*} [Field κ] {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (b ℓ d i : ℤ) :
    ((thetaSeriesScaled κ N n hN hn b ℓ).coeff d).coeff i =
      open scoped Classical in
      if ∃ ν : ℤ, ℓ + (n : ℤ) * ν = i ∧ thetaExp N n b ℓ ν = d then 1 else 0 := by
  classical
  change (∑ ν ∈ (Finset.Icc (-(thetaBound N n b ℓ d)) (thetaBound N n b ℓ d)).filter
      (fun ν => thetaExp N n b ℓ ν = d),
      (LaurentPolynomial.T (ℓ + (n : ℤ) * ν) : LaurentPolynomial κ)).coeff i = _
  rw [laurentCoeff_sum]
  have hT : ∀ k : ℤ, (LaurentPolynomial.T k : LaurentPolynomial κ).coeff i =
      if k = i then 1 else 0 := by
    intro k
    change (Finsupp.single k (1 : κ)) i = _
    simp only [Finsupp.single_apply]
  simp_rw [hT]
  by_cases hex : ∃ ν : ℤ, ℓ + (n : ℤ) * ν = i ∧ thetaExp N n b ℓ ν = d
  · rw [ite_eq_left_iff.mpr (fun h => absurd hex h)]
    rcases hex with ⟨ν₀, hνi, hνd⟩
    have hmem : ν₀ ∈ (Finset.Icc (-(thetaBound N n b ℓ d)) (thetaBound N n b ℓ d)).filter
        (fun ν => thetaExp N n b ℓ ν = d) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have habs := abs_le_thetaBound_of_thetaExp_le hN hn b ℓ d ν₀ (le_of_eq hνd)
      rw [abs_le] at habs
      exact ⟨habs, hνd⟩
    rw [Finset.sum_eq_single ν₀]
    · simp [hνi]
    · intro ν _ hne
      rw [ite_eq_right_iff]
      intro hEq
      exfalso
      apply hne
      have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      have hmul : (n : ℤ) * ν = (n : ℤ) * ν₀ := by linarith
      exact mul_left_cancel₀ hn0 hmul
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]
    apply Finset.sum_eq_zero
    intro ν hν
    simp only [Finset.mem_filter] at hν
    rw [ite_eq_right_iff]
    intro hEq
    exact absurd ⟨ν, hEq, hν.2⟩ hex

/-- **Lemma 3.1(ii)**: `T_{n,ℓ}(z)` satisfies the recurrence `c_{i+n} = q^i c_i` (eq. (11)). -/
theorem zCoeff_thetaSeries_add {κ : Type*} [Field κ] {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (ℓ i : ℤ) :
    zCoeff (thetaSeries κ N n hN hn ℓ) (i + n) =
      HahnSeries.single ((N : ℤ) * i) 1 * zCoeff (thetaSeries κ N n hN hn ℓ) i := by
  classical
  ext d
  have hsm : (HahnSeries.single ((N : ℤ) * i) (1 : κ) *
      zCoeff (thetaSeries κ N n hN hn ℓ) i).coeff d =
      (zCoeff (thetaSeries κ N n hN hn ℓ) i).coeff (d - (N : ℤ) * i) := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
      (x := zCoeff (thetaSeries κ N n hN hn ℓ) i) (a := d - (N : ℤ) * i) (b := (N : ℤ) * i)
    simpa [sub_add_cancel] using this
  rw [hsm]
  simp only [coeff_zCoeff, coeff_thetaSeriesScaled_z]
  congr 1
  apply propext
  constructor
  · rintro ⟨ν, h1, h2⟩
    refine ⟨ν - 1, by linarith, ?_⟩
    have hstep := thetaExp_succ N n 0 ℓ (ν - 1)
    have hsub : ν - 1 + 1 = ν := by ring
    rw [hsub] at hstep
    have hli : ℓ + (n : ℤ) * (ν - 1) = i := by linarith
    rw [hli, zero_mul, add_zero] at hstep
    linarith
  · rintro ⟨ν, h1, h2⟩
    refine ⟨ν + 1, by linarith, ?_⟩
    have hstep := thetaExp_succ N n 0 ℓ ν
    rw [h1, zero_mul, add_zero] at hstep
    linarith

/-- Formal theta space `Θ_n` (eq. (11)) for `n ≥ 1`. -/
@[expose] noncomputable def ThetaSpace (κ : Type*) [Field κ] (N n : ℕ) :
    Submodule (KField κ) (LSeries κ) where
  carrier := {F | ∀ i : ℤ, zCoeff F (i + n) = HahnSeries.single ((N : ℤ) * i) 1 * zCoeff F i}
  zero_mem' _ := by simp
  add_mem' {F G} hF hG i := by rw [zCoeff_add, zCoeff_add, hF i, hG i, mul_add]
  smul_mem' c {F} hF i := by
    rw [zCoeff_smul, zCoeff_smul, hF i]
    ring

theorem thetaSeries_mem_ThetaSpace {κ : Type*} [Field κ] {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (ℓ : ℤ) :
    thetaSeries κ N n hN hn ℓ ∈ ThetaSpace κ N n :=
  fun i => zCoeff_thetaSeries_add hN hn ℓ i

/-- **Lemma 3.1(ii)**: `{T_{n,0}, ..., T_{n,n-1}}` spans `Θ_n`. -/
theorem thetaSpace_eq_span {κ : Type*} [Field κ] {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    ∀ F ∈ ThetaSpace κ N n,
      F = ∑ j : Fin n, zCoeff F (j.1 : ℤ) • thetaSeries κ N n hN hn (j.1 : ℤ) := by
  classical
  intro F hF
  let G : LSeries κ := ∑ j : Fin n, zCoeff F (j.1 : ℤ) • thetaSeries κ N n hN hn (j.1 : ℤ)
  have hG : G ∈ ThetaSpace κ N n := by
    apply Submodule.sum_mem
    intro j _
    exact (ThetaSpace κ N n).smul_mem _ (thetaSeries_mem_ThetaSpace hN hn _)
  have hbase : ∀ j : Fin n, zCoeff F (j.1 : ℤ) = zCoeff G (j.1 : ℤ) := by
    intro j
    have hzG : zCoeff G (j.1 : ℤ) =
        ∑ k : Fin n, zCoeff F (k.1 : ℤ) * zCoeff (thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ) := by
      ext d
      simp only [G, coeff_zCoeff, HahnSeries.coeff_sum]
      rw [laurentCoeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (zCoeff (zCoeff F (k.1 : ℤ) • thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ)).coeff d = _
      rw [zCoeff_smul]
    rw [hzG, Finset.sum_eq_single j]
    · have h1 : zCoeff (thetaSeries κ N n hN hn (j.1 : ℤ)) (j.1 : ℤ) = 1 := by
        ext d
        rw [coeff_zCoeff, coeff_thetaSeriesScaled_z, HahnSeries.coeff_one]
        congr 1; apply propext
        constructor
        · rintro ⟨ν, hν1, hν2⟩
          have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
          have hν0 : ν = 0 := mul_left_cancel₀ hn0 (by linarith)
          subst hν0; simp [thetaExp] at hν2; exact hν2.symm
        · intro hd0; subst hd0; exact ⟨0, by simp, by simp [thetaExp]⟩
      rw [h1, mul_one]
    · intro k _ hkj
      have h0 : zCoeff (thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ) = 0 := by
        ext d
        rw [coeff_zCoeff, coeff_thetaSeriesScaled_z, HahnSeries.coeff_zero, ite_eq_right_iff]
        rintro ⟨ν, hν, _⟩
        exfalso; apply hkj
        have hlt1 : (k.1 : ℤ) < n := by exact_mod_cast k.2
        have hlt2 : (j.1 : ℤ) < n := by exact_mod_cast j.2
        have hν0 : ν = 0 := by nlinarith
        subst hν0; exact Fin.ext (by omega)
      rw [h0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hall : ∀ (j : Fin n) (q : ℤ),
      zCoeff F ((j.1 : ℤ) + (n : ℤ) * q) = zCoeff G ((j.1 : ℤ) + (n : ℤ) * q) := by
    intro j q
    induction q using Int.induction_on with
    | zero => simpa using hbase j
    | succ k ih =>
      have hidx : (j.1 : ℤ) + (n : ℤ) * ((k : ℤ) + 1) = ((j.1 : ℤ) + (n : ℤ) * k) + n := by ring
      rw [hidx, hF, hG, ih]
    | pred k ih =>
      have hidx : ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1)) + n =
          (j.1 : ℤ) + (n : ℤ) * (-(k : ℤ)) := by
        ring
      have hF' := hF ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1))
      have hG' := hG ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1))
      rw [hidx] at hF' hG'
      have hEq : HahnSeries.single ((N : ℤ) * ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1))) (1 : κ) *
          zCoeff F ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1)) =
        HahnSeries.single ((N : ℤ) * ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1))) (1 : κ) *
          zCoeff G ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1)) := by
        rw [← hF', ← hG', ih]
      have hne : HahnSeries.single
          ((N : ℤ) * ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1))) (1 : κ) ≠ 0 := by
        intro h0
        have := congrArg
          (fun s : KField κ => s.coeff ((N : ℤ) * ((j.1 : ℤ) + (n : ℤ) * (-(k : ℤ) - 1)))) h0
        simp at this
      exact mul_left_cancel₀ hne hEq
  apply zCoeff_ext
  intro i
  have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
  let r : ℕ := (i % (n : ℤ)).toNat
  have hrlt : r < n := by
    have h1 := Int.emod_lt_of_pos i hnpos
    have h2 := Int.emod_nonneg i hnpos.ne'
    omega
  have hrEq : (r : ℤ) = i % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg i hnpos.ne')
  have hiEq : (r : ℤ) + (n : ℤ) * (i / (n : ℤ)) = i := by
    rw [hrEq]; linarith [Int.mul_ediv_add_emod i (n : ℤ)]
  rw [← hiEq]
  exact hall ⟨r, hrlt⟩ (i / (n : ℤ))

/-- **Lemma 3.1(ii)**: `dim_K Θ_n = n`. -/
theorem finrank_thetaSpace {κ : Type*} [Field κ] {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    Module.finrank (KField κ) (ThetaSpace κ N n) = n := by
  classical
  let v : Fin n → ThetaSpace κ N n :=
    fun j => ⟨thetaSeries κ N n hN hn (j.1 : ℤ), thetaSeries_mem_ThetaSpace hN hn _⟩
  have hli : LinearIndependent (KField κ) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : (∑ k : Fin n, c k • thetaSeries κ N n hN hn (k.1 : ℤ)) = 0 := by
      simpa [v] using congrArg Subtype.val hc
    have hzj := congrArg (fun F : LSeries κ => zCoeff F (j.1 : ℤ)) hval
    rw [zCoeff_zero] at hzj
    have hsum : zCoeff (∑ k : Fin n, c k • thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ) =
        ∑ k : Fin n, c k * zCoeff (thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ) := by
      ext d
      simp only [coeff_zCoeff, HahnSeries.coeff_sum]
      rw [laurentCoeff_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (zCoeff (c k • thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ)).coeff d = _
      rw [zCoeff_smul]
    rw [hsum, Finset.sum_eq_single j] at hzj
    · have h1 : zCoeff (thetaSeries κ N n hN hn (j.1 : ℤ)) (j.1 : ℤ) = 1 := by
        ext d
        rw [coeff_zCoeff, coeff_thetaSeriesScaled_z, HahnSeries.coeff_one]
        congr 1; apply propext
        constructor
        · rintro ⟨ν, hν1, hν2⟩
          have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
          have hν0 : ν = 0 := mul_left_cancel₀ hn0 (by linarith)
          subst hν0; simp [thetaExp] at hν2; exact hν2.symm
        · intro hd0; subst hd0; exact ⟨0, by simp, by simp [thetaExp]⟩
      simpa [h1] using hzj
    · intro k _ hkj
      have h0 : zCoeff (thetaSeries κ N n hN hn (k.1 : ℤ)) (j.1 : ℤ) = 0 := by
        ext d
        rw [coeff_zCoeff, coeff_thetaSeriesScaled_z, HahnSeries.coeff_zero, ite_eq_right_iff]
        rintro ⟨ν, hν, _⟩
        exfalso; apply hkj
        have hlt1 : (k.1 : ℤ) < n := by exact_mod_cast k.2
        have hlt2 : (j.1 : ℤ) < n := by exact_mod_cast j.2
        have hν0 : ν = 0 := by nlinarith
        subst hν0; exact Fin.ext (by omega)
      rw [h0, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  have hsp : ⊤ ≤ Submodule.span (KField κ) (Set.range v) := by
    intro F _
    have hF := thetaSpace_eq_span hN hn F.1 F.2
    have hF' : F = ∑ j : Fin n, zCoeff F.1 (j.1 : ℤ) • v j := by
      apply Subtype.ext
      simpa [v] using hF
    rw [hF']
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let b : Module.Basis (Fin n) (KField κ) (ThetaSpace κ N n) := Module.Basis.mk hli hsp
  simpa using Module.finrank_eq_card_basis b

/-! ### Lemma 3.1(i): Scaling `z = t^b u` via `HasScaledZ` -/

/-- `HasScaledZ b F F'` means `F'(u) = F(t^b u)`, i.e. the `u^i`-coefficient of `F'`
equals `t^{b*i}` times the `z^i`-coefficient of `F` for every `i : ℤ`. -/
@[expose] def HasScaledZ {κ : Type*} [Field κ] (b : ℤ) (F F' : LSeries κ) : Prop :=
  ∀ i : ℤ, zCoeff F' i = HahnSeries.single (b * i) 1 * zCoeff F i

theorem hasScaledZ_zero {κ : Type*} [Field κ] (b : ℤ) :
    HasScaledZ b (0 : LSeries κ) 0 := by
  intro i; simp

theorem hasScaledZ_embedK {κ : Type*} [Field κ] (b : ℤ) (c : KField κ) :
    HasScaledZ b (embedK κ c) (embedK κ c) := by
  intro i
  ext d
  have hsm : (HahnSeries.single (b * i) (1 : κ) * zCoeff (embedK κ c) i).coeff d =
      (zCoeff (embedK κ c) i).coeff (d - b * i) := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
      (x := zCoeff (embedK κ c) i) (a := d - b * i) (b := b * i)
    simpa [sub_add_cancel] using this
  rw [hsm]
  simp only [coeff_zCoeff, coeff_embedK]
  by_cases hi : i = 0
  · subst hi; simp
  · have hC : ∀ e : ℤ, (LaurentPolynomial.C (c.coeff e)).coeff i = 0 := by
      intro e
      change (Finsupp.single (0 : ℤ) (c.coeff e)) i = 0
      simp [Ne.symm hi]
    rw [hC, hC]

theorem hasScaledZ_one {κ : Type*} [Field κ] (b : ℤ) :
    HasScaledZ b (1 : LSeries κ) 1 := by
  simpa only [map_one] using hasScaledZ_embedK (κ := κ) b 1

theorem hasScaledZ_add {κ : Type*} [Field κ] {b : ℤ} {F₁ F₁' F₂ F₂' : LSeries κ}
    (h₁ : HasScaledZ b F₁ F₁') (h₂ : HasScaledZ b F₂ F₂') :
    HasScaledZ b (F₁ + F₂) (F₁' + F₂') := by
  intro i
  rw [zCoeff_add, zCoeff_add, h₁ i, h₂ i, mul_add]

theorem hasScaledZ_smul {κ : Type*} [Field κ] {b : ℤ} (c : KField κ) {F F' : LSeries κ}
    (h : HasScaledZ b F F') :
    HasScaledZ b (c • F) (c • F') := by
  intro i
  rw [zCoeff_smul, zCoeff_smul, h i]
  ring

theorem hasScaledZ_mul {κ : Type*} [Field κ] {b : ℤ} {F₁ F₁' F₂ F₂' : LSeries κ}
    (h₁ : HasScaledZ b F₁ F₁') (h₂ : HasScaledZ b F₂ F₂') :
    HasScaledZ b (F₁ * F₂) (F₁' * F₂') := by
  classical
  intro i
  ext d
  have hsm : (HahnSeries.single (b * i) (1 : κ) * zCoeff (F₁ * F₂) i).coeff d =
      (zCoeff (F₁ * F₂) i).coeff (d - b * i) := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
      (x := zCoeff (F₁ * F₂) i) (a := d - b * i) (b := b * i)
    simpa [sub_add_cancel] using this
  rw [hsm]
  simp only [coeff_zCoeff]
  let pairSet (A B : LSeries κ) (e k : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    (Finset.antidiagonal A.isPWO_support B.isPWO_support e).biUnion fun x =>
      (((A.coeff x.1).coeff.support ×ˢ (B.coeff x.2).coeff.support).filter
        fun y => y.1 + y.2 = k).map
        ⟨fun y => (x, y), fun _ _ hEq => (Prod.mk.inj hEq).2⟩
  have hpair_eq : ∀ (A B : LSeries κ) (e k : ℤ),
      ((A * B).coeff e).coeff k =
        ∑ z ∈ pairSet A B e k, (A.coeff z.1.1).coeff z.2.1 * (B.coeff z.1.2).coeff z.2.2 := by
    intro A B e k
    rw [HahnSeries.coeff_mul, laurentCoeff_sum]
    have hdisj : Set.PairwiseDisjoint
        (Finset.antidiagonal A.isPWO_support B.isPWO_support e : Set (ℤ × ℤ))
        (fun x => (((A.coeff x.1).coeff.support ×ˢ (B.coeff x.2).coeff.support).filter
          fun y => y.1 + y.2 = k).map
          ⟨fun y => (x, y), fun _ _ hEq => (Prod.mk.inj hEq).2⟩) := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_map] at hz₁ hz₂
      rcases hz₁ with ⟨y₁, _, hEq1⟩
      rcases hz₂ with ⟨y₂, _, hEq2⟩
      exact hne (Prod.mk.inj (hEq1.trans hEq2.symm)).1
    dsimp only [pairSet]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_map, AddMonoidAlgebra.coeff_mul, Finset.sum_filter, Finset.sum_product]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => rfl
  rw [hpair_eq F₁' F₂' d i, hpair_eq F₁ F₂ (d - b * i) i]
  have h1_rec : ∀ (u d₁ : ℤ), (F₁'.coeff (d₁ + b * u)).coeff u = (F₁.coeff d₁).coeff u := by
    intro u d₁
    have h := congrArg (fun s : KField κ => s.coeff (d₁ + b * u)) (h₁ u)
    simpa [coeff_zCoeff, HahnSeries.coeff_single_mul_add] using h
  have h2_rec : ∀ (v d₂ : ℤ), (F₂'.coeff (d₂ + b * v)).coeff v = (F₂.coeff d₂).coeff v := by
    intro v d₂
    have h := congrArg (fun s : KField κ => s.coeff (d₂ + b * v)) (h₂ v)
    simpa [coeff_zCoeff, HahnSeries.coeff_single_mul_add] using h
  refine (Finset.sum_bij
    (fun (z : (ℤ × ℤ) × (ℤ × ℤ)) _ =>
      ((z.1.1 + b * z.2.1, z.1.2 + b * z.2.2), (z.2.1, z.2.2)))
    ?_ ?_ ?_ ?_).symm
  · intro z hz
    simp only [pairSet, Finset.mem_biUnion, Finset.mem_antidiagonal, ne_eq,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hz ⊢
    rcases hz with ⟨⟨d₁, d₂⟩, ⟨_, _, hdsum⟩, ⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
    refine ⟨(d₁ + b * u, d₂ + b * v), ⟨?_, ?_, ?_⟩, (u, v), ⟨⟨?_, ?_⟩, huv⟩, rfl⟩
    · intro h0; apply hu; rw [← h1_rec u d₁, h0]; simp
    · intro h0; apply hv; rw [← h2_rec v d₂, h0]; simp
    · calc
        (d₁ + b * u) + (d₂ + b * v) = (d₁ + d₂) + b * (u + v) := by ring
        _ = (d - b * i) + b * i := by rw [hdsum, huv]
        _ = d := by ring
    · rwa [h1_rec u d₁]
    · rwa [h2_rec v d₂]
  · intro z₁ _ z₂ _ hEq
    rcases Prod.mk.inj hEq with ⟨h1', h2'⟩
    rcases Prod.mk.inj h2' with ⟨hu, hv⟩
    rcases Prod.mk.inj h1' with ⟨hd1, hd2⟩
    have hd1' : z₁.1.1 = z₂.1.1 := by rw [hu] at hd1; linarith
    have hd2' : z₁.1.2 = z₂.1.2 := by rw [hv] at hd2; linarith
    exact Prod.ext (Prod.ext hd1' hd2') (Prod.ext hu hv)
  · intro z hz
    simp only [pairSet, Finset.mem_biUnion, Finset.mem_antidiagonal, ne_eq,
      Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff] at hz
    rcases hz with ⟨⟨d₁, d₂⟩, ⟨_, _, hdsum⟩, ⟨u, v⟩, ⟨⟨hu, hv⟩, huv⟩, rfl⟩
    refine ⟨((d₁ - b * u, d₂ - b * v), (u, v)), ?_, ?_⟩
    · simp only [pairSet, Finset.mem_biUnion, Finset.mem_antidiagonal, ne_eq,
        Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finsupp.mem_support_iff]
      have hu_rec : (F₁.coeff (d₁ - b * u)).coeff u = (F₁'.coeff d₁).coeff u := by
        have := h1_rec u (d₁ - b * u)
        simpa using this.symm
      have hv_rec : (F₂.coeff (d₂ - b * v)).coeff v = (F₂'.coeff d₂).coeff v := by
        have := h2_rec v (d₂ - b * v)
        simpa using this.symm
      refine ⟨(d₁ - b * u, d₂ - b * v), ⟨?_, ?_, ?_⟩, (u, v), ⟨⟨?_, ?_⟩, huv⟩, rfl⟩
      · intro h0; apply hu; rw [← hu_rec, h0]; simp
      · intro h0; apply hv; rw [← hv_rec, h0]; simp
      · calc
          (d₁ - b * u) + (d₂ - b * v) = (d₁ + d₂) - b * (u + v) := by ring
          _ = d - b * i := by rw [hdsum, huv]
      · rwa [hu_rec]
      · rwa [hv_rec]
    · exact Prod.ext (Prod.ext (by simp; rfl) (by simp; rfl)) (Prod.ext rfl rfl)
  · intro z _
    rw [h1_rec z.2.1 z.1.1, h2_rec z.2.2 z.1.2]

/-- Multiplication by the Laurent monomial `z^k` shifts `zCoeff` by `-k`. -/
theorem zCoeff_single_T_mul {κ : Type*} [Field κ] (k : ℤ) (F : LSeries κ) (i : ℤ) :
    zCoeff (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T k) * F) i = zCoeff F (i - k) := by
  ext d
  simp only [coeff_zCoeff]
  have h0 : (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T k) * F).coeff d =
      LaurentPolynomial.T k * F.coeff d := by
    simp
  rw [h0]
  rw [AddMonoidAlgebra.coeff_mul]
  change ∑ a ∈ (Finsupp.single k (1 : κ)).support, ∑ b ∈ (F.coeff d).coeff.support,
    (if a + b = i then (Finsupp.single k (1 : κ)) a * (F.coeff d).coeff b else 0) =
    (F.coeff d).coeff (i - k)
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same]
  by_cases hmem : i - k ∈ (F.coeff d).coeff.support
  · rw [Finset.sum_eq_single (i - k)]
    · simp [add_sub_cancel]
    · intro b _ hb; rw [ite_eq_right]; omega
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hmem).symm
    · intro b hb; rw [ite_eq_right]; intro h
      have : b = i - k := by omega
      exact hmem (this ▸ hb)

/-- Membership in `Θ_n` is equivalent to the `z ↦ q z` scaling identity `F(q z) = z^{-n} F(z)`. -/
theorem mem_ThetaSpace_iff_hasScaledZ {κ : Type*} [Field κ] {N n : ℕ} {F : LSeries κ} :
    F ∈ ThetaSpace κ N n ↔
      HasScaledZ (N : ℤ) F (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(n : ℤ))) * F) := by
  constructor
  · intro h i
    rw [zCoeff_single_T_mul]
    simpa [sub_neg_eq_add] using h i
  · intro h i
    have hi := h i
    rw [zCoeff_single_T_mul] at hi
    simpa [sub_neg_eq_add] using hi

/-- **Lemma 3.1(iii)**: Graded multiplication `Θ_a * Θ_b ⊆ Θ_{a+b}`, proved via the
Laurent monomial shift `(FH)(q z) = F(q z) H(q z) = z^{-(a+b)} (FH)(z)`. -/
theorem mul_mem_ThetaSpace {κ : Type*} [Field κ] {N a b : ℕ}
    {F G : LSeries κ} (hF : F ∈ ThetaSpace κ N a) (hG : G ∈ ThetaSpace κ N b) :
    F * G ∈ ThetaSpace κ N (a + b) := by
  rw [mem_ThetaSpace_iff_hasScaledZ] at hF hG ⊢
  have hmul := hasScaledZ_mul hF hG
  have hshift :
      (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(a : ℤ))) * F) *
        (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(b : ℤ))) * G) =
      HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-((a + b : ℕ) : ℤ))) * (F * G) := by
    have hT : HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(a : ℤ)) : LaurentPolynomial κ) *
        HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(b : ℤ)) : LaurentPolynomial κ) =
        HahnSeries.single (0 : ℤ)
          (LaurentPolynomial.T (-((a + b : ℕ) : ℤ)) : LaurentPolynomial κ) := by
      rw [HahnSeries.single_mul_single, zero_add, ← LaurentPolynomial.T_add]
      congr 2; push_cast; ring
    calc (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(a : ℤ))) * F) *
          (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(b : ℤ))) * G)
        = (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(a : ℤ))) *
            HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-(b : ℤ)))) * (F * G) := by ring
      _ = HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-((a + b : ℕ) : ℤ))) * (F * G) := by
          rw [hT]
  rwa [hshift] at hmul

theorem hasScaledZ_thetaSeries {κ : Type*} [Field κ] {N n : ℕ}
    (hN : 0 < N) (hn : 0 < n) (b ℓ : ℤ) :
    HasScaledZ b (thetaSeries κ N n hN hn ℓ) (thetaSeriesScaled κ N n hN hn b ℓ) := by
  classical
  intro i
  ext d
  have hsm : (HahnSeries.single (b * i) (1 : κ) *
      zCoeff (thetaSeries κ N n hN hn ℓ) i).coeff d =
      (zCoeff (thetaSeries κ N n hN hn ℓ) i).coeff (d - b * i) := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : κ))
      (x := zCoeff (thetaSeries κ N n hN hn ℓ) i) (a := d - b * i) (b := b * i)
    simpa [sub_add_cancel] using this
  rw [hsm]
  simp only [coeff_zCoeff, coeff_thetaSeriesScaled_z]
  congr 1; apply propext
  constructor
  · rintro ⟨ν, h1, h2⟩
    refine ⟨ν, h1, ?_⟩
    simp only [thetaExp, zero_mul, add_zero] at h2 ⊢
    rw [h1] at h2
    linarith
  · rintro ⟨ν, h1, h2⟩
    refine ⟨ν, h1, ?_⟩
    simp only [thetaExp, zero_mul, add_zero] at h2 ⊢
    rw [h1]
    linarith

theorem hasScaledZ_eq_zero_iff {κ : Type*} [Field κ] {b : ℤ} {F F' : LSeries κ}
    (h : HasScaledZ b F F') : F = 0 ↔ F' = 0 := by
  constructor
  · intro h0; subst h0
    apply zCoeff_ext; intro i
    rw [h i, zCoeff_zero, mul_zero]
  · intro h0; subst h0
    apply zCoeff_ext; intro i
    have hi := h i
    rw [zCoeff_zero] at hi
    have hne : HahnSeries.single (b * i) (1 : κ) ≠ 0 := by
      intro hzero
      have := congrArg (fun s : KField κ => s.coeff (b * i)) hzero
      simp at this
    exact (mul_eq_zero.mp hi.symm).resolve_left hne

theorem hasScaledZ_aeval {κ : Type*} [Field κ] {σ : Type*} {b : ℤ}
    {A B : σ → LSeries κ} (hAB : ∀ s, HasScaledZ b (A s) (B s))
    (f : MvPolynomial σ (KField κ)) :
    HasScaledZ b (MvPolynomial.aeval A f) (MvPolynomial.aeval B f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact hasScaledZ_embedK (κ := κ) b c
  | add p q hp hq =>
    rw [map_add, map_add]; exact hasScaledZ_add hp hq
  | mul_X p s hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact hasScaledZ_mul hp (hAB s)

end FormalTheta

end NagataElementary
