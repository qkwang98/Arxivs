/-
Lean 4 formalization of Section 2 (Definitions, Lemma 2.1, Propositions 2.2 and 2.4)
of "Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf; revised from v9-edited).
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public section

open Finset MvPolynomial

namespace NagataElementary

/-! ### Section 1.2: Homogeneous forms and multiplicity at an affine point -/

section Multiplicity

variable {L : Type*} [CommRing L]

/-- Translated dehomogenization `g(A + ξ, B + η) = f(A + ξ, B + η, 1)` in `L[ξ, η]`. -/
@[expose] noncomputable def translateDehom (A B : L) :
    MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 2) L :=
  MvPolynomial.aeval ![MvPolynomial.C A + MvPolynomial.X 0, MvPolynomial.C B + MvPolynomial.X 1, 1]

/-- `hasMultGe A B m f` means `mult_{(A:B:1)}(f) ≥ m`, i.e., all `(i, j)`-coefficients of
`f(A + ξ, B + η, 1)` with `i + j < m` vanish. -/
@[expose] def hasMultGe (A B : L) (m : ℕ) (f : MvPolynomial (Fin 3) L) : Prop :=
  ∀ α : Fin 2 →₀ ℕ, α 0 + α 1 < m → (translateDehom A B f).coeff α = 0

theorem hasMultGe_zero (A B : L) (f : MvPolynomial (Fin 3) L) : hasMultGe A B 0 f := by
  intro α hα; omega

theorem hasMultGe_of_zero (A B : L) (m : ℕ) : hasMultGe A B m 0 := by
  intro α _; simp

theorem hasMultGe_add {A B : L} {m : ℕ} {f g : MvPolynomial (Fin 3) L}
    (hf : hasMultGe A B m f) (hg : hasMultGe A B m g) :
    hasMultGe A B m (f + g) := by
  intro α hα
  simp [map_add, hf α hα, hg α hα]

theorem hasMultGe_smul {A B : L} {m : ℕ} (c : L) {f : MvPolynomial (Fin 3) L}
    (hf : hasMultGe A B m f) :
    hasMultGe A B m (c • f) := by
  intro α hα
  rw [map_smul, MvPolynomial.coeff_smul, hf α hα, smul_zero]

/-- Superadditivity of multiplicity under polynomial multiplication. -/
theorem hasMultGe_mul {A B : L} {m₁ m₂ : ℕ} {f g : MvPolynomial (Fin 3) L}
    (hf : hasMultGe A B m₁ f) (hg : hasMultGe A B m₂ g) :
    hasMultGe A B (m₁ + m₂) (f * g) := by
  intro α hα
  rw [map_mul, MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨β, γ⟩ hβγ
  rw [Finset.mem_antidiagonal] at hβγ
  have hdeg : (β 0 + β 1) + (γ 0 + γ 1) = α 0 + α 1 := by
    have h0 : β 0 + γ 0 = α 0 := by simpa using DFunLike.congr_fun hβγ 0
    have h1 : β 1 + γ 1 = α 1 := by simpa using DFunLike.congr_fun hβγ 1
    omega
  by_cases h1 : β 0 + β 1 < m₁
  · rw [hf β h1, zero_mul]
  · have h2 : γ 0 + γ 1 < m₂ := by omega
    rw [hg γ h2, mul_zero]

theorem hasMultGe_pow {A B : L} {m : ℕ} {f : MvPolynomial (Fin 3) L}
    (hf : hasMultGe A B m f) : ∀ n : ℕ, hasMultGe A B (n * m) (f ^ n)
  | 0 => by simpa using hasMultGe_zero A B 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact hasMultGe_mul (hasMultGe_pow hf n) hf

theorem hasMultGe_prod {ι : Type*} {A B : L} (s : Finset ι)
    (m : ι → ℕ) (f : ι → MvPolynomial (Fin 3) L)
    (h : ∀ i ∈ s, hasMultGe A B (m i) (f i)) :
    hasMultGe A B (∑ i ∈ s, m i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMultGe_zero A B 1
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hasMultGe_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Base-change functoriality of `translateDehom` along a ring homomorphism `φ : L →+* L'`. -/
theorem map_translateDehom {L' : Type*} [CommRing L'] (φ : L →+* L')
    (A B : L) (f : MvPolynomial (Fin 3) L) :
    MvPolynomial.map φ (translateDehom A B f) =
      translateDehom (φ A) (φ B) (MvPolynomial.map φ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [translateDehom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp [translateDehom]

theorem hasMultGe_map {L' : Type*} [CommRing L'] (φ : L →+* L')
    {A B : L} {m : ℕ} {f : MvPolynomial (Fin 3) L}
    (hf : hasMultGe A B m f) :
    hasMultGe (φ A) (φ B) m (MvPolynomial.map φ f) := by
  intro α hα
  rw [← map_translateDehom, MvPolynomial.coeff_map, hf α hα, map_zero]

/-- Multiplicity `mult_{(A:B:1)}(f)` as a natural number. -/
@[expose] noncomputable def mult (A B : L) (f : MvPolynomial (Fin 3) L) : ℕ :=
  sInf {n : ℕ | ∃ α : Fin 2 →₀ ℕ, α 0 + α 1 = n ∧ (translateDehom A B f).coeff α ≠ 0}

theorem hasMultGe_mult (A B : L) (f : MvPolynomial (Fin 3) L) :
    hasMultGe A B (mult A B f) f := by
  intro α hα
  by_contra hne
  have hmem : α 0 + α 1 ∈
      {n : ℕ | ∃ β : Fin 2 →₀ ℕ, β 0 + β 1 = n ∧ (translateDehom A B f).coeff β ≠ 0} :=
    ⟨α, rfl, hne⟩
  have hle : mult A B f ≤ α 0 + α 1 := Nat.sInf_le hmem
  omega

theorem mult_ge_iff_of_ne_zero {A B : L} {f : MvPolynomial (Fin 3) L}
    (hne : translateDehom A B f ≠ 0) (m : ℕ) :
    m ≤ mult A B f ↔ hasMultGe A B m f := by
  constructor
  · intro hm α hα
    exact hasMultGe_mult A B f α (lt_of_lt_of_le hα hm)
  · intro h
    have hne_set : {n : ℕ | ∃ α : Fin 2 →₀ ℕ, α 0 + α 1 = n ∧
        (translateDehom A B f).coeff α ≠ 0}.Nonempty := by
      obtain ⟨α, hα⟩ := MvPolynomial.exists_coeff_ne_zero hne
      exact ⟨α 0 + α 1, α, rfl, hα⟩
    exact le_csInf hne_set fun n ⟨α, hαn, hαne⟩ => by
      by_contra hlt
      exact hαne (h α (by omega))

/-- **Product additivity of affine multiplicity** (Section 1.2):
For nonzero polynomials `f, g` whose translated dehomogenizations at `(A, B)` are nonzero
over a field `L`, `mult A B (f * g) = mult A B f + mult A B g`. -/
theorem mult_mul {L : Type*} [Field L] {A B : L} {f g : MvPolynomial (Fin 3) L}
    (hf : translateDehom A B f ≠ 0) (hg : translateDehom A B g ≠ 0) :
    mult A B (f * g) = mult A B f + mult A B g := by
  have hfg : translateDehom A B (f * g) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hf hg
  have hge : mult A B f + mult A B g ≤ mult A B (f * g) := by
    refine (mult_ge_iff_of_ne_zero hfg _).mpr ?_
    exact hasMultGe_mul (hasMultGe_mult A B f) (hasMultGe_mult A B g)
  have hle : mult A B (f * g) ≤ mult A B f + mult A B g := by
    -- Pick the monomials of minimum total degree with maximal first coordinate in `f` and `g`.
    let pf := translateDehom A B f
    let pg := translateDehom A B g
    let mf := mult A B f
    let mg := mult A B g
    have hSf : (pf.support.filter (fun α => α 0 + α 1 = mf)).Nonempty := by
      have hne : {n : ℕ | ∃ α : Fin 2 →₀ ℕ, α 0 + α 1 = n ∧ pf.coeff α ≠ 0}.Nonempty := by
        obtain ⟨α, hα⟩ := MvPolynomial.exists_coeff_ne_zero hf
        exact ⟨α 0 + α 1, α, rfl, hα⟩
      obtain ⟨α, hdeg, hα⟩ := Nat.sInf_mem hne
      exact ⟨α, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hα, hdeg⟩⟩
    have hSg : (pg.support.filter (fun β => β 0 + β 1 = mg)).Nonempty := by
      have hne : {n : ℕ | ∃ β : Fin 2 →₀ ℕ, β 0 + β 1 = n ∧ pg.coeff β ≠ 0}.Nonempty := by
        obtain ⟨β, hβ⟩ := MvPolynomial.exists_coeff_ne_zero hg
        exact ⟨β 0 + β 1, β, rfl, hβ⟩
      obtain ⟨β, hdeg, hβ⟩ := Nat.sInf_mem hne
      exact ⟨β, Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hβ, hdeg⟩⟩
    obtain ⟨α₀, hα₀, hα₀_max⟩ :=
      Finset.exists_max_image _ (fun α : Fin 2 →₀ ℕ => α 0) hSf
    obtain ⟨β₀, hβ₀, hβ₀_max⟩ :=
      Finset.exists_max_image _ (fun β : Fin 2 →₀ ℕ => β 0) hSg
    rw [Finset.mem_filter] at hα₀ hβ₀
    have hcoeff_ne : (pf * pg).coeff (α₀ + β₀) ≠ 0 := by
      rw [MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (α₀, β₀)]
      · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hα₀.1)
          (MvPolynomial.mem_support_iff.mp hβ₀.1)
      · rintro ⟨α, β⟩ hmem hne
        rw [Finset.mem_antidiagonal] at hmem
        by_cases hαs : α ∈ pf.support
        · by_cases hβs : β ∈ pg.support
          · have hα_ge : mf ≤ α 0 + α 1 :=
              Nat.sInf_le ⟨α, rfl, MvPolynomial.mem_support_iff.mp hαs⟩
            have hβ_ge : mg ≤ β 0 + β 1 :=
              Nat.sInf_le ⟨β, rfl, MvPolynomial.mem_support_iff.mp hβs⟩
            have hsum : (α 0 + α 1) + (β 0 + β 1) = mf + mg := by
              have h0 : α 0 + β 0 = α₀ 0 + β₀ 0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hmem
              have h1 : α 1 + β 1 = α₀ 1 + β₀ 1 := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hmem
              omega
            have hα_eq : α 0 + α 1 = mf := by omega
            have hβ_eq : β 0 + β 1 = mg := by omega
            have hα_le : α 0 ≤ α₀ 0 := hα₀_max α (Finset.mem_filter.mpr ⟨hαs, hα_eq⟩)
            have hβ_le : β 0 ≤ β₀ 0 := hβ₀_max β (Finset.mem_filter.mpr ⟨hβs, hβ_eq⟩)
            have h0 : α 0 + β 0 = α₀ 0 + β₀ 0 := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hmem
            have hα0_eq : α 0 = α₀ 0 := by omega
            have hβ0_eq : β 0 = β₀ 0 := by omega
            have hα_eq' : α = α₀ := by
              ext i; fin_cases i
              · exact hα0_eq
              · dsimp; omega
            have hβ_eq' : β = β₀ := by
              ext i; fin_cases i
              · exact hβ0_eq
              · dsimp; omega
            exact absurd (Prod.ext hα_eq' hβ_eq') hne
          · rw [MvPolynomial.notMem_support_iff.mp hβs, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp hαs, zero_mul]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_antidiagonal.mpr rfl)
    have hcoeff_fg : (translateDehom A B (f * g)).coeff (α₀ + β₀) ≠ 0 := by
      rw [map_mul]; exact hcoeff_ne
    have hdeg_eq : (α₀ + β₀) 0 + (α₀ + β₀) 1 = mf + mg := by
      simp only [Finsupp.add_apply]; omega
    exact Nat.sInf_le ⟨α₀ + β₀, hdeg_eq, hcoeff_fg⟩
  exact le_antisymm hle hge

end Multiplicity

/-! ### Section 2: Exponent triangle `ℰ` and Proposition 2.4 -/

section ExponentTriangle

theorem nine_mul_lt_of_deg_bound {r h m : ℕ} (hr : 10 ≤ r) (hh : 0 < h) (hm : 0 < m)
    (hdeg : 9 * h ^ 2 ≤ r * m ^ 2) : 9 * h < r * m := by
  have hsq : (9 * h) ^ 2 < (r * m) ^ 2 := by
    have h1 : (9 * h) ^ 2 = 9 * (9 * h ^ 2) := by ring
    have h2 : 9 * (r * m ^ 2) < r * (r * m ^ 2) := by
      have hm2 : 0 < r * m ^ 2 := by positivity
      nlinarith
    nlinarith
  by_contra hle
  push Not at hle
  have : (r * m) ^ 2 ≤ (9 * h) ^ 2 := Nat.pow_le_pow_left hle 2
  omega

/-- Exponent triangle `ℰ` of eq. (8) for integers `r, h, m > 0` with `r ≥ 10` and `3h ≤ m√r`:
`(h, 0)` together with `(h - e, ℓ)` for `1 ≤ e ≤ h` and `(r*m - 9*h)*e ≤ h*ℓ < r*m*e`. -/
@[expose] def expTriangle (r h m : ℕ) : Finset (ℕ × ℕ) :=
  insert (h, 0)
    ((Finset.Icc 1 h).biUnion fun e =>
      ((Finset.Ico 0 (r * m)).filter fun ℓ =>
        (r * m - 9 * h) * e ≤ h * ℓ ∧ h * ℓ < r * m * e).map
        ⟨fun ℓ => (h - e, ℓ), fun _ _ hEq => (Prod.mk.inj hEq).2⟩)

theorem mem_expTriangle {r h m : ℕ} {p : ℕ × ℕ} :
    p ∈ expTriangle r h m ↔
      p = (h, 0) ∨
        (∃ e, 1 ≤ e ∧ e ≤ h ∧ p.1 = h - e ∧
          (r * m - 9 * h) * e ≤ h * p.2 ∧ h * p.2 < r * m * e) := by
  simp only [expTriangle, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc,
    Finset.mem_map, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro (rfl | ⟨e, ⟨he1, he2⟩, ℓ, ⟨_, hlo, hhi⟩, hEq⟩)
    · exact Or.inl rfl
    · right
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact ⟨e, he1, he2, h1.symm, h2 ▸ hlo, h2 ▸ hhi⟩
  · rintro (rfl | ⟨e, he1, he2, hp1, hlo, hhi⟩)
    · exact Or.inl rfl
    · right
      have hℓlt : p.2 < r * m := by
        have h1 : h * p.2 < h * (r * m) := by
          calc
            h * p.2 < r * m * e := hhi
            _ ≤ r * m * h := Nat.mul_le_mul_left _ he2
            _ = h * (r * m) := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_left h1
      refine ⟨e, ⟨he1, he2⟩, p.2, ⟨⟨Nat.zero_le _, hℓlt⟩, hlo, hhi⟩, ?_⟩
      exact Prod.ext hp1.symm rfl

/-- Helper: number of integers `ℓ` satisfying `a ≤ h * ℓ < a + k * h` is `k`. -/
theorem card_filter_mul_Ico {h a k : ℕ} (hh : 0 < h) :
    ((Finset.Ico 0 (a + k * h + 1)).filter fun ℓ => a ≤ h * ℓ ∧ h * ℓ < a + k * h).card = k := by
  have hlo : ∀ ℓ, a ≤ h * ℓ ↔ (a + h - 1) / h ≤ ℓ := by
    intro ℓ
    constructor
    · intro h1
      rw [Nat.div_le_iff_le_mul_add_pred hh]
      omega
    · intro h1
      have h2 := Nat.mul_le_mul_left h h1
      have h3 := Nat.div_add_mod (a + h - 1) h
      have h4 := Nat.mod_lt (a + h - 1) hh
      omega
  have hhi : ∀ ℓ, h * ℓ < a + k * h ↔ ℓ < (a + h - 1) / h + k := by
    intro ℓ
    have hdiv : (a + k * h + h - 1) / h = (a + h - 1) / h + k := by
      have : a + k * h + h - 1 = (a + h - 1) + k * h := by omega
      rw [this, Nat.add_mul_div_right _ _ hh]
    rw [← hdiv]
    constructor
    · intro h1
      by_contra hge
      push Not at hge
      have h3 := Nat.mul_le_mul_left h hge
      have h4 := Nat.div_add_mod (a + k * h + h - 1) h
      have h5 := Nat.mod_lt (a + k * h + h - 1) hh
      omega
    · intro h1
      have h2 : ℓ + 1 ≤ (a + k * h + h - 1) / h := h1
      have h3 := Nat.mul_le_mul_left h h2
      have h4 := Nat.div_add_mod (a + k * h + h - 1) h
      have h5 := Nat.mod_lt (a + k * h + h - 1) hh
      have hmul : h * (ℓ + 1) = h * ℓ + h := by ring
      omega
  have heq : (Finset.Ico 0 (a + k * h + 1)).filter (fun ℓ => a ≤ h * ℓ ∧ h * ℓ < a + k * h) =
      Finset.Ico ((a + h - 1) / h) ((a + h - 1) / h + k) := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_Ico, hlo, hhi]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨Nat.zero_le _, ?_⟩, h1, h2⟩
      have h3 : h * ℓ < a + k * h := (hhi ℓ).mpr h2
      have h4 : ℓ ≤ h * ℓ := Nat.le_mul_of_pos_left ℓ hh
      omega
  rw [heq, Nat.card_Ico]
  omega

/-- **Equation (9)**: `|ℰ| = (3h + 2).choose 2`. -/
theorem card_expTriangle {r h m : ℕ} (hh : 0 < h) (hrm : 9 * h ≤ r * m) :
    (expTriangle r h m).card = (3 * h + 2).choose 2 := by
  let row (e : ℕ) : Finset (ℕ × ℕ) :=
    ((Finset.Ico 0 (r * m)).filter fun ℓ =>
      (r * m - 9 * h) * e ≤ h * ℓ ∧ h * ℓ < r * m * e).map
      ⟨fun ℓ => (h - e, ℓ), fun _ _ hEq => (Prod.mk.inj hEq).2⟩
  have hnotmem : (h, 0) ∉ (Finset.Icc 1 h).biUnion row := by
    simp only [Finset.mem_biUnion, Finset.mem_Icc, row, Finset.mem_map, Finset.mem_filter,
      Finset.mem_Ico, not_exists, not_and]
    intro e he ℓ _ hEq
    have h1 := (Prod.mk.inj hEq).1
    omega
  change (insert (h, 0) ((Finset.Icc 1 h).biUnion row)).card = _
  rw [Finset.card_insert_of_notMem hnotmem]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 h : Set ℕ) row := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [row, Finset.mem_map, Finset.mem_filter, Finset.mem_Ico] at hp₁ hp₂
    rcases hp₁ with ⟨ℓ₁, _, hEq₁⟩
    rcases hp₂ with ⟨ℓ₂, _, hEq₂⟩
    have h1 : h - e₁ = h - e₂ := (Prod.mk.inj (hEq₁.trans hEq₂.symm)).1
    simp only [Finset.mem_coe, Finset.mem_Icc] at he₁ he₂
    omega
  rw [Finset.card_biUnion hdisj]
  have hrow : ∀ e ∈ Finset.Icc 1 h, (row e).card = 9 * e := by
    intro e he
    simp only [row, Finset.card_map]
    simp only [Finset.mem_Icc] at he
    have ha : (r * m - 9 * h) * e + (9 * e) * h = r * m * e := by
      have : (r * m - 9 * h) * e + 9 * h * e = r * m * e := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hrm]
      linarith
    have hsub : (Finset.Ico 0 (r * m)).filter
        (fun ℓ => (r * m - 9 * h) * e ≤ h * ℓ ∧ h * ℓ < r * m * e) =
        (Finset.Ico 0 ((r * m - 9 * h) * e + (9 * e) * h + 1)).filter
          (fun ℓ => (r * m - 9 * h) * e ≤ h * ℓ ∧ h * ℓ < (r * m - 9 * h) * e + (9 * e) * h) := by
      ext ℓ
      simp only [Finset.mem_filter, Finset.mem_Ico, ha]
      constructor
      · rintro ⟨⟨_, h1⟩, h2, h3⟩
        refine ⟨⟨Nat.zero_le _, ?_⟩, h2, h3⟩
        have : r * m ≤ r * m * e := Nat.le_mul_of_pos_right _ he.1
        omega
      · rintro ⟨_, h2, h3⟩
        refine ⟨⟨Nat.zero_le _, ?_⟩, h2, h3⟩
        have hlt : h * ℓ < h * (r * m) := by
          calc
            h * ℓ < r * m * e := h3
            _ ≤ r * m * h := Nat.mul_le_mul_left _ he.2
            _ = h * (r * m) := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_left hlt
    rw [hsub]
    exact card_filter_mul_Ico hh
  rw [Finset.sum_congr rfl hrow]
  have hsum : ∑ e ∈ Finset.Icc 1 h, 9 * e = 9 * (h * (h + 1) / 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∑ i ∈ Finset.range (h + 1), i = ∑ i ∈ Finset.Icc 1 h, i := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => ?_) (fun _ _ _ _ hEq => by omega)
        (fun b hb => ⟨b - 1, ?_, ?_⟩) (fun _ _ => rfl)
      · simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · simp only [Finset.mem_range, Finset.mem_Icc] at hb ⊢; omega
      · simp only [Finset.mem_Icc] at hb; omega
    rw [← h1]
    simpa [Nat.mul_comm] using Finset.sum_range_id (h + 1)
  rw [hsum, Nat.choose_two_right]
  have heven : 2 ∣ h * (h + 1) := (Nat.even_mul_succ_self h).two_dvd
  have hmul2 : 2 * (1 + 9 * (h * (h + 1) / 2)) = (3 * h + 2) * (3 * h + 2 - 1) := by
    have h2 : 2 * (h * (h + 1) / 2) = h * (h + 1) := Nat.mul_div_cancel' heven
    have hsub1 : 3 * h + 2 - 1 = 3 * h + 1 := by omega
    rw [hsub1]
    nlinarith
  have heven2 : 2 ∣ (3 * h + 2) * (3 * h + 2 - 1) := by
    rw [← hmul2]; exact dvd_mul_right 2 _
  have hmul2' : 2 * ((3 * h + 2) * (3 * h + 2 - 1) / 2) = (3 * h + 2) * (3 * h + 2 - 1) :=
    Nat.mul_div_cancel' heven2
  omega

/-- Vertical slice `J_ℓ = {j | (j, ℓ) ∈ ℰ}`. -/
@[expose] def vertSlice (r h m ℓ : ℕ) : Finset ℕ :=
  (Finset.range (h + 1)).filter fun j => (j, ℓ) ∈ expTriangle r h m

/-- **Proposition 2.4(i), part 1**: Every vertical slice `J_ℓ` is a set of consecutive integers. -/
theorem vertSlice_is_interval {r h m ℓ : ℕ} (hrm : 9 * h < r * m)
    {j₁ j₂ j : ℕ} (hj₁ : j₁ ∈ vertSlice r h m ℓ) (hj₂ : j₂ ∈ vertSlice r h m ℓ)
    (h1 : j₁ ≤ j) (h2 : j ≤ j₂) : j ∈ vertSlice r h m ℓ := by
  simp only [vertSlice, Finset.mem_filter, Finset.mem_range, mem_expTriangle] at hj₁ hj₂ ⊢
  refine ⟨by omega, ?_⟩
  rcases hj₁.2 with hEq₁ | ⟨e₁, he₁1, he₁2, hj₁e, hlo₁, hhi₁⟩
  · rcases Prod.mk.inj hEq₁ with ⟨hj1_eq, hℓ_eq⟩
    have hj_eq : j = h := by omega
    exact Or.inl (Prod.ext hj_eq hℓ_eq)
  · rcases hj₂.2 with hEq₂ | ⟨e₂, he₂1, he₂2, hj₂e, hlo₂, hhi₂⟩
    · rcases Prod.mk.inj hEq₂ with ⟨_, hℓ0⟩
      rw [hℓ0, mul_zero] at hlo₁
      have : 0 < (r * m - 9 * h) * e₁ := Nat.mul_pos (by omega) he₁1
      omega
    · right
      refine ⟨h - j, by omega, by omega, by omega, ?_, ?_⟩
      · have hle : h - j ≤ e₁ := by omega
        calc
          (r * m - 9 * h) * (h - j) ≤ (r * m - 9 * h) * e₁ := Nat.mul_le_mul_left _ hle
          _ ≤ h * ℓ := hlo₁
      · have hge : e₂ ≤ h - j := by omega
        calc
          h * ℓ < r * m * e₂ := hhi₂
          _ ≤ r * m * (h - j) := Nat.mul_le_mul_left _ hge

/-- **Proposition 2.4(i), part 2**: Under `r ≥ 10` and `9 * h^2 ≤ r * m^2`,
`n_ℓ = |J_ℓ| ≤ m` and for every `a < m`, all `ℓ` with `n_ℓ > a` lie in an interval
whose max minus min is strictly less than `r * (m - a)`. -/
theorem vertSlice_card_le_and_block {r h m : ℕ}
    (hr : 10 ≤ r) (hh : 0 < h) (hm : 0 < m) (hdeg : 9 * h ^ 2 ≤ r * m ^ 2) :
    (∀ ℓ, (vertSlice r h m ℓ).card ≤ m) ∧
    (∀ a < m, ∀ ℓ₁ ℓ₂, a < (vertSlice r h m ℓ₁).card → a < (vertSlice r h m ℓ₂).card →
      ℓ₁ ≤ ℓ₂ → ℓ₂ - ℓ₁ < r * (m - a)) := by
  have hrm_gt : 9 * h < r * m := nine_mul_lt_of_deg_bound hr hh hm hdeg
  have hrm : 9 * h ≤ r * m := le_of_lt hrm_gt
  have hbounds : ∀ a ≥ 1, ∀ ℓ, a < (vertSlice r h m ℓ).card →
      r * m * (r * m - 9 * h) * a < 9 * h ^ 2 * ℓ ∧ h * ℓ < r * m * (h - a) := by
    intro a ha ℓ hcard
    have hne : (vertSlice r h m ℓ).Nonempty := Finset.card_pos.mp (by omega)
    let jmin := (vertSlice r h m ℓ).min' hne
    let jmax := (vertSlice r h m ℓ).max' hne
    have hjmin_mem : jmin ∈ vertSlice r h m ℓ := Finset.min'_mem _ hne
    have hjmax_mem : jmax ∈ vertSlice r h m ℓ := Finset.max'_mem _ hne
    have hsub : vertSlice r h m ℓ ⊆ Finset.Icc jmin jmax := fun j hj =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ j hj, Finset.le_max' _ j hj⟩
    have hgap : a ≤ jmax - jmin := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    simp only [vertSlice, Finset.mem_filter, Finset.mem_range, mem_expTriangle]
      at hjmin_mem hjmax_mem
    have hℓpos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      have hsub0 : vertSlice r h m 0 ⊆ {h} := by
        intro j hj
        simp only [vertSlice, Finset.mem_filter, Finset.mem_range, mem_expTriangle,
          Finset.mem_singleton] at hj ⊢
        rcases hj.2 with hEq | ⟨e, he1, _, _, hlo, _⟩
        · exact (Prod.mk.inj hEq).1
        · have : 0 < (r * m - 9 * h) * e := Nat.mul_pos (by omega) he1
          omega
      have hc0 := Finset.card_le_card hsub0
      simp only [Finset.card_singleton] at hc0
      omega
    rcases hjmin_mem.2 with hEq | ⟨e₁, he₁1, he₁2, hjm1, hlo₁, _⟩
    · have := (Prod.mk.inj hEq).2; omega
    rcases hjmax_mem.2 with hEq | ⟨e₂, he₂1, he₂2, hjm2, _, hhi₂⟩
    · have := (Prod.mk.inj hEq).2; omega
    have hegap : a ≤ e₁ - e₂ := by omega
    have hupper : h * ℓ < r * m * (h - a) := by
      have he2_le : e₂ ≤ h - a := by omega
      calc
        h * ℓ < r * m * e₂ := hhi₂
        _ ≤ r * m * (h - a) := Nat.mul_le_mul_left _ he2_le
    have hlower : r * m * (r * m - 9 * h) * a < 9 * h ^ 2 * ℓ := by
      have h1 : (r * m - 9 * h) * (e₂ + a) ≤ h * ℓ := by
        calc
          (r * m - 9 * h) * (e₂ + a) ≤ (r * m - 9 * h) * e₁ := Nat.mul_le_mul_left _ (by omega)
          _ ≤ h * ℓ := hlo₁
      have h2 : (r * m - 9 * h) * (h * ℓ) < (r * m - 9 * h) * (r * m * e₂) :=
        Nat.mul_lt_mul_of_pos_left hhi₂ (by omega)
      have h1' : r * m * ((r * m - 9 * h) * (e₂ + a)) ≤ r * m * (h * ℓ) :=
        Nat.mul_le_mul_left _ h1
      have hcast : ((r * m - 9 * h : ℕ) : ℤ) = (r * m : ℤ) - 9 * h := by
        rw [Nat.cast_sub hrm]; push_cast; rfl
      have h1z : (r * m : ℤ) * (((r * m : ℤ) - 9 * h) * (e₂ + a)) ≤ (r * m : ℤ) * (h * ℓ) := by
        rw [← hcast]; exact_mod_cast h1'
      have h2z : ((r * m : ℤ) - 9 * h) * (h * ℓ) < ((r * m : ℤ) - 9 * h) * (r * m * e₂) := by
        rw [← hcast]; exact_mod_cast h2
      have hresz : (r * m : ℤ) * ((r * m : ℤ) - 9 * h) * a < 9 * (h : ℤ) ^ 2 * ℓ := by
        nlinarith
      rw [← hcast] at hresz
      exact_mod_cast hresz
    exact ⟨hlower, hupper⟩
  refine ⟨?_, ?_⟩
  · intro ℓ
    by_contra hgt
    push Not at hgt
    obtain ⟨hlo, hhi⟩ := hbounds m hm ℓ hgt
    have h1 : 9 * h ^ 2 * ℓ < 9 * h * (r * m * (h - m)) := by
      have : 9 * h ^ 2 * ℓ = 9 * h * (h * ℓ) := by ring
      rw [this]
      exact Nat.mul_lt_mul_of_pos_left hhi (by positivity)
    have h2 : r * m * (r * m - 9 * h) * m < 9 * h * (r * m * (h - m)) := lt_trans hlo h1
    have hle_hm : m ≤ h := by
      by_contra hmh
      have : h - m = 0 := by omega
      rw [this, mul_zero, mul_zero] at h2
      omega
    have hcast : ((r * m - 9 * h : ℕ) : ℤ) = (r * m : ℤ) - 9 * h := by
      rw [Nat.cast_sub hrm]; push_cast; rfl
    have hcast2 : ((h - m : ℕ) : ℤ) = (h : ℤ) - m := Nat.cast_sub hle_hm
    have h2z : ((r * m : ℤ) * ((r * m : ℤ) - 9 * h) * m) <
        9 * h * (r * m * ((h : ℤ) - m)) := by
      rw [← hcast, ← hcast2]
      exact_mod_cast h2
    have hdegz : (9 * (h : ℤ) ^ 2) ≤ (r : ℤ) * (m : ℤ) ^ 2 := by exact_mod_cast hdeg
    nlinarith
  · intro a ha ℓ₁ ℓ₂ h1 h2 hle
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Nat.sub_zero]
      have hne2 : (vertSlice r h m ℓ₂).Nonempty := Finset.card_pos.mp h2
      obtain ⟨j, hj⟩ := hne2
      simp only [vertSlice, Finset.mem_filter, Finset.mem_range, mem_expTriangle] at hj
      rcases hj.2 with hEq | ⟨e, _, he2, _, _, hhi⟩
      · have : ℓ₂ = 0 := (Prod.mk.inj hEq).2
        have : 0 < r * m := by nlinarith
        omega
      · have hlt : h * ℓ₂ < h * (r * m) := by
          calc
            h * ℓ₂ < r * m * e := hhi
            _ ≤ r * m * h := Nat.mul_le_mul_left _ he2
            _ = h * (r * m) := Nat.mul_comm _ _
        have : ℓ₂ < r * m := Nat.lt_of_mul_lt_mul_left hlt
        omega
    · have ha1 : 1 ≤ a := by omega
      obtain ⟨hlo₁, _⟩ := hbounds a ha1 ℓ₁ h1
      obtain ⟨_, hhi₂⟩ := hbounds a ha1 ℓ₂ h2
      have hhi₂' : 9 * h ^ 2 * ℓ₂ < 9 * h * (r * m * (h - a)) := by
        have : 9 * h ^ 2 * ℓ₂ = 9 * h * (h * ℓ₂) := by ring
        rw [this]
        exact Nat.mul_lt_mul_of_pos_left hhi₂ (by positivity)
      have ha_le_h : a ≤ h := by
        by_contra hah
        have : h - a = 0 := by omega
        rw [this, mul_zero] at hhi₂
        omega
      have hcast1 : ((r * m - 9 * h : ℕ) : ℤ) = (r * m : ℤ) - 9 * h := by
        rw [Nat.cast_sub hrm]; push_cast; rfl
      have hcast2 : ((h - a : ℕ) : ℤ) = (h : ℤ) - a := Nat.cast_sub ha_le_h
      have hcast3 : ((m - a : ℕ) : ℤ) = (m : ℤ) - a := Nat.cast_sub (le_of_lt ha)
      have hcast4 : ((ℓ₂ - ℓ₁ : ℕ) : ℤ) = (ℓ₂ : ℤ) - ℓ₁ := Nat.cast_sub hle
      have hloz : (r * m : ℤ) * ((r * m : ℤ) - 9 * h) * a < 9 * h ^ 2 * ℓ₁ := by
        rw [← hcast1]; exact_mod_cast hlo₁
      have hhiz : 9 * (h : ℤ) ^ 2 * ℓ₂ < 9 * h * (r * m * ((h : ℤ) - a)) := by
        rw [← hcast2]; exact_mod_cast hhi₂'
      have hdegz : 9 * (h : ℤ) ^ 2 ≤ (r : ℤ) * (m : ℤ) ^ 2 := by exact_mod_cast hdeg
      have hrm_sq : 9 * (h : ℤ) ^ 2 * (r : ℤ) * (a : ℤ) ≤ (r * m : ℤ) ^ 2 * a := by
        have h1 : 9 * (h : ℤ) ^ 2 * r ≤ (r * m : ℤ) ^ 2 := by
          have : (r * m : ℤ) ^ 2 = r * (r * m ^ 2) := by ring
          rw [this]
          rw [mul_comm (9 * (h : ℤ) ^ 2)]
          exact mul_le_mul_of_nonneg_left hdegz (Int.natCast_nonneg _)
        have : 9 * (h : ℤ) ^ 2 * r * a = (9 * (h : ℤ) ^ 2 * r) * a := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg _)
      have hdiffz : 9 * (h : ℤ) ^ 2 * ((ℓ₂ : ℤ) - ℓ₁) <
          9 * (h : ℤ) ^ 2 * (r * ((m : ℤ) - a)) := by
        have hstep1 : 9 * (h : ℤ) ^ 2 * (ℓ₂ - ℓ₁) <
            9 * h * (r * m * (h - a)) - (r * m) * ((r * m) - 9 * h) * a := by linarith
        have hstep2 : 9 * (h : ℤ) * (r * m * (h - a)) - (r * m) * ((r * m) - 9 * h) * a =
            9 * h ^ 2 * r * m - (r * m) ^ 2 * a := by ring
        have hstep3 : 9 * (h : ℤ) ^ 2 * r * m - (r * m) ^ 2 * a ≤
            9 * h ^ 2 * (r * (m - a)) := by linarith
        linarith
      have hpos9 : (0 : ℤ) ≤ 9 * (h : ℤ) ^ 2 := by nlinarith
      have hfinalz : (ℓ₂ : ℤ) - ℓ₁ < r * ((m : ℤ) - a) :=
        lt_of_mul_lt_mul_left hdiffz hpos9
      rw [← hcast4, ← hcast3] at hfinalz
      exact_mod_cast hfinalz

end ExponentTriangle

/-! ### Proposition 2.2 and Proposition 2.4(ii): Collinear univariate division -/

section CollinearDivision

open scoped Polynomial

variable {L : Type*} [Field L]

/-- **Proposition 2.2** (univariate divisibility at a single node `λ`):
If `f ∈ L[u]` satisfies `(f(λ + ξ)).coeff k = 0` for all `k < d`, then `(u - λ)^d ∣ f`. -/
theorem dvd_pow_of_translate_coeff_eq_zero (lam : L) (f : L[X]) :
    ∀ d : ℕ, (∀ k < d, (f.comp (Polynomial.X + Polynomial.C lam)).coeff k = 0) →
      (Polynomial.X - Polynomial.C lam) ^ d ∣ f
  | 0, _ => by simp
  | d + 1, h => by
    have h0 : f.eval lam = 0 := by
      have h0' := h 0 (Nat.succ_pos d)
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at h0'
      exact h0'
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    rw [pow_succ']
    apply mul_dvd_mul_left
    apply dvd_pow_of_translate_coeff_eq_zero lam q d
    intro k hk
    have hk' := h (k + 1) (Nat.succ_lt_succ hk)
    rw [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
      add_sub_cancel_right, Polynomial.coeff_X_mul] at hk'
    exact hk'

/-- **Proposition 2.2** across `r` pairwise distinct nodes `λ_1, ..., λ_r`:
`P(u)^d ∣ f` where `P(u) = ∏_i (u - λ_i)`. -/
theorem prod_sub_C_pow_dvd {r : ℕ} (lam : Fin r → L) (hinj : Function.Injective lam)
    (f : L[X]) (d : ℕ)
    (h : ∀ i : Fin r, ∀ k < d, (f.comp (Polynomial.X + Polynomial.C (lam i))).coeff k = 0) :
    (∏ i : Fin r, (Polynomial.X - Polynomial.C (lam i))) ^ d ∣ f := by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.pow
    have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (fun hEq => hij (hinj hEq))
    refine ⟨Polynomial.C (-(lam i - lam j)⁻¹), Polynomial.C ((lam i - lam j)⁻¹), ?_⟩
    have : Polynomial.C (-(lam i - lam j)⁻¹) * (Polynomial.X - Polynomial.C (lam i)) +
        Polynomial.C ((lam i - lam j)⁻¹) * (Polynomial.X - Polynomial.C (lam j)) =
        Polynomial.C ((lam i - lam j)⁻¹ * (lam i - lam j)) := by
      simp only [map_neg, map_sub, map_mul]
      ring
    rw [this, inv_mul_cancel₀ hne, map_one]
  · intro i _
    exact dvd_pow_of_translate_coeff_eq_zero (lam i) f d (h i)

/-- **Proposition 2.2** (iff form of collinear divisibility):
For pairwise distinct nodes `λ_1, ..., λ_r ∈ L` and `f ∈ L[u]`, all translated Taylor
coefficients `(f(λ_i + ξ)).coeff k` with `k < d` vanish for every `i` if and only if
`P(u)^d ∣ f`, where `P(u) = ∏_i (u - λ_i)`. -/
theorem prop2_2_i_collinear_div {r : ℕ} (lam : Fin r → L) (hinj : Function.Injective lam)
    (f : L[X]) (d : ℕ) :
    (∀ i : Fin r, ∀ k < d, (f.comp (Polynomial.X + Polynomial.C (lam i))).coeff k = 0) ↔
    (∏ i : Fin r, (Polynomial.X - Polynomial.C (lam i))) ^ d ∣ f := by
  constructor
  · exact prod_sub_C_pow_dvd lam hinj f d
  · rintro ⟨q, rfl⟩ i k hk
    have hfac : (Polynomial.X - Polynomial.C (lam i)) ^ d ∣
        (∏ j : Fin r, (Polynomial.X - Polynomial.C (lam j))) ^ d :=
      pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) d
    rcases hfac with ⟨r_poly, hr_poly⟩
    rw [hr_poly, mul_assoc, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    rw [Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hk]

/-- Extract the coefficient `g_a(u) ∈ L[u]` of `y^a` in `g(u, 1 + y)` for any
bivariate polynomial `g ∈ L[u, v]`. -/
@[expose] noncomputable def shiftYCoeff (g : MvPolynomial (Fin 2) L) (a : ℕ) : L[X] :=
  ∑ α ∈ g.support,
    if a ≤ α 1 then
      Polynomial.C (g.coeff α * ((α 1).choose a : L)) * Polynomial.X ^ (α 0)
    else 0

/-- **Proposition 2.2** (bivariate form for arbitrary `g ∈ L[u, v]`):
Writing `g(u, 1 + y) = ∑_{a ≥ 0} g_a(u) y^a`, `g` has multiplicity at least `m` at
`(λ_i, 1)` for all `1 ≤ i ≤ r` if and only if `P(u)^{m - a} ∣ g_a(u)` for every `0 ≤ a < m`,
where `P(u) = ∏_{i=1}^r (u - λ_i)`. -/
theorem prop2_2_i_bivariate {r : ℕ} (lam : Fin r → L) (hinj : Function.Injective lam)
    (m : ℕ) (g : MvPolynomial (Fin 2) L) :
    (∀ i : Fin r, ∀ a b : ℕ, a + b < m →
      (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i),
          MvPolynomial.X (1 : Fin 2) + 1] g).coeff
        (Finsupp.single 0 b + Finsupp.single 1 a) = 0) ↔
    (∀ a : ℕ, a < m →
      (∏ i : Fin r, (Polynomial.X - Polynomial.C (lam i))) ^ (m - a) ∣ shiftYCoeff g a) := by
  have hcoeff : ∀ (i : Fin r) (a b : ℕ),
      (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i),
          MvPolynomial.X (1 : Fin 2) + 1] g).coeff
        (Finsupp.single 0 b + Finsupp.single 1 a) =
      ((shiftYCoeff g a).comp (Polynomial.X + Polynomial.C (lam i))).coeff b := by
    intro i a b
    conv_lhs => rw [g.as_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, shiftYCoeff, Polynomial.sum_comp]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    apply Finset.sum_congr rfl
    intro α _
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hpow0 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i)) ^ (α 0) =
        ∑ k ∈ Finset.range (α 0 + 1),
          MvPolynomial.C ((lam i) ^ (α 0 - k) * ((α 0).choose k : L)) *
            (MvPolynomial.X (0 : Fin 2)) ^ k := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, map_pow, map_natCast]
      ring
    have hpow1 : (MvPolynomial.X (1 : Fin 2) + (1 : MvPolynomial (Fin 2) L)) ^ (α 1) =
        ∑ j ∈ Finset.range (α 1 + 1),
          MvPolynomial.C (((α 1).choose j : L)) * (MvPolynomial.X (1 : Fin 2)) ^ j := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      rw [one_pow, mul_one, map_natCast]
      ring
    rw [hpow0, hpow1, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (α 0 + 1),
        (MvPolynomial.C (g.coeff α) *
          (MvPolynomial.C ((lam i) ^ (α 0 - k) * ((α 0).choose k : L)) *
            (MvPolynomial.X (0 : Fin 2)) ^ k *
            ∑ j ∈ Finset.range (α 1 + 1),
              MvPolynomial.C (((α 1).choose j : L)) * (MvPolynomial.X (1 : Fin 2)) ^ j)).coeff
          (Finsupp.single 0 b + Finsupp.single 1 a) =
        if k = b ∧ a ≤ α 1 then
          g.coeff α * ((α 1).choose a : L) * ((lam i) ^ (α 0 - b) * ((α 0).choose b : L))
        else 0 := by
      intro k _
      rw [Finset.mul_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
      by_cases ha : a ≤ α 1
      · rw [Finset.sum_eq_single a]
        · have hmon :
              MvPolynomial.C (g.coeff α) *
                (MvPolynomial.C ((lam i) ^ (α 0 - k) * ((α 0).choose k : L)) *
                  (MvPolynomial.X (0 : Fin 2)) ^ k *
                  (MvPolynomial.C (((α 1).choose a : L)) * (MvPolynomial.X (1 : Fin 2)) ^ a)) =
              MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 a)
                (g.coeff α * ((α 1).choose a : L) *
                  ((lam i) ^ (α 0 - k) * ((α 0).choose k : L))) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _)
              (fun _ _ _ => pow_add _ _ _)]
            simp only [Finsupp.prod_single_index, pow_zero]
            simp only [map_mul]; ring
          rw [hmon, MvPolynomial.coeff_monomial]
          by_cases hkb : k = b
          · subst hkb; simp [ha]
          · have hne : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 a ≠
                Finsupp.single 0 b + Finsupp.single 1 a := by
              intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h; simp [hkb] at this
            simp [hne, hkb]
        · intro j _ hja
          have hmon :
              MvPolynomial.C (g.coeff α) *
                (MvPolynomial.C ((lam i) ^ (α 0 - k) * ((α 0).choose k : L)) *
                  (MvPolynomial.X (0 : Fin 2)) ^ k *
                  (MvPolynomial.C (((α 1).choose j : L)) * (MvPolynomial.X (1 : Fin 2)) ^ j)) =
              MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 j)
                (g.coeff α * ((α 1).choose j : L) *
                  ((lam i) ^ (α 0 - k) * ((α 0).choose k : L))) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _)
              (fun _ _ _ => pow_add _ _ _)]
            simp only [Finsupp.prod_single_index, pow_zero]
            simp only [map_mul]; ring
          rw [hmon, MvPolynomial.coeff_monomial]
          have hne : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 j ≠
              Finsupp.single 0 b + Finsupp.single 1 a := by
            intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [hja] at this
          simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) hnot
      · simp only [ha, and_false, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j hj
        have hja : j ≠ a := by
          have := Finset.mem_range.mp hj; omega
        have hmon :
            MvPolynomial.C (g.coeff α) *
              (MvPolynomial.C ((lam i) ^ (α 0 - k) * ((α 0).choose k : L)) *
                (MvPolynomial.X (0 : Fin 2)) ^ k *
                (MvPolynomial.C (((α 1).choose j : L)) * (MvPolynomial.X (1 : Fin 2)) ^ j)) =
            MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 j)
              (g.coeff α * ((α 1).choose j : L) *
                ((lam i) ^ (α 0 - k) * ((α 0).choose k : L))) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _)
            (fun _ _ _ => pow_add _ _ _)]
          simp only [Finsupp.prod_single_index, pow_zero]
          simp only [map_mul]; ring
        rw [hmon, MvPolynomial.coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) k + Finsupp.single 1 j ≠
            Finsupp.single 0 b + Finsupp.single 1 a := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h; simp [hja] at this
        simp [hne]
    simp only [MvPolynomial.algebraMap_eq]
    rw [Finset.sum_congr rfl hterm]
    by_cases ha : a ≤ α 1
    · simp only [ha, and_true, ↓reduceIte, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coeff_C_mul]
      rw [add_pow, ← Polynomial.lcoeff_apply, map_sum, Finset.mul_sum]
      simp only [Polynomial.lcoeff_apply]
      apply Finset.sum_congr rfl
      intro k _
      have hpoly : (Polynomial.X : L[X]) ^ k * Polynomial.C (lam i) ^ (α 0 - k) *
          ((α 0).choose k : L[X]) =
          Polynomial.C ((lam i) ^ (α 0 - k) * ((α 0).choose k : L)) * Polynomial.X ^ k := by
        rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, map_mul]; ring
      rw [hpoly, Polynomial.coeff_C_mul_X_pow]
      by_cases hkb : k = b
      · subst hkb; simp
      · simp [hkb, Ne.symm hkb]
    · simp [ha]
  constructor
  · intro h a ha
    refine (prop2_2_i_collinear_div lam hinj (shiftYCoeff g a) (m - a)).mp ?_
    intro i b hb
    rw [← hcoeff i a b]
    exact h i a b (by omega)
  · intro h i a b hab
    rw [hcoeff i a b]
    exact (prop2_2_i_collinear_div lam hinj (shiftYCoeff g a) (m - a)).mpr
      (h a (by omega)) i b (by omega)

/-- **Proposition 2.4(ii)**:
For `r ≥ 10`, `3h ≤ m√r`, and `r` distinct nonzero nodes `λ_1, ..., λ_r ∈ L×`,
no nonzero linear combination `g(u, v) = ∑_{(j, ℓ) ∈ ℰ} c_{j,ℓ} u^ℓ v^j` in `L[u, v]`
has multiplicity `≥ m` at all `r` collinear points `(λ_i, 1)`. -/
theorem prop2_3_ii {r h m : ℕ} (hr : 10 ≤ r) (hh : 0 < h) (hm : 0 < m)
    (hdeg : 9 * h ^ 2 ≤ r * m ^ 2)
    (lam : Fin r → L) (hinj : Function.Injective lam) (hne0 : ∀ i, lam i ≠ 0)
    (c : ℕ × ℕ → L)
    (hvan : ∀ i : Fin r, ∀ a b : ℕ, a + b < m →
      (MvPolynomial.aeval
        ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i), MvPolynomial.X (1 : Fin 2) + 1]
        (∑ p ∈ expTriangle r h m,
          MvPolynomial.C (c p) * (MvPolynomial.X (0 : Fin 2)) ^ p.2 *
            (MvPolynomial.X (1 : Fin 2)) ^ p.1)).coeff
        (Finsupp.single 0 b + Finsupp.single 1 a) = 0) :
    ∀ p ∈ expTriangle r h m, c p = 0 := by
  classical
  have hrm_gt : 9 * h < r * m := nine_mul_lt_of_deg_bound hr hh hm hdeg
  obtain ⟨hcard_le, hblock⟩ := vertSlice_card_le_and_block hr hh hm hdeg
  by_contra hne
  push Not at hne
  let fPoly (ℓ : ℕ) : L[X] :=
    ∑ j ∈ vertSlice r h m ℓ, Polynomial.C (c (j, ℓ)) * Polynomial.X ^ j
  let fShift (ℓ : ℕ) : L[X] := (fPoly ℓ).comp (Polynomial.X + 1)
  have hex_nz : ∃ ℓ, fPoly ℓ ≠ 0 := by
    rcases hne with ⟨⟨j₀, ℓ₀⟩, hp₀, hc₀⟩
    refine ⟨ℓ₀, ?_⟩
    intro h0
    have hj₀ : j₀ ∈ vertSlice r h m ℓ₀ := by
      simp only [vertSlice, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hp₀⟩
      rw [mem_expTriangle] at hp₀
      rcases hp₀ with hEq | ⟨e, _, _, hj, _, _⟩
      · have := (Prod.mk.inj hEq).1; omega
      · omega
    have hcoeff : (fPoly ℓ₀).coeff j₀ = c (j₀, ℓ₀) := by
      change (Polynomial.lcoeff L j₀) (fPoly ℓ₀) = c (j₀, ℓ₀)
      rw [map_sum]
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hj₀]
    rw [h0, Polynomial.coeff_zero] at hcoeff
    exact hc₀ hcoeff.symm
  have hord_lt : ∀ ℓ, fPoly ℓ ≠ 0 → ∃ a < (vertSlice r h m ℓ).card, (fShift ℓ).coeff a ≠ 0 := by
    intro ℓ hfne
    have hne_s : (vertSlice r h m ℓ).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hfne (by simp [fPoly, hemp])
    let jmin := (vertSlice r h m ℓ).min' hne_s
    let jmax := (vertSlice r h m ℓ).max' hne_s
    have hsub : vertSlice r h m ℓ = Finset.Icc jmin jmax := by
      apply le_antisymm
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ j hj, Finset.le_max' _ j hj⟩
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact vertSlice_is_interval hrm_gt (Finset.min'_mem _ hne_s) (Finset.max'_mem _ hne_s)
          hj.1 hj.2
    let q : L[X] := ∑ j ∈ vertSlice r h m ℓ, Polynomial.C (c (j, ℓ)) * Polynomial.X ^ (j - jmin)
    have hfac : fPoly ℓ = Polynomial.X ^ jmin * q := by
      simp only [fPoly, q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle : jmin ≤ j := Finset.min'_le _ j hj
      rw [← mul_assoc, mul_comm (Polynomial.X ^ jmin), mul_assoc, ← pow_add,
        Nat.add_sub_of_le hle]
    have hqne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hfac; exact hfne hfac
    have hqdeg : q.natDegree < (vertSlice r h m ℓ).card := by
      have hcard_eq : (vertSlice r h m ℓ).card = jmax - jmin + 1 := by
        have hle_mm : jmin ≤ jmax := Finset.min'_le _ _ (Finset.max'_mem _ hne_s)
        rw [hsub, Nat.card_Icc]; omega
      have hle_deg : q.natDegree ≤ jmax - jmin := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hjle : j ≤ jmax := Finset.le_max' _ j hj
        calc
          (Polynomial.C (c (j, ℓ)) * Polynomial.X ^ (j - jmin)).natDegree
              ≤ (Polynomial.C (c (j, ℓ))).natDegree + (Polynomial.X ^ (j - jmin)).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 0 + (j - jmin) := by simp
          _ ≤ jmax - jmin := by omega
      omega
    have hqshift_ne : q.comp (Polynomial.X + 1) ≠ 0 := by
      intro h0
      have := congrArg (fun p : L[X] => p.comp (Polynomial.X - 1)) h0
      simp only [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
        Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X, Polynomial.zero_comp] at this
      exact hqne this
    have hqshift_deg : (q.comp (Polynomial.X + 1)).natDegree < (vertSlice r h m ℓ).card := by
      have hle : (q.comp (Polynomial.X + 1)).natDegree ≤
          q.natDegree * (Polynomial.X + 1 : L[X]).natDegree :=
        Polynomial.natDegree_comp_le
      have hdeg1 : (Polynomial.X + 1 : L[X]).natDegree ≤ 1 := by compute_degree!
      nlinarith
    have hex_q : ∃ k, (q.comp (Polynomial.X + 1)).coeff k ≠ 0 :=
      ⟨(q.comp (Polynomial.X + 1)).natDegree, Polynomial.leadingCoeff_ne_zero.mpr hqshift_ne⟩
    let a := Nat.find hex_q
    have ha_ne : (q.comp (Polynomial.X + 1)).coeff a ≠ 0 := Nat.find_spec hex_q
    have ha_min : ∀ k < a, (q.comp (Polynomial.X + 1)).coeff k = 0 := by
      intro k hk; by_contra hne; exact Nat.find_min hex_q hk hne
    have ha_le : a ≤ (q.comp (Polynomial.X + 1)).natDegree :=
      Polynomial.le_natDegree_of_ne_zero ha_ne
    refine ⟨a, lt_of_le_of_lt ha_le hqshift_deg, ?_⟩
    have hfshift : fShift ℓ = (Polynomial.X + 1) ^ jmin * q.comp (Polynomial.X + 1) := by
      simp only [fShift, hfac, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hfshift, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (0, a)]
    · have hc0 : ((Polynomial.X + 1 : L[X]) ^ jmin).coeff 0 = 1 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one, zero_add, one_pow]
      rw [hc0, one_mul]
      exact ha_ne
    · rintro ⟨i, k⟩ hik hne0a
      rw [Finset.mem_antidiagonal] at hik
      have hklt : k < a := by
        have : i ≠ 0 := fun hi0 => hne0a (Prod.ext hi0 (by omega))
        omega
      rw [ha_min k hklt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add a)) hnot
  have hex_a : ∃ a, ∃ ℓ, (fShift ℓ).coeff a ≠ 0 := by
    obtain ⟨ℓ, hℓ⟩ := hex_nz
    obtain ⟨a, _, ha⟩ := hord_lt ℓ hℓ
    exact ⟨a, ℓ, ha⟩
  let a := Nat.find hex_a
  have ha_spec : ∃ ℓ, (fShift ℓ).coeff a ≠ 0 := Nat.find_spec hex_a
  have ha_lt_m : a < m := by
    obtain ⟨ℓ, hℓ⟩ := hex_nz
    obtain ⟨a', ha'lt, ha'ne⟩ := hord_lt ℓ hℓ
    have hale : a ≤ a' := Nat.find_min' hex_a ⟨ℓ, ha'ne⟩
    have := hcard_le ℓ
    omega
  let H : L[X] := ∑ ℓ ∈ Finset.range (r * m), Polynomial.C ((fShift ℓ).coeff a) * Polynomial.X ^ ℓ
  have hℓ_props : ∀ ℓ, (fShift ℓ).coeff a ≠ 0 → ℓ < r * m ∧ a < (vertSlice r h m ℓ).card := by
    intro ℓ hℓne
    have hfne : fPoly ℓ ≠ 0 := by
      intro h0; simp [fShift, h0] at hℓne
    have hne_s : (vertSlice r h m ℓ).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hfne (by simp [fPoly, hemp])
    have hℓlt : ℓ < r * m := by
      obtain ⟨j, hj⟩ := hne_s
      simp only [vertSlice, Finset.mem_filter, Finset.mem_range, mem_expTriangle] at hj
      rcases hj.2 with hEq | ⟨e, _, he2, _, _, hhi⟩
      · have : ℓ = 0 := (Prod.mk.inj hEq).2
        have : 0 < r * m := by nlinarith
        omega
      · have : h * ℓ < h * (r * m) := by
          calc
            h * ℓ < r * m * e := hhi
            _ ≤ r * m * h := Nat.mul_le_mul_left _ he2
            _ = h * (r * m) := Nat.mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_left this
    refine ⟨hℓlt, ?_⟩
    obtain ⟨k, hklt, hkne⟩ := hord_lt ℓ hfne
    have hale : a ≤ k := Nat.find_min' hex_a ⟨ℓ, hkne⟩
    omega
  have hH_coeff : ∀ ℓ, H.coeff ℓ = (fShift ℓ).coeff a := by
    intro ℓ
    change (Polynomial.lcoeff L ℓ) H = (fShift ℓ).coeff a
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hlt
    · rfl
    · by_contra hne0'
      exact hlt (hℓ_props ℓ (Ne.symm hne0')).1
  have hH_ne : H ≠ 0 := by
    obtain ⟨ℓ, hℓne⟩ := ha_spec
    intro h0
    have := congrArg (fun p : L[X] => p.coeff ℓ) h0
    rw [hH_coeff, Polynomial.coeff_zero] at this
    exact hℓne this
  let suppH := H.support
  have hsuppH_ne : suppH.Nonempty := Polynomial.support_nonempty.mpr hH_ne
  let ℓ₀ := suppH.min' hsuppH_ne
  let ℓ₁ := suppH.max' hsuppH_ne
  have hℓ₀_ne : (fShift ℓ₀).coeff a ≠ 0 := by
    rw [← hH_coeff]; exact Polynomial.mem_support_iff.mp (Finset.min'_mem _ hsuppH_ne)
  have hℓ₁_ne : (fShift ℓ₁).coeff a ≠ 0 := by
    rw [← hH_coeff]; exact Polynomial.mem_support_iff.mp (Finset.max'_mem _ hsuppH_ne)
  have hℓ_le : ℓ₀ ≤ ℓ₁ := Finset.min'_le _ ℓ₁ (Finset.max'_mem _ hsuppH_ne)
  have hspan_lt : ℓ₁ - ℓ₀ < r * (m - a) :=
    hblock a ha_lt_m ℓ₀ ℓ₁ (hℓ_props ℓ₀ hℓ₀_ne).2 (hℓ_props ℓ₁ hℓ₁_ne).2 hℓ_le
  let Q : L[X] := ∑ ℓ ∈ suppH, Polynomial.C (H.coeff ℓ) * Polynomial.X ^ (ℓ - ℓ₀)
  have hHQ : H = Polynomial.X ^ ℓ₀ * Q := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow H]
    simp only [Q, suppH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hle : ℓ₀ ≤ ℓ := Finset.min'_le _ ℓ hℓ
    rw [← mul_assoc, mul_comm (Polynomial.X ^ ℓ₀), mul_assoc, ← pow_add,
      Nat.add_sub_of_le hle]
  have hQ_ne : Q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hHQ; exact hH_ne hHQ
  have hQ_deg : Q.natDegree ≤ ℓ₁ - ℓ₀ := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ℓ hℓ => ?_
    have hle : ℓ ≤ ℓ₁ := Finset.le_max' _ ℓ hℓ
    calc
      (Polynomial.C (H.coeff ℓ) * Polynomial.X ^ (ℓ - ℓ₀)).natDegree
          ≤ (Polynomial.C (H.coeff ℓ)).natDegree + (Polynomial.X ^ (ℓ - ℓ₀)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 0 + (ℓ - ℓ₀) := by simp
      _ ≤ ℓ₁ - ℓ₀ := by omega
  have hH_van : ∀ i : Fin r, ∀ b < m - a,
      (H.comp (Polynomial.X + Polynomial.C (lam i))).coeff b = 0 := by
    intro i b hb
    have hab : a + b < m := by omega
    have hv := hvan i a b hab
    have hcoeff_eq :
        (MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i), MvPolynomial.X (1 : Fin 2) + 1]
          (∑ p ∈ expTriangle r h m,
            MvPolynomial.C (c p) * (MvPolynomial.X (0 : Fin 2)) ^ p.2 *
              (MvPolynomial.X (1 : Fin 2)) ^ p.1)).coeff
          (Finsupp.single 0 b + Finsupp.single 1 a) =
        (H.comp (Polynomial.X + Polynomial.C (lam i))).coeff b := by
      have hpart : expTriangle r h m =
          (Finset.range (r * m)).biUnion fun ℓ =>
            (vertSlice r h m ℓ).map ⟨fun j => (j, ℓ), fun _ _ hEq => (Prod.mk.inj hEq).1⟩ := by
        ext ⟨j, ℓ⟩
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, vertSlice,
          Finset.mem_filter]
        constructor
        · intro hp
          have hbounds_p : j < h + 1 ∧ ℓ < r * m := by
            rw [mem_expTriangle] at hp
            rcases hp with hEq | ⟨e, _, he2, hj, _, hhi⟩
            · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
              exact ⟨Nat.lt_succ_self _, by nlinarith⟩
            · have hlt : h * ℓ < h * (r * m) := by
                calc
                  h * ℓ < r * m * e := hhi
                  _ ≤ r * m * h := Nat.mul_le_mul_left _ he2
                  _ = h * (r * m) := Nat.mul_comm _ _
              exact ⟨by omega, Nat.lt_of_mul_lt_mul_left hlt⟩
          exact ⟨ℓ, hbounds_p.2, j, ⟨hbounds_p.1, hp⟩, rfl⟩
        · rintro ⟨ℓ', _, j', ⟨_, hp'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact hp'
      have hdisj : Set.PairwiseDisjoint (Finset.range (r * m) : Set ℕ) fun ℓ =>
          (vertSlice r h m ℓ).map ⟨fun j => (j, ℓ), fun _ _ hEq => (Prod.mk.inj hEq).1⟩ := by
        intro ℓ₁ _ ℓ₂ _ hne'
        rw [Function.onFun, Finset.disjoint_left]
        simp only [Finset.mem_map, forall_exists_index, and_imp, not_exists]
        intro p j₁ _ h1 j₂ h2
        exact hne' (Prod.mk.inj (h1.trans h2.2.symm)).2
      have hsep : ∀ (p q : L[X]),
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) p *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) q).coeff
            (Finsupp.single 0 b + Finsupp.single 1 a) = p.coeff b * q.coeff a := by
        intro p q
        have hmon : ∀ (c₁ c₂ : L) (k₁ k₂ : ℕ),
            (algebraMap L (MvPolynomial (Fin 2) L) c₁ * MvPolynomial.X 0 ^ k₁ *
              (algebraMap L (MvPolynomial (Fin 2) L) c₂ * MvPolynomial.X 1 ^ k₂)).coeff
              (Finsupp.single 0 b + Finsupp.single 1 a) =
            if k₁ = b ∧ k₂ = a then c₁ * c₂ else 0 := by
          intro c₁ c₂ k₁ k₂
          have hterm :
              algebraMap L (MvPolynomial (Fin 2) L) c₁ * MvPolynomial.X (0 : Fin 2) ^ k₁ *
                (algebraMap L (MvPolynomial (Fin 2) L) c₂ * MvPolynomial.X (1 : Fin 2) ^ k₂) =
              MvPolynomial.monomial (Finsupp.single 0 k₁ + Finsupp.single 1 k₂) (c₁ * c₂) := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
              Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
              MvPolynomial.algebraMap_eq, map_mul]
            ring
          rw [hterm, MvPolynomial.coeff_monomial]
          by_cases hEq : k₁ = b ∧ k₂ = a
          · rcases hEq with ⟨rfl, rfl⟩; simp
          · rw [ite_eq_right_iff.mpr, ite_eq_right_iff.mpr (fun h => absurd h hEq)]
            intro hF
            exfalso
            apply hEq
            exact ⟨by simpa using DFunLike.congr_fun hF 0, by simpa using DFunLike.congr_fun hF 1⟩
        conv_lhs =>
          rw [Polynomial.as_sum_range_C_mul_X_pow p, Polynomial.as_sum_range_C_mul_X_pow q]
        simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum, hmon]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro k _ hkb; simp [hkb]
          · intro hnot
            have hlt : p.natDegree < b := by simpa [Finset.mem_range] using hnot
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
        · intro k _ hka
          apply Finset.sum_eq_zero
          intro j _; simp [hka]
        · intro hnot
          have hlt : q.natDegree < a := by simpa [Finset.mem_range] using hnot
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      rw [hpart, Finset.sum_biUnion hdisj]
      simp only [map_sum, MvPolynomial.coeff_sum]
      change _ = (Polynomial.lcoeff L b) (H.comp (Polynomial.X + Polynomial.C (lam i)))
      simp only [H, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_sum, Polynomial.lcoeff_apply]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [Finset.sum_map]
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← MvPolynomial.coeff_sum]
      have hfactor :
          (∑ x ∈ vertSlice r h m ℓ,
            algebraMap L (MvPolynomial (Fin 2) L) (c (x, ℓ)) *
              (MvPolynomial.X 0 + MvPolynomial.C (lam i)) ^ ℓ *
              (MvPolynomial.X 1 + 1) ^ x) =
          Polynomial.aeval (MvPolynomial.X (0 : Fin 2))
            ((Polynomial.X + Polynomial.C (lam i)) ^ ℓ) *
          Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) (fShift ℓ) := by
        simp only [fShift, fPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, map_sum, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_add, Polynomial.aeval_X, map_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MvPolynomial.algebraMap_eq]
        ring
      change (∑ x ∈ vertSlice r h m ℓ,
            algebraMap L (MvPolynomial (Fin 2) L) (c (x, ℓ)) *
              (MvPolynomial.X 0 + MvPolynomial.C (lam i)) ^ ℓ *
              (MvPolynomial.X 1 + 1) ^ x).coeff (Finsupp.single 0 b + Finsupp.single 1 a) = _
      rw [hfactor, hsep, Polynomial.coeff_C_mul, mul_comm]
    rw [← hcoeff_eq]
    exact hv
  let P : L[X] := ∏ i : Fin r, (Polynomial.X - Polynomial.C (lam i))
  have hPdvdH : P ^ (m - a) ∣ Polynomial.X ^ ℓ₀ * Q := by
    rw [← hHQ]
    exact prod_sub_C_pow_dvd lam hinj H (m - a) hH_van
  have hP0 : P.eval 0 ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact neg_ne_zero.mpr (hne0 i)
  have hcop : IsCoprime (P ^ (m - a)) (Polynomial.X ^ ℓ₀) := by
    apply IsCoprime.pow
    have hX : Polynomial.X ∣ P - Polynomial.C (P.eval 0) := by
      have : Polynomial.X - Polynomial.C (0 : L) ∣ P - Polynomial.C (P.eval 0) :=
        Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot])
      simpa using this
    obtain ⟨R, hR⟩ := hX
    refine ⟨Polynomial.C ((P.eval 0)⁻¹), -Polynomial.C ((P.eval 0)⁻¹) * R, ?_⟩
    calc
      Polynomial.C (P.eval 0)⁻¹ * P + -Polynomial.C (P.eval 0)⁻¹ * R * Polynomial.X
          = Polynomial.C (P.eval 0)⁻¹ * (P - Polynomial.X * R) := by ring
      _ = Polynomial.C (P.eval 0)⁻¹ * Polynomial.C (P.eval 0) := by rw [← hR]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hP0, map_one]
  have hPdvdQ : P ^ (m - a) ∣ Q := hcop.dvd_of_dvd_mul_left hPdvdH
  have hPdeg : (P ^ (m - a)).natDegree = r * (m - a) := by
    have hPmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_X_sub_C (lam i)
    rw [hPmon.natDegree_pow, Polynomial.natDegree_prod_of_monic _ _ fun i _ =>
      Polynomial.monic_X_sub_C (lam i)]
    simp [mul_comm]
  have hle_deg : (P ^ (m - a)).natDegree ≤ Q.natDegree :=
    Polynomial.natDegree_le_of_dvd hPdvdQ hQ_ne
  omega

end CollinearDivision

end NagataElementary
