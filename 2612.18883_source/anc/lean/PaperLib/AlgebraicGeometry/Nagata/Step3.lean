/-
Lean 4 formalization of the multihomogeneous Zariski topology on (ℙ²(k̄))^r and 𝒰_r(k),
Zariski-closedness of the incidence locus Z_{d,m}, Corollary 1.3 (rational tuples over
fields with 2r algebraically independent elements), and Step 3 of Theorem 1.2 (strict
Nagata inequality at very general tuples in 𝒰_r(k) for uncountable k) from
"Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf; revised from v9-edited).
-/
module

public import PaperLib.AlgebraicGeometry.Nagata.ProjPlane
public import Mathlib.Topology.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Set.Countable
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

public section

open Finset MvPolynomial Matrix Module

namespace NagataElementary

/-! ### Part 1: Configuration Space `𝒰_r(L)` and Multihomogeneous Zariski Topology -/

section MultihomogeneousZariski

/-- The configuration space `𝒰_r(L)` of ordered `r`-tuples of distinct points in `ℙ²(L)`. -/
@[expose] def ConfigSpace (L : Type*) [Field L] (r : ℕ) : Type _ :=
  {Q : Fin r → ProjPlane L // Function.Injective Q}

/-- A polynomial `P ∈ L[x_{1,0}, x_{1,1}, x_{1,2}, ..., x_{r,0}, x_{r,1}, x_{r,2}]` is
multihomogeneous of multidegree `e : Fin r → ℕ` if every monomial in its support has
total degree `e i` in the `i`-th coordinate triple `(x_{i,0}, x_{i,1}, x_{i,2})`. -/
@[expose] def IsMultiHomog {R : Type*} [CommSemiring R] {r : ℕ} (e : Fin r → ℕ)
    (P : MvPolynomial (Fin r × Fin 3) R) : Prop :=
  ∀ α : (Fin r × Fin 3) →₀ ℕ, P.coeff α ≠ 0 → ∀ i : Fin r, ∑ c : Fin 3, α (i, c) = e i

theorem isMultiHomog_zero {R : Type*} [CommSemiring R] {r : ℕ} (e : Fin r → ℕ) :
    IsMultiHomog e (0 : MvPolynomial (Fin r × Fin 3) R) := by
  intro α hα; simp at hα

theorem isMultiHomog_C {R : Type*} [CommSemiring R] {r : ℕ} (a : R) :
    IsMultiHomog (0 : Fin r → ℕ) (C a : MvPolynomial (Fin r × Fin 3) R) := by
  intro α hα i
  rw [MvPolynomial.coeff_C] at hα
  have h0 : α = 0 := by
    by_contra hne
    have hne' : (0 : (Fin r × Fin 3) →₀ ℕ) ≠ α := Ne.symm hne
    simp only [hne', ↓reduceIte] at hα
    exact hα rfl
  subst h0
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero]

theorem isMultiHomog_X {R : Type*} [CommSemiring R] {r : ℕ} (i₀ : Fin r) (c₀ : Fin 3) :
    IsMultiHomog (fun i => if i = i₀ then 1 else 0)
      (X (i₀, c₀) : MvPolynomial (Fin r × Fin 3) R) := by
  intro α hα i
  rw [MvPolynomial.coeff_X] at hα
  have hαeq : α = Finsupp.single (i₀, c₀) 1 := by
    by_contra hne
    have hne' : Finsupp.single (i₀, c₀) 1 ≠ α := Ne.symm hne
    simp only [hne', ↓reduceIte] at hα
    exact hα rfl
  subst hαeq
  by_cases hi : i = i₀
  · subst hi
    rw [Finset.sum_eq_single c₀]
    · simp
    · intro c _ hne
      have hp : (i, c₀) ≠ (i, c) := fun h => hne (Prod.mk.inj h).2.symm
      exact Finsupp.single_eq_of_ne hp.symm
    · intro hnot; exact absurd (Finset.mem_univ c₀) hnot
  · simp only [hi, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro c _
    have hne : (i₀, c₀) ≠ (i, c) := fun h => hi (Prod.mk.inj h).1.symm
    exact Finsupp.single_eq_of_ne hne.symm

theorem isMultiHomog_add {R : Type*} [CommSemiring R] {r : ℕ} {e : Fin r → ℕ}
    {P Q : MvPolynomial (Fin r × Fin 3) R} (hP : IsMultiHomog e P) (hQ : IsMultiHomog e Q) :
    IsMultiHomog e (P + Q) := by
  intro α hα i
  have hadd : (P + Q).coeff α = P.coeff α + Q.coeff α := by simp
  rw [hadd] at hα
  by_cases hp : P.coeff α = 0
  · rw [hp, zero_add] at hα; exact hQ α hα i
  · exact hP α hp i

theorem isMultiHomog_sum {R : Type*} [CommSemiring R] {r : ℕ} {ι : Type*} (s : Finset ι)
    (e : Fin r → ℕ) (f : ι → MvPolynomial (Fin r × Fin 3) R)
    (hf : ∀ x ∈ s, IsMultiHomog e (f x)) :
    IsMultiHomog e (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiHomog_zero e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultiHomog_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

theorem isMultiHomog_mul {R : Type*} [CommSemiring R] {r : ℕ} {e₁ e₂ : Fin r → ℕ}
    {P Q : MvPolynomial (Fin r × Fin 3) R} (hP : IsMultiHomog e₁ P) (hQ : IsMultiHomog e₂ Q) :
    IsMultiHomog (e₁ + e₂) (P * Q) := by
  intro α hα i
  rw [MvPolynomial.coeff_mul] at hα
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  have hadd : x.1 + x.2 = α := mem_antidiagonal.mp hx
  have h1 : P.coeff x.1 ≠ 0 := left_ne_zero_of_mul hxne
  have h2 : Q.coeff x.2 ≠ 0 := right_ne_zero_of_mul hxne
  rw [← hadd, Pi.add_apply]
  simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  rw [hP x.1 h1 i, hQ x.2 h2 i]

theorem isMultiHomog_prod {R : Type*} [CommSemiring R] {r : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Fin r → ℕ) (f : ι → MvPolynomial (Fin r × Fin 3) R)
    (hf : ∀ x ∈ s, IsMultiHomog (e x) (f x)) :
    IsMultiHomog (∑ x ∈ s, e x) (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMultiHomog_C (1 : R)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isMultiHomog_mul (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

theorem isMultiHomog_eval_smul {L : Type*} [Field L] {r : ℕ} {e : Fin r → ℕ}
    {P : MvPolynomial (Fin r × Fin 3) L} (hP : IsMultiHomog e P)
    (c : Fin r → L) (v : Fin r → Fin 3 → L) :
    MvPolynomial.eval (fun p : Fin r × Fin 3 => c p.1 * v p.1 p.2) P =
      (∏ i : Fin r, c i ^ e i) * MvPolynomial.eval (fun p : Fin r × Fin 3 => v p.1 p.2) P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  simp only [MvPolynomial.eval_monomial]
  have hprod : (α.prod fun p k => (c p.1 * v p.1 p.2) ^ k) =
      (∏ i : Fin r, c i ^ e i) * (α.prod fun p k => v p.1 p.2 ^ k) := by
    have hsplit : ∀ p : Fin r × Fin 3, (c p.1 * v p.1 p.2) ^ α p =
        c p.1 ^ α p * v p.1 p.2 ^ α p := fun p => mul_pow _ _ _
    rw [Finsupp.prod, Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ α.support) (fun p _ hp => by
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
    rw [Finset.prod_subset (Finset.subset_univ α.support) (fun p _ hp => by
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero])]
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    change ∏ y : Fin 3, c i ^ α (i, y) = c i ^ e i
    rw [Finset.prod_pow_eq_pow_sum, hP α (MvPolynomial.mem_support_iff.mp hα) i]
  rw [hprod]; ring

/-- Vanishing of a multihomogeneous polynomial `P` at a tuple `Q : Fin r → ProjPlane L`,
defined via any homogeneous representatives (independent of scaling). -/
@[expose] def MultiHomogVanishes {L : Type*} [Field L] {r : ℕ}
    (P : MvPolynomial (Fin r × Fin 3) L) (Q : Fin r → ProjPlane L) : Prop :=
  ∃ (v : Fin r → {w : Fin 3 → L // w ≠ 0}),
    (∀ i, ProjPlane.mk (v i).1 (v i).2 = Q i) ∧
    MvPolynomial.eval (fun p : Fin r × Fin 3 => (v p.1).1 p.2) P = 0

theorem multiHomogVanishes_iff_of_rep {L : Type*} [Field L] {r : ℕ} {e : Fin r → ℕ}
    {P : MvPolynomial (Fin r × Fin 3) L} (hP : IsMultiHomog e P)
    {v : Fin r → {w : Fin 3 → L // w ≠ 0}} {Q : Fin r → ProjPlane L}
    (hv : ∀ i, ProjPlane.mk (v i).1 (v i).2 = Q i) :
    MultiHomogVanishes P Q ↔
      MvPolynomial.eval (fun p : Fin r × Fin 3 => (v p.1).1 p.2) P = 0 := by
  constructor
  · rintro ⟨w, hw, hw0⟩
    have hscale : ∀ i, ∃ c : Lˣ, c • (w i).1 = (v i).1 := fun i =>
      (ProjPlane.mk_eq_mk_iff (w i).2 (v i).2).mp ((hw i).trans (hv i).symm)
    choose c hc using hscale
    have hfun : (fun p : Fin r × Fin 3 => (v p.1).1 p.2) =
        (fun p : Fin r × Fin 3 => (c p.1 : L) * (w p.1).1 p.2) := by
      ext ⟨i, j⟩
      have := congrFun (hc i) j
      simpa [Units.smul_def] using this.symm
    rw [hfun, isMultiHomog_eval_smul hP (fun i => (c i : L)) (fun i => (w i).1), hw0, mul_zero]
  · intro h0; exact ⟨v, hv, h0⟩

/-- A set `Z ⊆ (ℙ²(L))^r` is multihomogeneously Zariski-closed if it is the common zero locus
of a family of multihomogeneous polynomials. -/
@[expose] def IsMultiHomogClosed {L : Type*} [Field L] {r : ℕ}
    (Z : Set (Fin r → ProjPlane L)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin r × Fin 3) L),
    (∀ P ∈ S, ∃ e : Fin r → ℕ, IsMultiHomog e P) ∧
    Z = {Q | ∀ P ∈ S, MultiHomogVanishes P Q}

/-- The multihomogeneous Zariski topology on `(ℙ²(L))^r` (Section 1.2 of the manuscript). -/
@[expose, instance_reducible] noncomputable def multihomogZariskiTopology
    (L : Type*) [Field L] (r : ℕ) : TopologicalSpace (Fin r → ProjPlane L) :=
  TopologicalSpace.ofClosed {Z | IsMultiHomogClosed Z}
    (by
      refine ⟨{(1 : MvPolynomial (Fin r × Fin 3) L)}, ?_, ?_⟩
      · rintro P rfl
        exact ⟨0, by simpa using isMultiHomog_C (1 : L)⟩
      · ext Q; simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          forall_eq, false_iff]
        rintro ⟨v, _, h0⟩
        simp at h0)
    (by
      intro F hF
      have hF' : ∀ Z (hZ : Z ∈ F), IsMultiHomogClosed Z := fun Z hZ => hF hZ
      choose S hSm hSeq using hF'
      refine ⟨⋃ (Z : Set (Fin r → ProjPlane L)) (hZ : Z ∈ F), S Z hZ, ?_, ?_⟩
      · intro P hP
        simp only [Set.mem_iUnion] at hP
        rcases hP with ⟨Z, hZ, hPS⟩
        exact hSm Z hZ P hPS
      · ext Q
        simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_iUnion, forall_exists_index]
        constructor
        · intro hQ P Z hZ hPS
          have hQZ := hQ Z hZ
          rw [hSeq Z hZ] at hQZ
          exact hQZ P hPS
        · intro hQ Z hZ
          rw [hSeq Z hZ]
          intro P hPS
          exact hQ P Z hZ hPS)
    (by
      rintro Z₁ hZ₁ Z₂ hZ₂
      rcases hZ₁ with ⟨S₁, hS₁m, rfl⟩
      rcases hZ₂ with ⟨S₂, hS₂m, rfl⟩
      refine ⟨{R | ∃ P₁ ∈ S₁, ∃ P₂ ∈ S₂, R = P₁ * P₂}, ?_, ?_⟩
      · rintro R ⟨P₁, hP₁, P₂, hP₂, rfl⟩
        rcases hS₁m P₁ hP₁ with ⟨e₁, he₁⟩
        rcases hS₂m P₂ hP₂ with ⟨e₂, he₂⟩
        exact ⟨e₁ + e₂, isMultiHomog_mul he₁ he₂⟩
      · ext Q
        have hrep : ∃ v : Fin r → {w : Fin 3 → L // w ≠ 0},
            ∀ i, ProjPlane.mk (v i).1 (v i).2 = Q i :=
          Classical.axiomOfChoice fun i => Quotient.exists_rep (Q i)
        rcases hrep with ⟨v, hv⟩
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h₁ | h₂) R ⟨P₁, hP₁, P₂, hP₂, rfl⟩
          · rcases hS₁m P₁ hP₁ with ⟨e₁, he₁⟩
            rcases hS₂m P₂ hP₂ with ⟨e₂, he₂⟩
            rw [multiHomogVanishes_iff_of_rep (isMultiHomog_mul he₁ he₂) hv, map_mul]
            have h0 := (multiHomogVanishes_iff_of_rep he₁ hv).mp (h₁ P₁ hP₁)
            rw [h0, zero_mul]
          · rcases hS₁m P₁ hP₁ with ⟨e₁, he₁⟩
            rcases hS₂m P₂ hP₂ with ⟨e₂, he₂⟩
            rw [multiHomogVanishes_iff_of_rep (isMultiHomog_mul he₁ he₂) hv, map_mul]
            have h0 := (multiHomogVanishes_iff_of_rep he₂ hv).mp (h₂ P₂ hP₂)
            rw [h0, mul_zero]
        · intro hprod
          by_cases h₁ : ∀ P₁ ∈ S₁, MultiHomogVanishes P₁ Q
          · exact Or.inl h₁
          · right
            push Not at h₁
            rcases h₁ with ⟨P₁, hP₁, hP₁ne⟩
            rcases hS₁m P₁ hP₁ with ⟨e₁, he₁⟩
            have hne1 : MvPolynomial.eval (fun p : Fin r × Fin 3 => (v p.1).1 p.2) P₁ ≠ 0 := by
              intro h0; exact hP₁ne ((multiHomogVanishes_iff_of_rep he₁ hv).mpr h0)
            intro P₂ hP₂
            rcases hS₂m P₂ hP₂ with ⟨e₂, he₂⟩
            have h0 := (multiHomogVanishes_iff_of_rep (isMultiHomog_mul he₁ he₂) hv).mp
              (hprod (P₁ * P₂) ⟨P₁, hP₁, P₂, hP₂, rfl⟩)
            rw [map_mul] at h0
            exact (multiHomogVanishes_iff_of_rep he₂ hv).mpr
              ((mul_eq_zero.mp h0).resolve_left hne1))

/-- Natural embedding `𝒰_r(k) ↪ (ℙ²(k̄))^r`. -/
@[expose] noncomputable def configEmbed (k : Type*) [Field k] (r : ℕ) :
    ConfigSpace k r → (Fin r → ProjPlane (AlgebraicClosure k)) :=
  fun Q i => ProjPlane.map (algebraMap k (AlgebraicClosure k)) (Q.1 i)

/-- Subspace Zariski topology on `𝒰_r(k)` induced from `(ℙ²(k̄))^r` (Section 1.2). -/
@[expose, instance_reducible] noncomputable def configZariskiTopology
    (k : Type*) [Field k] (r : ℕ) : TopologicalSpace (ConfigSpace k r) :=
  TopologicalSpace.induced (configEmbed k r) (multihomogZariskiTopology (AlgebraicClosure k) r)

/-- A property holds for *very general* tuples in a topological space `X` if it holds outside a
countable union of proper closed subsets of `X` (Section 1.2 of the manuscript). -/
@[expose] def IsVeryGeneral {X : Type*} [TopologicalSpace X] (P : X → Prop) : Prop :=
  ∃ (I : Type) (_ : Countable I) (Z : I → Set X),
    (∀ idx, IsClosed (Z idx)) ∧ (∀ idx, Z idx ≠ Set.univ) ∧
    ∀ x, x ∉ ⋃ idx, Z idx → P x

end MultihomogeneousZariski

/-! ### Part 2: Zariski-Closedness of the Incidence Locus `Z_{d,m}` -/

section IncidenceClosed

variable {L : Type*} [Field L]

/-- The incidence locus `Z_{d,m} ⊆ (ℙ²(L))^r`: tuples admitting a nonzero degree-`d` form
with multiplicity at least `m i` at each `Q i`. -/
@[expose] def incidenceLocus (L : Type*) [Field L] (r d : ℕ) (m : Fin r → ℕ) :
    Set (Fin r → ProjPlane L) :=
  {Q | ∃ f : MvPolynomial (Fin 3) L, f.IsHomogeneous d ∧ f ≠ 0 ∧
    ∀ i : Fin r, projHasMultGe (Q i) (m i) f}

/-- Exposed monomial exponent `(u, v, d - u - v)` for `MonomIdx d`. -/
@[expose] noncomputable def monomExp3 (d : ℕ) (p : MonomIdx d) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2 + Finsupp.single 2 (d - p.1.1 - p.1.2)

/-- Exposed degree-`d` basis monomial `x₀^u x₁^v x₂^(d-u-v)`. -/
@[expose] noncomputable def basisMonom3 (R : Type*) [CommSemiring R] (d : ℕ) (p : MonomIdx d) :
    MvPolynomial (Fin 3) R :=
  MvPolynomial.monomial (monomExp3 d p) 1

theorem basisMonom3_isHomogeneous (R : Type*) [CommSemiring R] (d : ℕ) (p : MonomIdx d) :
    (basisMonom3 R d p).IsHomogeneous d := by
  apply MvPolynomial.isHomogeneous_monomial
  simp only [monomExp3, map_add, Finsupp.degree_single]
  have := p.2
  omega

theorem homogeneous_eq_sum_basisMonom3 {R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    f = ∑ p : MonomIdx d, MvPolynomial.C (f.coeff (monomExp3 d p)) * basisMonom3 R d p := by
  classical
  ext α
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ p : MonomIdx d,
      (MvPolynomial.C (f.coeff (monomExp3 d p)) * basisMonom3 R d p).coeff α =
      if monomExp3 d p = α then f.coeff α else 0 := by
    intro p
    rw [basisMonom3, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h : monomExp3 d p = α
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  by_cases hdeg : ∑ i : Fin 3, α i = d
  · let p₀ : MonomIdx d := ⟨(α 0, α 1), by
      have : α 0 + α 1 + α 2 = d := by simpa [Fin.sum_univ_three] using hdeg
      omega⟩
    have hp₀ : monomExp3 d p₀ = α := by
      ext i
      have hsum : α 0 + α 1 + α 2 = d := by simpa [Fin.sum_univ_three] using hdeg
      fin_cases i <;> simp [monomExp3, p₀]
      omega
    rw [Finset.sum_eq_single p₀]
    · simp [hp₀]
    · intro p _ hne
      rw [ite_eq_right_iff]
      intro hEq
      exfalso; apply hne
      have h0 : p.1.1 = α 0 := by simpa [monomExp3] using DFunLike.congr_fun hEq 0
      have h1 : p.1.2 = α 1 := by simpa [monomExp3] using DFunLike.congr_fun hEq 1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
  · have hf0 : f.coeff α = 0 := by
      by_contra hne
      exact hdeg (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf hne)
    rw [hf0]
    simp

/-- Degree-`d` homogeneous translation in chart `j` at the `i`-th coordinate triple. -/
@[expose] noncomputable def homogChartEval (L : Type*) [Field L] {r : ℕ}
    (i : Fin r) (j : Fin 3) :
    MvPolynomial (Fin 3) (MvPolynomial (Fin r × Fin 3) L) →ₐ[MvPolynomial (Fin r × Fin 3) L]
      MvPolynomial (Fin 2) (MvPolynomial (Fin r × Fin 3) L) :=
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap j 2
  MvPolynomial.aeval fun c : Fin 3 =>
    match σ c with
    | ⟨0, _⟩ => C (X (i, c)) + C (X (i, j)) * X 0
    | ⟨1, _⟩ => C (X (i, c)) + C (X (i, j)) * X 1
    | ⟨2, _⟩ => C (X (i, j))

/-- Homogenized chart-`j` interpolation matrix over `L[x_{1,0},...,x_{r,2}]`. -/
@[expose] noncomputable def homogInterpMatrix (L : Type*) [Field L]
    (d r : ℕ) (m : Fin r → ℕ) (j : Fin r → Fin 3) :
    Matrix (RowIdx r m) (MonomIdx d) (MvPolynomial (Fin r × Fin 3) L) :=
  fun row col =>
    (homogChartEval L row.1 (j row.1)
      (basisMonom3 (MvPolynomial (Fin r × Fin 3) L) d col)).coeff
      (Finsupp.single 0 row.2.1.1 + Finsupp.single 1 row.2.1.2)

theorem isMultiHomog_homogChartEval_coeff {r : ℕ} (i : Fin r) (j : Fin 3) {d : ℕ}
    {f : MvPolynomial (Fin 3) (MvPolynomial (Fin r × Fin 3) L)}
    (hf : f.IsHomogeneous d)
    (hcoeff : ∀ β : Fin 3 →₀ ℕ, IsMultiHomog (0 : Fin r → ℕ) (f.coeff β))
    (α : Fin 2 →₀ ℕ) :
    IsMultiHomog (fun i' => if i' = i then d else 0)
      ((homogChartEval L i j f).coeff α) := by
  let R := MvPolynomial (Fin r × Fin 3) L
  let e_i : Fin r → ℕ := fun i' => if i' = i then 1 else 0
  have hmul_deg : ∀ {k₁ k₂ : ℕ} {p q : MvPolynomial (Fin 2) R},
      (∀ γ, IsMultiHomog (k₁ • e_i) (p.coeff γ)) →
      (∀ γ, IsMultiHomog (k₂ • e_i) (q.coeff γ)) →
      ∀ γ, IsMultiHomog ((k₁ + k₂) • e_i) ((p * q).coeff γ) := by
    intro k₁ k₂ p q hp hq γ
    rw [MvPolynomial.coeff_mul]
    exact isMultiHomog_sum (HasAntidiagonal.antidiagonal γ) ((k₁ + k₂) • e_i)
      (fun x => p.coeff x.1 * q.coeff x.2) (fun x _ => by
        rw [add_smul]
        exact isMultiHomog_mul (hp x.1) (hq x.2))
  have hpow_deg : ∀ (k : ℕ) {p : MvPolynomial (Fin 2) R},
      (∀ γ, IsMultiHomog e_i (p.coeff γ)) →
      ∀ γ, IsMultiHomog (k • e_i) ((p ^ k).coeff γ) := by
    intro k p hp
    induction k with
    | zero =>
      intro γ
      simp only [pow_zero, zero_smul, MvPolynomial.coeff_one]
      split_ifs
      · exact isMultiHomog_C (1 : L)
      · exact isMultiHomog_zero _
    | succ k ih =>
      intro γ
      rw [pow_succ]
      exact hmul_deg ih (by simpa using hp) γ
  have hvar : ∀ c : Fin 3, ∀ γ : Fin 2 →₀ ℕ,
      IsMultiHomog e_i ((homogChartEval L i j (X c)).coeff γ) := by
    intro c γ
    simp only [homogChartEval, MvPolynomial.aeval_X]
    generalize Equiv.swap j 2 c = sc
    rcases sc with ⟨val, hlt⟩
    interval_cases val
    · have haddc : (C (X (i, c)) + C (X (i, j)) * X (0 : Fin 2) :
          MvPolynomial (Fin 2) R).coeff γ =
          (C (X (i, c)) : MvPolynomial (Fin 2) R).coeff γ +
          (C (X (i, j)) * X (0 : Fin 2) : MvPolynomial (Fin 2) R).coeff γ := by simp
      rw [haddc]
      apply isMultiHomog_add
      · rw [MvPolynomial.coeff_C]
        split_ifs
        · exact isMultiHomog_X i c
        · exact isMultiHomog_zero _
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs
        · simpa using isMultiHomog_X i j
        · simpa using isMultiHomog_zero e_i
    · have haddc : (C (X (i, c)) + C (X (i, j)) * X (1 : Fin 2) :
          MvPolynomial (Fin 2) R).coeff γ =
          (C (X (i, c)) : MvPolynomial (Fin 2) R).coeff γ +
          (C (X (i, j)) * X (1 : Fin 2) : MvPolynomial (Fin 2) R).coeff γ := by simp
      rw [haddc]
      apply isMultiHomog_add
      · rw [MvPolynomial.coeff_C]
        split_ifs
        · exact isMultiHomog_X i c
        · exact isMultiHomog_zero _
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs
        · simpa using isMultiHomog_X i j
        · simpa using isMultiHomog_zero e_i
    · rw [MvPolynomial.coeff_C]
      split_ifs
      · exact isMultiHomog_X i j
      · exact isMultiHomog_zero _
  have heq_e : d • e_i = fun i' => if i' = i then d else 0 := by
    ext i'; simp [e_i]
  rw [← heq_e]
  rw [f.as_sum, map_sum, MvPolynomial.coeff_sum]
  apply isMultiHomog_sum
  intro β hβ
  have hdeg : β 0 + β 1 + β 2 = d := by
    have := hf (MvPolynomial.mem_support_iff.mp hβ)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  rw [MvPolynomial.monomial_eq]
  have hprod : (β.prod fun n e => (X n : MvPolynomial (Fin 3) R) ^ e) =
      X 0 ^ β 0 * X 1 ^ β 1 * X 2 ^ β 2 := by
    rw [Finsupp.prod]
    rw [Finset.prod_subset (Finset.subset_univ β.support) (fun k _ hk => by
      rw [Finsupp.notMem_support_iff.mp hk, pow_zero])]
    rw [Fin.prod_univ_three]
  rw [hprod, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  have hC : homogChartEval L i j (C (f.coeff β)) = C (f.coeff β) := by simp [homogChartEval]
  rw [hC]
  rw [MvPolynomial.coeff_C_mul]
  have hzero_add : (0 : Fin r → ℕ) + d • e_i = d • e_i := zero_add _
  rw [← hzero_add]
  apply isMultiHomog_mul (hcoeff β)
  have h01 := hmul_deg (hpow_deg (β 0) (hvar 0)) (hpow_deg (β 1) (hvar 1))
  have h012 := hmul_deg h01 (hpow_deg (β 2) (hvar 2)) α
  rwa [hdeg] at h012

theorem isMultiHomog_homogInterpMatrix_entry (d r : ℕ) (m : Fin r → ℕ) (j : Fin r → Fin 3)
    (row : RowIdx r m) (col : MonomIdx d) :
    IsMultiHomog (fun i' => if i' = row.1 then d else 0)
      (homogInterpMatrix L d r m j row col) := by
  apply isMultiHomog_homogChartEval_coeff row.1 (j row.1)
    (basisMonom3_isHomogeneous _ d col)
  intro β
  have hc : (basisMonom3 (MvPolynomial (Fin r × Fin 3) L) d col).coeff β =
      if monomExp3 d col = β then 1 else 0 := by
    simp [basisMonom3, MvPolynomial.coeff_monomial]
  rw [hc]
  split_ifs
  · exact isMultiHomog_C (1 : L)
  · exact isMultiHomog_zero _

theorem isMultiHomog_homogInterpMatrix_det (d r : ℕ) (m : Fin r → ℕ) (j : Fin r → Fin 3)
    (rowSel : MonomIdx d → RowIdx r m) :
    IsMultiHomog (∑ t : MonomIdx d, fun i' => if i' = (rowSel t).1 then d else 0)
      (((homogInterpMatrix L d r m j).submatrix rowSel id).det) := by
  rw [Matrix.det_apply]
  apply isMultiHomog_sum
  intro σ _
  have hsum_eq : (∑ t : MonomIdx d, fun i' => if i' = (rowSel (σ t)).1 then d else 0) =
      (∑ t : MonomIdx d, fun i' => if i' = (rowSel t).1 then d else 0) :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  have hprod' : IsMultiHomog (∑ t : MonomIdx d, fun i' => if i' = (rowSel t).1 then d else 0)
      (∏ t : MonomIdx d, homogInterpMatrix L d r m j (rowSel (σ t)) t) := by
    rw [← hsum_eq]
    exact isMultiHomog_prod (Finset.univ : Finset (MonomIdx d))
      (fun t i' => if i' = (rowSel (σ t)).1 then d else 0)
      (fun t => homogInterpMatrix L d r m j (rowSel (σ t)) t)
      (fun t _ => isMultiHomog_homogInterpMatrix_entry (L := L) d r m j (rowSel (σ t)) t)
  rw [Units.smul_def, zsmul_eq_mul]
  have h0 : (0 : Fin r → ℕ) + (∑ t : MonomIdx d, fun i' => if i' = (rowSel t).1 then d else 0) =
      ∑ t : MonomIdx d, fun i' => if i' = (rowSel t).1 then d else 0 := zero_add _
  rw [← h0]
  have hsign : IsMultiHomog (0 : Fin r → ℕ)
      ((↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial (Fin r × Fin 3) L) := by
    have : ((↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial (Fin r × Fin 3) L) =
        C ((↑(Equiv.Perm.sign σ) : ℤ) : L) := by simp
    rw [this]; exact isMultiHomog_C _
  exact isMultiHomog_mul hsign hprod'

/-- Chart-`j` affine interpolation matrix at representatives `v` with `v i (j i) ≠ 0`. -/
@[expose] noncomputable def chartInterpMatrix (d r : ℕ) (m : Fin r → ℕ) (j : Fin r → Fin 3)
    (v : Fin r → Fin 3 → L) : Matrix (RowIdx r m) (MonomIdx d) L :=
  fun row col =>
    let σ := Equiv.swap (j row.1) 2
    (translateDehom (v row.1 (σ 0) / v row.1 (j row.1)) (v row.1 (σ 1) / v row.1 (j row.1))
      (MvPolynomial.rename σ (basisMonom3 L d col))).coeff
      (Finsupp.single 0 row.2.1.1 + Finsupp.single 1 row.2.1.2)

theorem eval_homogInterpMatrix_entry (d r : ℕ) (m : Fin r → ℕ) (j : Fin r → Fin 3)
    (v : Fin r → Fin 3 → L) (hvj : ∀ i, v i (j i) ≠ 0)
    (row : RowIdx r m) (col : MonomIdx d) :
    MvPolynomial.eval (fun p : Fin r × Fin 3 => v p.1 p.2)
      (homogInterpMatrix L d r m j row col) =
    v row.1 (j row.1) ^ d * chartInterpMatrix d r m j v row col := by
  let ev : MvPolynomial (Fin r × Fin 3) L →+* L :=
    (MvPolynomial.aeval (fun p : Fin r × Fin 3 => v p.1 p.2)).toRingHom
  have hev_eq : ∀ p, MvPolynomial.eval (fun p : Fin r × Fin 3 => v p.1 p.2) p = ev p := fun _ => rfl
  rw [hev_eq, homogInterpMatrix, ← MvPolynomial.coeff_map]
  let i := row.1
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap (j i) 2
  have hcomp : ∀ f : MvPolynomial (Fin 3) L, f.IsHomogeneous d →
      MvPolynomial.map ev (homogChartEval L i (j i) (MvPolynomial.map C f)) =
      C (v i (j i) ^ d) *
        translateDehom (v i (σ 0) / v i (j i)) (v i (σ 1) / v i (j i))
          (MvPolynomial.rename σ f) := by
    intro f hf
    rw [f.as_sum, map_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    have hdeg : β 0 + β 1 + β 2 = d := by
      have := hf (MvPolynomial.mem_support_iff.mp hβ)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    rw [MvPolynomial.monomial_eq]
    have hprod : (β.prod fun n e => (X n : MvPolynomial (Fin 3) L) ^ e) =
        X 0 ^ β 0 * X 1 ^ β 1 * X 2 ^ β 2 := by
      rw [Finsupp.prod]
      rw [Finset.prod_subset (Finset.subset_univ β.support) (fun k _ hk => by
        rw [Finsupp.notMem_support_iff.mp hk, pow_zero])]
      rw [Fin.prod_univ_three]
    rw [hprod]
    simp only [map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.rename_C, MvPolynomial.rename_X]
    have hX : ∀ c : Fin 3,
        MvPolynomial.map ev (homogChartEval L i (j i) (X c)) =
        C (v i (j i)) * translateDehom (v i (σ 0) / v i (j i)) (v i (σ 1) / v i (j i))
          (X (σ c)) := by
      intro c
      simp only [homogChartEval, MvPolynomial.aeval_X]
      have hsc : σ c = Equiv.swap (j i) 2 c := rfl
      rw [← hsc]
      generalize hval : σ c = sc
      have hc_eq : c = σ sc := by rw [← hval]; simp [σ]
      fin_cases sc
      · simp only [translateDehom, MvPolynomial.aeval_X, Fin.zero_eta, Matrix.cons_val_zero,
          map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, ev, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, hc_eq]
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ (hvj i)]
      · simp only [translateDehom, MvPolynomial.aeval_X, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_zero, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, ev,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hc_eq]
        rw [mul_add, ← map_mul, mul_div_cancel₀ _ (hvj i)]
      · simp [translateDehom, ev]
    rw [hX 0, hX 1, hX 2]
    have hC0 : homogChartEval L i (j i) (C (C (f.coeff β))) = C (C (f.coeff β)) := by
      simp [homogChartEval]
    have hC1 : translateDehom (v i (σ 0) / v i (j i)) (v i (σ 1) / v i (j i)) (C (f.coeff β)) =
        C (f.coeff β) := by simp [translateDehom]
    have hevC : MvPolynomial.map ev (C (C (f.coeff β)) :
        MvPolynomial (Fin 2) (MvPolynomial (Fin r × Fin 3) L)) =
        (C (f.coeff β) : MvPolynomial (Fin 2) L) := by simp [ev]
    rw [hC0, hC1, hevC, mul_pow, mul_pow, mul_pow]
    rw [← hdeg, pow_add, pow_add]
    ring
  have hbm : MvPolynomial.map (C : L →+* MvPolynomial (Fin r × Fin 3) L) (basisMonom3 L d col) =
      basisMonom3 (MvPolynomial (Fin r × Fin 3) L) d col := by simp [basisMonom3]
  rw [← hbm, hcomp (basisMonom3 L d col) (basisMonom3_isHomogeneous L d col),
    MvPolynomial.coeff_C_mul]
  rfl

theorem chartInterpMatrix_ker_iff (d r : ℕ) (m : Fin r → ℕ) (j : Fin r → Fin 3)
    (v : Fin r → {w : Fin 3 → L // w ≠ 0}) (hvj : ∀ i, (v i).1 (j i) ≠ 0) :
    (∃ f : MvPolynomial (Fin 3) L, f.IsHomogeneous d ∧ f ≠ 0 ∧
      ∀ i : Fin r, projHasMultGe (ProjPlane.mk (v i).1 (v i).2) (m i) f) ↔
    ∃ c : MonomIdx d → L, c ≠ 0 ∧ (chartInterpMatrix d r m j (fun i => (v i).1)).mulVec c = 0 := by
  constructor
  · rintro ⟨f, hf, hfne, hmult⟩
    refine ⟨fun col => f.coeff (monomExp3 d col), ?_, ?_⟩
    · intro hc0
      apply hfne
      rw [homogeneous_eq_sum_basisMonom3 hf]
      apply Finset.sum_eq_zero
      intro col _
      have := congrFun hc0 col
      simp [this]
    · ext row
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hmi := (lemma1_1_chart_j (j row.1) (v row.1).2 (hvj row.1) (m row.1) hf).mp (hmult row.1)
      have hα : (Finsupp.single 0 row.2.1.1 + Finsupp.single 1 row.2.1.2 : Fin 2 →₀ ℕ) 0 +
          (Finsupp.single 0 row.2.1.1 + Finsupp.single 1 row.2.1.2 : Fin 2 →₀ ℕ) 1 < m row.1 := by
        simpa using row.2.2
      have h0 := hmi _ hα
      rw [homogeneous_eq_sum_basisMonom3 hf, map_sum, map_sum, MvPolynomial.coeff_sum] at h0
      rw [← h0]
      apply Finset.sum_congr rfl
      intro col _
      rw [map_mul, MvPolynomial.rename_C, map_mul]
      have hC : translateDehom
          ((v row.1).1 (Equiv.swap (j row.1) 2 0) / (v row.1).1 (j row.1))
          ((v row.1).1 (Equiv.swap (j row.1) 2 1) / (v row.1).1 (j row.1))
          (C (f.coeff (monomExp3 d col))) = C (f.coeff (monomExp3 d col)) := by
        simp [translateDehom]
      rw [hC, MvPolynomial.coeff_C_mul, mul_comm]
      rfl
  · rintro ⟨c, hcne, hmul⟩
    let f : MvPolynomial (Fin 3) L := ∑ col : MonomIdx d, C (c col) * basisMonom3 L d col
    have hf : f.IsHomogeneous d := by
      apply MvPolynomial.IsHomogeneous.sum
      intro col _
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (c col)).mul
        (basisMonom3_isHomogeneous L d col)
    have hfne : f ≠ 0 := by
      intro hf0
      apply hcne; ext col
      have h0 : f.coeff (monomExp3 d col) = 0 := by rw [hf0]; simp
      simp only [f, MvPolynomial.coeff_sum] at h0
      have hterm : ∀ col' : MonomIdx d,
          (C (c col') * basisMonom3 L d col').coeff (monomExp3 d col) =
          if col' = col then c col else 0 := by
        intro col'
        rw [MvPolynomial.coeff_C_mul, basisMonom3, MvPolynomial.coeff_monomial]
        have heq : monomExp3 d col' = monomExp3 d col ↔ col' = col := by
          constructor
          · intro he
            have h0' : col'.1.1 = col.1.1 := by simpa [monomExp3] using DFunLike.congr_fun he 0
            have h1' : col'.1.2 = col.1.2 := by simpa [monomExp3] using DFunLike.congr_fun he 1
            exact Subtype.ext (Prod.ext h0' h1')
          · rintro rfl; rfl
        simp only [heq]; split_ifs with h'
        · subst h'; simp
        · simp
      rw [Finset.sum_congr rfl (fun col' _ => hterm col'), Finset.sum_ite_eq'] at h0
      simpa using h0
    refine ⟨f, hf, hfne, fun i => ?_⟩
    rw [lemma1_1_chart_j (j i) (v i).2 (hvj i) (m i) hf]
    intro α hα
    let row : RowIdx r m := ⟨i, ⟨(α 0, α 1), hα⟩⟩
    have hαeq : α = Finsupp.single 0 row.2.1.1 + Finsupp.single 1 row.2.1.2 := by
      ext t; fin_cases t <;> simp [row]
    rw [hαeq]
    have hrow := congrFun hmul row
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    rw [← hrow]
    simp only [f, map_sum, MvPolynomial.coeff_sum]
    apply Finset.sum_congr rfl
    intro col _
    rw [map_mul, MvPolynomial.rename_C, map_mul]
    have hC : translateDehom
        ((v i).1 (Equiv.swap (j i) 2 0) / (v i).1 (j i))
        ((v i).1 (Equiv.swap (j i) 2 1) / (v i).1 (j i))
        (C (c col)) = C (c col) := by
      simp [translateDehom]
    rw [hC, MvPolynomial.coeff_C_mul, mul_comm]
    rfl

/-- **Zariski-closedness of the incidence locus `Z_{d,m}`** in `(ℙ²(L))^r`:
`Z_{d,m}` is the common zero locus of the multihomogeneous polynomials
`(∏_i X_{i, j i}) · det((homogInterpMatrix j).submatrix rowSel id)`. -/
theorem isClosed_incidenceLocus (L : Type*) [Field L] (r d : ℕ) (m : Fin r → ℕ) :
    @IsClosed (Fin r → ProjPlane L) (multihomogZariskiTopology L r) (incidenceLocus L r d m) := by
  let _ := multihomogZariskiTopology L r
  rw [← isOpen_compl_iff]
  change (incidenceLocus L r d m)ᶜᶜ ∈ {Z | IsMultiHomogClosed Z}
  rw [compl_compl]
  let Pchart : (Fin r → Fin 3) → MvPolynomial (Fin r × Fin 3) L :=
    fun j => ∏ i : Fin r, X (i, j i)
  let S : Set (MvPolynomial (Fin r × Fin 3) L) :=
    {R | ∃ (j : Fin r → Fin 3) (rowSel : MonomIdx d → RowIdx r m),
      R = Pchart j * ((homogInterpMatrix L d r m j).submatrix rowSel id).det}
  refine ⟨S, ?_, ?_⟩
  · rintro R ⟨j, rowSel, rfl⟩
    have hPj : IsMultiHomog (fun _ : Fin r => 1) (Pchart j) := by
      have hsum : (∑ i : Fin r, fun i' : Fin r => if i' = i then 1 else 0) = fun _ => 1 := by
        ext i'; simp
      rw [← hsum]
      exact isMultiHomog_prod Finset.univ _ _ (fun i _ => isMultiHomog_X i (j i))
    exact ⟨_, isMultiHomog_mul hPj (isMultiHomog_homogInterpMatrix_det d r m j rowSel)⟩
  · ext Q
    have hrep : ∃ v : Fin r → {w : Fin 3 → L // w ≠ 0},
        ∀ i, ProjPlane.mk (v i).1 (v i).2 = Q i :=
      Classical.axiomOfChoice fun i => Quotient.exists_rep (Q i)
    rcases hrep with ⟨v, hv⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, hfne, hmult⟩ R ⟨j, rowSel, rfl⟩
      have hPj : IsMultiHomog (fun _ : Fin r => 1) (Pchart j) := by
        have hsum : (∑ i : Fin r, fun i' : Fin r => if i' = i then 1 else 0) = fun _ => 1 := by
          ext i'; simp
        rw [← hsum]
        exact isMultiHomog_prod Finset.univ _ _ (fun i _ => isMultiHomog_X i (j i))
      rw [multiHomogVanishes_iff_of_rep
        (isMultiHomog_mul hPj (isMultiHomog_homogInterpMatrix_det d r m j rowSel)) hv, map_mul]
      by_cases hvj : ∀ i, (v i).1 (j i) ≠ 0
      · suffices hdet0 : MvPolynomial.eval (fun p : Fin r × Fin 3 => (v p.1).1 p.2)
            (((homogInterpMatrix L d r m j).submatrix rowSel id).det) = 0 by
          rw [hdet0, mul_zero]
        have hker : ∃ c : MonomIdx d → L, c ≠ 0 ∧
            (chartInterpMatrix d r m j (fun i => (v i).1)).mulVec c = 0 :=
          (chartInterpMatrix_ker_iff d r m j v hvj).mp ⟨f, hf, hfne, fun i => by
            rw [hv i]; exact hmult i⟩
        rcases hker with ⟨c, hcne, hcmul⟩
        have hdet_aff :
            ((chartInterpMatrix d r m j (fun i => (v i).1)).submatrix rowSel id).det = 0 := by
          by_contra hne
          exact hcne (mulVec_inj_of_submatrix_det_ne_zero _ rowSel hne c hcmul)
        let ev : MvPolynomial (Fin r × Fin 3) L →+* L :=
          (MvPolynomial.aeval (fun p : Fin r × Fin 3 => (v p.1).1 p.2)).toRingHom
        change ev (((homogInterpMatrix L d r m j).submatrix rowSel id).det) = 0
        rw [RingHom.map_det]
        have hmat : ev.mapMatrix ((homogInterpMatrix L d r m j).submatrix rowSel id) =
            Matrix.diagonal (fun t => (v (rowSel t).1).1 (j (rowSel t).1) ^ d) *
              ((chartInterpMatrix d r m j (fun i => (v i).1)).submatrix rowSel id) := by
          ext t col
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
            Matrix.diagonal_mul]
          exact eval_homogInterpMatrix_entry d r m j (fun i => (v i).1) hvj (rowSel t) col
        rw [hmat, Matrix.det_mul, hdet_aff, mul_zero]
      · push Not at hvj
        rcases hvj with ⟨i₀, hi₀⟩
        have hP0 : MvPolynomial.eval (fun p : Fin r × Fin 3 => (v p.1).1 p.2) (Pchart j) = 0 := by
          simp only [Pchart, map_prod, MvPolynomial.eval_X]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀
        rw [hP0, zero_mul]
    · intro hall
      have hj_ex : ∀ i : Fin r, ∃ j : Fin 3, (v i).1 j ≠ 0 := fun i => by
        by_contra hnone; push Not at hnone; exact (v i).2 (funext hnone)
      choose j hvj using hj_ex
      have hPne : MvPolynomial.eval (fun p : Fin r × Fin 3 => (v p.1).1 p.2) (Pchart j) ≠ 0 := by
        simp only [Pchart, map_prod, MvPolynomial.eval_X]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => hvj i
      have hnotinj : ¬ (∀ c : MonomIdx d → L,
          (chartInterpMatrix d r m j (fun i => (v i).1)).mulVec c = 0 → c = 0) := by
        intro hinj
        obtain ⟨rowSel, hdetne⟩ :=
          exists_nonsingular_submatrix_of_mulVec_inj
            (chartInterpMatrix d r m j (fun i => (v i).1)) hinj
        have hPj : IsMultiHomog (fun _ : Fin r => 1) (Pchart j) := by
          have hsum : (∑ i : Fin r, fun i' : Fin r => if i' = i then 1 else 0) = fun _ => 1 := by
            ext i'; simp
          rw [← hsum]
          exact isMultiHomog_prod Finset.univ _ _ (fun i _ => isMultiHomog_X i (j i))
        have hvan := hall _ ⟨j, rowSel, rfl⟩
        rw [multiHomogVanishes_iff_of_rep
          (isMultiHomog_mul hPj (isMultiHomog_homogInterpMatrix_det d r m j rowSel)) hv,
          map_mul] at hvan
        have hdet0 := (mul_eq_zero.mp hvan).resolve_left hPne
        let ev : MvPolynomial (Fin r × Fin 3) L →+* L :=
          (MvPolynomial.aeval (fun p : Fin r × Fin 3 => (v p.1).1 p.2)).toRingHom
        change ev (((homogInterpMatrix L d r m j).submatrix rowSel id).det) = 0 at hdet0
        rw [RingHom.map_det] at hdet0
        have hmat : ev.mapMatrix ((homogInterpMatrix L d r m j).submatrix rowSel id) =
            Matrix.diagonal (fun t => (v (rowSel t).1).1 (j (rowSel t).1) ^ d) *
              ((chartInterpMatrix d r m j (fun i => (v i).1)).submatrix rowSel id) := by
          ext t col
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
            Matrix.diagonal_mul]
          exact eval_homogInterpMatrix_entry d r m j (fun i => (v i).1) hvj (rowSel t) col
        rw [hmat, Matrix.det_mul, Matrix.det_diagonal] at hdet0
        have hdiag_ne : (∏ t : MonomIdx d, (v (rowSel t).1).1 (j (rowSel t).1) ^ d) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero d (hvj (rowSel t).1)
        exact hdetne ((mul_eq_zero.mp hdet0).resolve_left hdiag_ne)
      push Not at hnotinj
      rcases hnotinj with ⟨c, hcmul, hcne⟩
      obtain ⟨f, hf, hfne, hmult⟩ := (chartInterpMatrix_ker_iff d r m j v hvj).mpr ⟨c, hcne, hcmul⟩
      exact ⟨f, hf, hfne, fun i => by rw [← hv i]; exact hmult i⟩

end IncidenceClosed

/-! ### Part 3: Prime-Field Minors, Corollary 1.3, and Theorem 1.2 Step 3 -/

section Step3AndCorollary1_3

/-- The prime subfield `k₀ = ⊥ ⊆ k` is countable for every field `k`. -/
theorem countable_primeSubfield (k : Type*) [Field k] : Countable (⊥ : Subfield k) := by
  let f : ℤ × ℤ → k := fun p => (p.1 : k) / (p.2 : k)
  let S : Set k := Set.range f
  have hS_cnt : S.Countable := Set.countable_range f
  have hsub : ((⊥ : Subfield k) : Set k) ⊆ S := by
    let F : Subfield k :=
      { carrier := S
        add_mem' := by
          rintro _ _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨c, d⟩, rfl⟩
          by_cases hb : (b : k) = 0
          · refine ⟨(c, d), ?_⟩; simp [f, hb]
          · by_cases hd : (d : k) = 0
            · refine ⟨(a, b), ?_⟩; simp [f, hd]
            · refine ⟨(a * d + c * b, b * d), ?_⟩
              simp only [f, Int.cast_add, Int.cast_mul]
              field_simp
        zero_mem' := ⟨(0, 1), by simp [f]⟩
        neg_mem' := by
          rintro _ ⟨⟨a, b⟩, rfl⟩
          exact ⟨(-a, b), by simp [f, neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨⟨a, b⟩, rfl⟩ ⟨⟨c, d⟩, rfl⟩
          exact ⟨(a * c, b * d), by simp [f, div_mul_div_comm]⟩
        one_mem' := ⟨(1, 1), by simp [f]⟩
        inv_mem' := by
          rintro _ ⟨⟨a, b⟩, rfl⟩
          exact ⟨(b, a), by simp [f]⟩ }
    exact bot_le (a := F)
  exact (hS_cnt.mono hsub).to_subtype

/-- Univariate polynomials over a countable semiring are countable. -/
theorem countable_polynomial {R : Type*} [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  have hsig : ∀ {n₁ n₂ : ℕ} {f₁ : Fin n₁ → R} {f₂ : Fin n₂ → R},
      (⟨n₁, f₁⟩ : Σ d : ℕ, Fin d → R) = ⟨n₂, f₂⟩ →
      ∀ d (hd₁ : d < n₁) (hd₂ : d < n₂), f₁ ⟨d, hd₁⟩ = f₂ ⟨d, hd₂⟩ := by
    intro n₁ n₂ f₁ f₂ h; cases h; intro d hd₁ _; rfl
  refine Function.Injective.countable (f := fun P : Polynomial R =>
    (⟨P.natDegree + 1, fun i : Fin (P.natDegree + 1) => P.coeff i.val⟩ : Σ d : ℕ, Fin d → R)) ?_
  intro P Q hPQ
  have hdeg : P.natDegree + 1 = Q.natDegree + 1 := congrArg Sigma.fst hPQ
  ext d
  by_cases hd : d < P.natDegree + 1
  · exact hsig hPQ d hd (hdeg ▸ hd)
  · have hdP : P.natDegree < d := by omega
    have hdQ : Q.natDegree < d := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdP,
      Polynomial.coeff_eq_zero_of_natDegree_lt hdQ]

/-- Multivariate polynomials in `Fin m` variables over a countable ring are countable. -/
theorem countable_mvPolynomial_fin {R : Type*} [CommRing R] [Countable R] :
    ∀ m : ℕ, Countable (MvPolynomial (Fin m) R)
  | 0 => by
    refine Function.Injective.countable (f := fun P : MvPolynomial (Fin 0) R => P.coeff 0) ?_
    intro P Q hPQ; ext α
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα; exact hPQ
  | m + 1 => by
    have : Countable (MvPolynomial (Fin m) R) := countable_mvPolynomial_fin m
    have : Countable (Polynomial (MvPolynomial (Fin m) R)) := countable_polynomial
    exact (MvPolynomial.finSuccEquiv R m).injective.countable

/-- Over an uncountable field `k`, for every `n : ℕ` there exist `n` elements in `k`
algebraically independent over the prime subfield `k₀ = ⊥`. -/
theorem exists_algIndep_of_uncountable (k : Type*) [Field k] [Uncountable k] (n : ℕ) :
    ∃ a : Fin n → k,
      Function.Injective
        (MvPolynomial.aeval a : MvPolynomial (Fin n) (⊥ : Subfield k) →ₐ[(⊥ : Subfield k)] k) := by
  classical
  have : Countable (⊥ : Subfield k) := countable_primeSubfield k
  induction n with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro p q hpq
    have hcomp : ∀ r : MvPolynomial (Fin 0) (⊥ : Subfield k),
        r = C (r.coeff 0) := fun r => by
      ext α
      have hα : α = 0 := Subsingleton.elim α 0
      subst hα; simp
    rw [hcomp p, hcomp q] at hpq ⊢
    simp only [MvPolynomial.aeval_C] at hpq
    congr 1
    exact Subtype.ext hpq
  | succ m ih =>
    rcases ih with ⟨a, ha_inj⟩
    let eval_a : MvPolynomial (Fin m) (⊥ : Subfield k) →+* k := (MvPolynomial.aeval a).toRingHom
    have : Countable (MvPolynomial (Fin m) (⊥ : Subfield k)) := countable_mvPolynomial_fin m
    have : Countable (Polynomial (MvPolynomial (Fin m) (⊥ : Subfield k))) := countable_polynomial
    let rootSet : Set k :=
      ⋃ (Q : {Q : Polynomial (MvPolynomial (Fin m) (⊥ : Subfield k)) // Q ≠ 0}),
      {x : k | Polynomial.eval₂ eval_a x Q.1 = 0}
    have hroot_cnt : rootSet.Countable := by
      apply Set.countable_iUnion
      intro Q
      have hmap_ne : Q.1.map eval_a ≠ 0 := by
        intro h0
        apply Q.2
        refine AddMonoidAlgebra.ext (Finsupp.ext fun d => ?_)
        change Q.1.coeff d = (0 : Polynomial (MvPolynomial (Fin m) (⊥ : Subfield k))).coeff d
        have hd := congrArg (fun q : Polynomial k => q.coeff d) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hd
        have hd0 : MvPolynomial.aeval a (Q.1.coeff d) =
            MvPolynomial.aeval a (0 : MvPolynomial (Fin m) (⊥ : Subfield k)) := by
          rw [map_zero]; exact hd
        simpa using ha_inj hd0
      have hsub : {x : k | Polynomial.eval₂ eval_a x Q.1 = 0} ⊆
          ((Q.1.map eval_a).roots.toFinset : Set k) := by
        intro x hx
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne,
          Polynomial.IsRoot, Polynomial.eval_map]
        exact hx
      exact (Finset.countable_toSet _).mono hsub
    obtain ⟨t, ht⟩ : ∃ t : k, t ∉ rootSet := by
      by_contra hnone
      push Not at hnone
      have huniv : (Set.univ : Set k).Countable := hroot_cnt.mono fun x _ => hnone x
      have hck : Countable k := Set.countable_univ_iff.mp huniv
      exact not_countable_iff.mpr inferInstance hck
    let a' : Fin (m + 1) → k := fun i => if h : i.val < m then a ⟨i.val, h⟩ else t
    refine ⟨a', ?_⟩
    rw [injective_iff_map_eq_zero]
    intro p hp0
    let optEquiv : Fin (m + 1) ≃ Option (Fin m) :=
      { toFun := fun i => if h : i.val < m then some ⟨i.val, h⟩ else none
        invFun := fun o => o.elim (Fin.last m) Fin.castSucc
        left_inv := fun i => by
          by_cases h : i.val < m
          · simp [h]
          · have hlt := i.isLt
            have hlast : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
            simp [hlast]
        right_inv := fun o => by
          cases o with
          | none => simp
          | some j => simp [j.isLt] }
    let toPoly : MvPolynomial (Fin (m + 1)) (⊥ : Subfield k) ≃ₐ[(⊥ : Subfield k)]
        Polynomial (MvPolynomial (Fin m) (⊥ : Subfield k)) :=
      (MvPolynomial.renameEquiv (⊥ : Subfield k) optEquiv).trans
        (MvPolynomial.optionEquivLeft (⊥ : Subfield k) (Fin m))
    have heval_eq : ∀ q : MvPolynomial (Fin (m + 1)) (⊥ : Subfield k),
        MvPolynomial.aeval a' q =
        Polynomial.eval₂ eval_a t (toPoly q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        simp only [MvPolynomial.aeval_C, toPoly, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C,
          MvPolynomial.optionEquivLeft_C, Polynomial.eval₂_C, eval_a,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      | add p₁ p₂ hp₁ hp₂ =>
        simp [map_add, Polynomial.eval₂_add, hp₁, hp₂]
      | mul_X q i hq =>
        rw [map_mul, map_mul, Polynomial.eval₂_mul, hq]
        congr 1
        simp only [MvPolynomial.aeval_X, toPoly, AlgEquiv.trans_apply,
          MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        by_cases h : i.val < m
        · have hopt : optEquiv i = some ⟨i.val, h⟩ := by simp [optEquiv, h]
          rw [hopt, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval₂_C]
          have hsnoc : a' i = a ⟨i.val, h⟩ := by simp [a', h]
          simp [hsnoc, eval_a]
        · have hopt : optEquiv i = none := by simp [optEquiv, h]
          rw [hopt, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval₂_X]
          simp [a', h]
    have hP0 : Polynomial.eval₂ eval_a t (toPoly p) = 0 := by
      rw [← heval_eq p]; exact hp0
    have htoPoly0 : toPoly p = 0 := by
      by_contra hne
      exact ht (Set.mem_iUnion.mpr ⟨⟨toPoly p, hne⟩, hP0⟩)
    exact toPoly.injective (by rw [htoPoly0, map_zero])

/-- **Corollary 1.3 (Rational tuples over fields with `2r` algebraically independent elements)**:
If `k` has `2r` elements algebraically independent over its prime subfield `k₀ = ⊥` (i.e.,
`trdeg_{k₀} k ≥ 2r`) and `r ≥ 10`, then there exists a `k`-rational tuple `Q ∈ 𝒰_r(k)`
such that `∑_{i=1}^r mult_{Q_i}(f) < d √r` for every `d ≥ 1` and every nonzero homogeneous
`f ∈ S_d(k̄)`. -/
theorem corollary1_3_trdeg (k : Type*) [Field k] {r : ℕ} (hr : 10 ≤ r)
    (a : Fin r ⊕ Fin r → k)
    (ha : Function.Injective
      (MvPolynomial.aeval a : GenericPoly (⊥ : Subfield k) r →ₐ[(⊥ : Subfield k)] k)) :
    ∃ Q : ConfigSpace k r,
      ∀ {d : ℕ}, 0 < d → ∀ {f : MvPolynomial (Fin 3) (AlgebraicClosure k)},
        f.IsHomogeneous d → f ≠ 0 →
        ((∑ i : Fin r, projMult (configEmbed k r Q i) f : ℕ) : ℝ) < (d : ℝ) * Real.sqrt r := by
  let k₀ := (⊥ : Subfield k)
  let Qraw : Fin r → ProjPlane k := fun i => ProjPlane.chart2 (a (.inl i)) (a (.inr i))
  have hQinj : Function.Injective Qraw := by
    intro i₁ i₂ h
    have hpair := ProjPlane.chart2_injective
      (show (fun p : k × k => ProjPlane.chart2 p.1 p.2) (a (.inl i₁), a (.inr i₁)) =
        (fun p : k × k => ProjPlane.chart2 p.1 p.2) (a (.inl i₂), a (.inr i₂)) from h)
    have h1 : a (.inl i₁) = a (.inl i₂) := (Prod.mk.inj hpair).1
    by_contra hne
    have hX : (MvPolynomial.X (.inl i₁) : GenericPoly k₀ r) ≠ MvPolynomial.X (.inl i₂) := by
      intro heq
      have := congrArg (fun p : GenericPoly k₀ r => p.coeff (Finsupp.single (.inl i₁) 1)) heq
      simp only [MvPolynomial.coeff_X] at this
      have hne' : Finsupp.single (Sum.inl i₂ : Fin r ⊕ Fin r) 1 ≠ Finsupp.single (.inl i₁) 1 := by
        intro hs
        have := DFunLike.congr_fun hs (.inl i₁)
        simp [hne] at this
      simp [hne'] at this
    exact hX (ha (by simpa using h1))
  refine ⟨⟨Qraw, hQinj⟩, ?_⟩
  intro d hd f hf hfne
  apply real_sqrt_of_sq_lt
  let m : Fin r → ℕ := fun i => projMult (configEmbed k r ⟨Qraw, hQinj⟩ i) f
  by_contra hle
  push Not at hle
  have hker0 : ∀ c : MonomIdx d → GenericAlgClosure k₀ r,
      (interpMatrix d r m (genericPoints k₀ r)).mulVec c = 0 → c = 0 := by
    refine (interpMatrix_ker_eq_bot_iff d r m (genericPoints k₀ r)).mpr ?_
    intro g hg hmult
    by_contra hgne
    have hsq := theorem1_2_strict_nagata_sq k₀ hr hd hg hgne
    have hsum_le : ∑ i : Fin r, m i ≤
        ∑ i : Fin r, mult (genericPoints k₀ r i).1 (genericPoints k₀ r i).2 g := by
      apply Finset.sum_le_sum
      intro i _
      have htr := translateDehom_ne_zero (genericPoints k₀ r i).1 (genericPoints k₀ r i).2 hg hgne
      exact (mult_ge_iff_of_ne_zero htr (m i)).mpr (hmult i)
    have hsq_le : (∑ i : Fin r, m i) ^ 2 ≤
        (∑ i : Fin r, mult (genericPoints k₀ r i).1 (genericPoints k₀ r i).2 g) ^ 2 :=
      Nat.pow_le_pow_left hsum_le 2
    dsimp only [m] at hsq_le
    omega
  obtain ⟨rowSel, hdetne⟩ :=
    exists_nonsingular_submatrix_of_mulVec_inj (interpMatrix d r m (genericPoints k₀ r)) hker0
  let Qpoly : Fin r → GenericPoly k₀ r × GenericPoly k₀ r :=
    fun i => (MvPolynomial.X (.inl i), MvPolynomial.X (.inr i))
  let Δ : GenericPoly k₀ r := ((interpMatrix d r m Qpoly).submatrix rowSel id).det
  have hΔne : Δ ≠ 0 := by
    intro hΔ0
    let ι : GenericPoly k₀ r →+* GenericAlgClosure k₀ r :=
      (algebraMap (GenericField k₀ r) (GenericAlgClosure k₀ r)).comp
        (algebraMap (GenericPoly k₀ r) (GenericField k₀ r))
    have hmap : ι Δ = ((interpMatrix d r m (genericPoints k₀ r)).submatrix rowSel id).det := by
      rw [RingHom.map_det]
      congr 1
      ext row col
      have h := map_interpMatrix ι d r m Qpoly
      have hEntry := congrFun (congrFun h (rowSel row)) col
      have hpts : (fun i => (ι (Qpoly i).1, ι (Qpoly i).2)) = genericPoints k₀ r :=
        funext fun _ => rfl
      rw [hpts] at hEntry
      exact hEntry
    rw [hΔ0, map_zero] at hmap
    exact hdetne hmap.symm
  let ev_kbar : GenericPoly k₀ r →+* AlgebraicClosure k :=
    (algebraMap k (AlgebraicClosure k)).comp (MvPolynomial.aeval a).toRingHom
  have hev_inj : Function.Injective ev_kbar :=
    (algebraMap k (AlgebraicClosure k)).injective.comp ha
  have hdet_kbar : ((interpMatrix d r m (fun i =>
      (algebraMap k (AlgebraicClosure k) (a (.inl i)),
       algebraMap k (AlgebraicClosure k) (a (.inr i))))).submatrix rowSel id).det ≠ 0 := by
    have hmap : ev_kbar Δ = ((interpMatrix d r m (fun i =>
        (algebraMap k (AlgebraicClosure k) (a (.inl i)),
         algebraMap k (AlgebraicClosure k) (a (.inr i))))).submatrix rowSel id).det := by
      rw [RingHom.map_det]
      congr 1
      ext row col
      have h := map_interpMatrix ev_kbar d r m Qpoly
      have hEntry := congrFun (congrFun h (rowSel row)) col
      simpa [ev_kbar, Qpoly] using hEntry
    rw [← hmap]
    exact fun h0 => hΔne (hev_inj (by rw [h0, map_zero]))
  have hf0 : f = 0 := by
    refine (interpMatrix_ker_eq_bot_iff d r m (fun i =>
      (algebraMap k (AlgebraicClosure k) (a (.inl i)),
       algebraMap k (AlgebraicClosure k) (a (.inr i))))).mp
      (mulVec_inj_of_submatrix_det_ne_zero _ rowSel hdet_kbar) f hf ?_
    intro i
    have hpm := projHasMultGe_projMult (configEmbed k r ⟨Qraw, hQinj⟩ i) hf hfne
    have hchart : configEmbed k r ⟨Qraw, hQinj⟩ i =
        ProjPlane.chart2 (algebraMap k (AlgebraicClosure k) (a (.inl i)))
          (algebraMap k (AlgebraicClosure k) (a (.inr i))) := by
      simp [configEmbed, Qraw, ProjPlane.map_chart2]
    rw [hchart, lemma1_1_chart2 _ _ _ hf] at hpm
    exact hpm
  exact hfne hf0

/-- **Theorem 1.2 (Third clause — very general `k`-rational tuples for uncountable `k`)**:
For any uncountable field `k` of arbitrary characteristic and any integer `r ≥ 10`,
outside a single countable union of proper Zariski-closed subsets of `𝒰_r(k)`,
every nonzero homogeneous form `f ∈ S_d(k̄)` of degree `d ≥ 1` satisfies
`∑_{i=1}^r mult_{Q_i}(f) < d √r`. -/
theorem theorem1_2_very_general (k : Type*) [Field k] [Uncountable k] {r : ℕ} (hr : 10 ≤ r) :
    @IsVeryGeneral (ConfigSpace k r) (configZariskiTopology k r)
      (fun Q => ∀ {d : ℕ}, 0 < d → ∀ {f : MvPolynomial (Fin 3) (AlgebraicClosure k)},
        f.IsHomogeneous d → f ≠ 0 →
        ((∑ i : Fin r, projMult (configEmbed k r Q i) f : ℕ) : ℝ) < (d : ℝ) * Real.sqrt r) := by
  let _ := configZariskiTopology k r
  let I : Type := {p : ℕ × (Fin r → ℕ) // 0 < p.1 ∧ r * p.1 ^ 2 ≤ (∑ i : Fin r, p.2 i) ^ 2}
  have : Countable I := inferInstance
  let Z : I → Set (ConfigSpace k r) :=
    fun idx => configEmbed k r ⁻¹' incidenceLocus (AlgebraicClosure k) r idx.1.1 idx.1.2
  obtain ⟨a_fin, ha_fin⟩ := exists_algIndep_of_uncountable k (r + r)
  let eSum : Fin r ⊕ Fin r ≃ Fin (r + r) := finSumFinEquiv
  let a : Fin r ⊕ Fin r → k := a_fin ∘ eSum
  have ha : Function.Injective
      (MvPolynomial.aeval a : GenericPoly (⊥ : Subfield k) r →ₐ[(⊥ : Subfield k)] k) := by
    have hcomp :
        (MvPolynomial.aeval a : GenericPoly (⊥ : Subfield k) r →ₐ[(⊥ : Subfield k)] k) =
        (MvPolynomial.aeval a_fin).comp
          (MvPolynomial.renameEquiv (⊥ : Subfield k) eSum).toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro x; simp [a]
    rw [hcomp]
    exact ha_fin.comp (MvPolynomial.renameEquiv (⊥ : Subfield k) eSum).injective
  obtain ⟨Q₀, hQ₀⟩ := corollary1_3_trdeg k hr a ha
  refine ⟨I, inferInstance, Z, ?_, ?_, ?_⟩
  · intro idx
    let _ := multihomogZariskiTopology (AlgebraicClosure k) r
    exact isClosed_induced_iff.mpr
      ⟨incidenceLocus (AlgebraicClosure k) r idx.1.1 idx.1.2,
       isClosed_incidenceLocus (AlgebraicClosure k) r idx.1.1 idx.1.2, rfl⟩
  · intro idx hEq
    have hmem : Q₀ ∈ Z idx := by rw [hEq]; trivial
    rcases hmem with ⟨f, hf, hfne, hmult⟩
    have hlt := hQ₀ idx.2.1 hf hfne
    have hsum_le : ∑ i : Fin r, idx.1.2 i ≤
        ∑ i : Fin r, projMult (configEmbed k r Q₀ i) f := by
      apply Finset.sum_le_sum
      intro i _
      have hbdd : BddAbove {m : ℕ | projHasMultGe (configEmbed k r Q₀ i) m f} :=
        ⟨idx.1.1, fun m hm => projHasMultGe_le_deg _ hf hfne hm⟩
      exact le_csSup hbdd (hmult i)
    have hreal_le : ((∑ i : Fin r, idx.1.2 i : ℕ) : ℝ) ≤
        ((∑ i : Fin r, projMult (configEmbed k r Q₀ i) f : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    have hbad : (idx.1.1 : ℝ) * Real.sqrt r ≤ ((∑ i : Fin r, idx.1.2 i : ℕ) : ℝ) := by
      have hsq : ((idx.1.1 : ℝ) * Real.sqrt r) ^ 2 ≤ ((∑ i : Fin r, idx.1.2 i : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
        exact_mod_cast idx.2.2
      nlinarith [sq_nonneg (((∑ i : Fin r, idx.1.2 i : ℕ) : ℝ) - (idx.1.1 : ℝ) * Real.sqrt r),
        mul_nonneg (Nat.cast_nonneg idx.1.1) (Real.sqrt_nonneg r),
        Nat.cast_nonneg (α := ℝ) (∑ i : Fin r, idx.1.2 i)]
    linarith
  · intro Q hQ d hd f hf hfne
    apply real_sqrt_of_sq_lt
    by_contra hle
    push Not at hle
    let idx : I := ⟨(d, fun i => projMult (configEmbed k r Q i) f), hd, hle⟩
    apply hQ
    exact Set.mem_iUnion.mpr ⟨idx, f, hf, hfne, fun i =>
      projHasMultGe_projMult (configEmbed k r Q i) hf hfne⟩

/-- **Corollary 1.3 (Transcendence-degree form)**:
If `k` is any field with prime subfield `k₀ = ⊥` satisfying `trdeg_{k₀} k ≥ 2r` (in Mathlib,
`((2 * r : ℕ) : Cardinal) ≤ Algebra.trdeg (⊥ : Subfield k) k`) and `r ≥ 10`, then there exists
a `k`-rational tuple `Q ∈ 𝒰_r(k)` such that `∑_{i=1}^r mult_{Q_i}(f) < d √r` for every
`d ≥ 1` and every nonzero homogeneous form `f ∈ S_d(k̄)`. -/
theorem corollary1_3_of_trdeg.{u} (k : Type u) [Field k] {r : ℕ} (hr : 10 ≤ r)
    (htr : ((2 * r : ℕ) : Cardinal.{u}) ≤ Algebra.trdeg (⊥ : Subfield k) k) :
    ∃ Q : ConfigSpace k r,
      ∀ {d : ℕ}, 0 < d → ∀ {f : MvPolynomial (Fin 3) (AlgebraicClosure k)},
        f.IsHomogeneous d → f ≠ 0 →
        ((∑ i : Fin r, projMult (configEmbed k r Q i) f : ℕ) : ℝ) < (d : ℝ) * Real.sqrt r := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (⊥ : Subfield k) k
  have hcard : Cardinal.mk s = Algebra.trdeg (⊥ : Subfield k) k := hs.cardinalMk_eq_trdeg
  have hle : Cardinal.lift.{u} (Cardinal.mk (Fin r ⊕ Fin r)) ≤
      Cardinal.lift.{0} (Cardinal.mk s) := by
    rw [Cardinal.lift_uzero, hcard, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin]
    have h2r : r + r = 2 * r := by omega
    rw [h2r, Cardinal.lift_natCast]
    exact htr
  obtain ⟨emb⟩ := Cardinal.lift_mk_le.mp hle
  let a : Fin r ⊕ Fin r → k := fun x => (emb x : k)
  have ha : Function.Injective
      (MvPolynomial.aeval a : GenericPoly (⊥ : Subfield k) r →ₐ[(⊥ : Subfield k)] k) :=
    hs.1.comp emb emb.injective
  exact corollary1_3_trdeg k hr a ha

/-- **Step 3 (Exact exceptional-set identity)**:
The countable union `⋃_{(d, m) : ∑ m_i ≥ d√r} (Z_{d, m} ∩ 𝒰_r(k))` is precisely the set of
tuples `Q ∈ 𝒰_r(k)` for which some nonzero `f ∈ S_d(k̄)` (`d ≥ 1`) violates the strict Nagata
inequality. -/
theorem exceptional_set_eq_iUnion (k : Type*) [Field k] (r : ℕ) :
    {Q : ConfigSpace k r | ¬ (∀ {d : ℕ}, 0 < d →
      ∀ {f : MvPolynomial (Fin 3) (AlgebraicClosure k)},
        f.IsHomogeneous d → f ≠ 0 →
        ((∑ i : Fin r, projMult (configEmbed k r Q i) f : ℕ) : ℝ) < (d : ℝ) * Real.sqrt r)} =
    ⋃ idx : {p : ℕ × (Fin r → ℕ) // 0 < p.1 ∧ r * p.1 ^ 2 ≤ (∑ i : Fin r, p.2 i) ^ 2},
      configEmbed k r ⁻¹' incidenceLocus (AlgebraicClosure k) r idx.1.1 idx.1.2 := by
  ext Q
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, incidenceLocus]
  constructor
  · intro hnot
    push Not at hnot
    obtain ⟨d, hd, f, hf, hfne, hge⟩ := hnot
    have hsq : r * d ^ 2 ≤ (∑ i : Fin r, projMult (configEmbed k r Q i) f) ^ 2 := by
      by_contra hlt
      push Not at hlt
      exact absurd (real_sqrt_of_sq_lt hlt) (not_lt.mpr hge)
    refine ⟨⟨(d, fun i => projMult (configEmbed k r Q i) f), hd, hsq⟩, f, hf, hfne, ?_⟩
    intro i
    exact projHasMultGe_projMult (configEmbed k r Q i) hf hfne
  · rintro ⟨⟨⟨d, m⟩, hd, hsq⟩, f, hf, hfne, hmult⟩ hall
    have hlt := hall hd hf hfne
    have hsum_le : ∑ i : Fin r, m i ≤ ∑ i : Fin r, projMult (configEmbed k r Q i) f := by
      apply Finset.sum_le_sum
      intro i _
      have hbdd : BddAbove {t : ℕ | projHasMultGe (configEmbed k r Q i) t f} :=
        ⟨d, fun t ht => projHasMultGe_le_deg _ hf hfne ht⟩
      exact le_csSup hbdd (hmult i)
    have hreal_le : ((∑ i : Fin r, m i : ℕ) : ℝ) ≤
        ((∑ i : Fin r, projMult (configEmbed k r Q i) f : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    have hbad : (d : ℝ) * Real.sqrt r ≤ ((∑ i : Fin r, m i : ℕ) : ℝ) := by
      have hsqR : ((d : ℝ) * Real.sqrt r) ^ 2 ≤ ((∑ i : Fin r, m i : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm]
        exact_mod_cast hsq
      nlinarith [sq_nonneg (((∑ i : Fin r, m i : ℕ) : ℝ) - (d : ℝ) * Real.sqrt r),
        mul_nonneg (Nat.cast_nonneg d) (Real.sqrt_nonneg r),
        Nat.cast_nonneg (α := ℝ) (∑ i : Fin r, m i)]
    linarith

/-- **Theorem 1.2 (Strict Nagata inequality — all three clauses bundled)**:
For any field `k` of arbitrary characteristic and any integer `r ≥ 10`:
1. At the geometric generic `r`-tuple `P_i = (X_i : Y_i : 1) ∈ ℙ²(F̄)`, every nonzero
   `f ∈ S_d(F̄)` of degree `d ≥ 1` satisfies `∑_{i=1}^r mult_{P_i}(f) < d √r`.
2. In particular, if `m ≥ 1` and `mult_{P_i}(f) ≥ m` for all `i`, then `m √r < d`.
3. Moreover, if `k` is uncountable, then for very general `k`-rational tuples
   `Q ∈ 𝒰_r(k)`, every nonzero `f ∈ S_d(k̄)` of degree `d ≥ 1` satisfies
   `∑_{i=1}^r mult_{Q_i}(f) < d √r`. -/
theorem theorem1_2 (k : Type*) [Field k] {r : ℕ} (hr : 10 ≤ r) :
    (∀ {d : ℕ}, 0 < d → ∀ {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)},
      f.IsHomogeneous d → f ≠ 0 →
      ((∑ i : Fin r, mult (genericPoints k r i).1 (genericPoints k r i).2 f : ℕ) : ℝ) <
        (d : ℝ) * Real.sqrt r) ∧
    (∀ {d m : ℕ}, 0 < d → 0 < m → ∀ {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)},
      f.IsHomogeneous d → f ≠ 0 →
      (∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m f) →
      (m : ℝ) * Real.sqrt r < (d : ℝ)) ∧
    (Uncountable k →
      @IsVeryGeneral (ConfigSpace k r) (configZariskiTopology k r)
        (fun Q => ∀ {d : ℕ}, 0 < d → ∀ {f : MvPolynomial (Fin 3) (AlgebraicClosure k)},
          f.IsHomogeneous d → f ≠ 0 →
          ((∑ i : Fin r, projMult (configEmbed k r Q i) f : ℕ) : ℝ) <
            (d : ℝ) * Real.sqrt r)) :=
  ⟨fun {_} hd {_} hf hfne => theorem1_2_strict_nagata k hr hd hf hfne,
   fun {_ _} hd _ {_} hf hfne hmult => theorem1_2_equal_mult k hr hd hf hfne hmult,
   fun _ => theorem1_2_very_general k hr⟩

end Step3AndCorollary1_3

end NagataElementary
