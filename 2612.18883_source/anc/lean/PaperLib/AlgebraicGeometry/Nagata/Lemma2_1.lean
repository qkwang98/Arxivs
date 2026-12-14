/-
Lean 4 formalization of Lemma 2.1 (Universal interpolation matrix & specialization)
and Theorem 1.2 Steps 1–2 (cubing & Nagata's cyclic-product symmetrization)
from "Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf; revised from v9-edited).
-/
module

public import PaperLib.AlgebraicGeometry.Nagata.Section2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

open Finset MvPolynomial Matrix Module

namespace NagataElementary

/-! ### Monomial and row index types for the interpolation matrix -/

/-- Index type for the monomial basis `{x₀^u x₁^v x₂^(d-u-v) : u + v ≤ d}` of `S_d(L)`. -/
abbrev MonomIdx (d : ℕ) := {p : ℕ × ℕ // p.1 + p.2 ≤ d}

/-- Index type for the rows `(i, a, b)` with `a + b < m i` of the interpolation matrix. -/
abbrev RowIdx (r : ℕ) (m : Fin r → ℕ) := Σ i : Fin r, {q : ℕ × ℕ // q.1 + q.2 < m i}

/-- Helper `Fintype` instance on `MonomIdx d`. -/
noncomputable instance instFintypeMonomIdx (d : ℕ) : Fintype (MonomIdx d) := by
  haveI : Finite (MonomIdx d) :=
    Finite.of_injective
      (f := fun p : MonomIdx d =>
        ((⟨p.1.1, by have := p.2; omega⟩, ⟨p.1.2, by have := p.2; omega⟩) :
          Fin (d + 1) × Fin (d + 1)))
      (fun x y h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Subtype.ext (Prod.ext (Fin.mk.inj h1) (Fin.mk.inj h2)))
  exact Fintype.ofFinite _

/-- Helper `Fintype` instance on `RowIdx r m`. -/
noncomputable instance instFintypeRowIdx (r : ℕ) (m : Fin r → ℕ) : Fintype (RowIdx r m) := by
  haveI : ∀ i : Fin r, Finite {q : ℕ × ℕ // q.1 + q.2 < m i} := fun i =>
    Finite.of_injective
      (f := fun q : {q : ℕ × ℕ // q.1 + q.2 < m i} =>
        ((⟨q.1.1, by have := q.2; omega⟩, ⟨q.1.2, by have := q.2; omega⟩) :
          Fin (m i) × Fin (m i)))
      (fun x y h => by
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Subtype.ext (Prod.ext (Fin.mk.inj h1) (Fin.mk.inj h2)))
  exact Fintype.ofFinite _

/-- The `Fin 3 →₀ ℕ` exponent corresponding to `(u, v) ∈ MonomIdx d`. -/
noncomputable def monomExp (d : ℕ) (p : MonomIdx d) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2 + Finsupp.single 2 (d - p.1.1 - p.1.2)

/-- The basis monomial `x₀^u x₁^v x₂^(d-u-v)` in `MvPolynomial (Fin 3) R`. -/
noncomputable def basisMonom (R : Type*) [CommSemiring R] (d : ℕ) (p : MonomIdx d) :
    MvPolynomial (Fin 3) R :=
  MvPolynomial.monomial (monomExp d p) 1

theorem basisMonom_isHomogeneous (R : Type*) [CommSemiring R] (d : ℕ) (p : MonomIdx d) :
    (basisMonom R d p).IsHomogeneous d := by
  apply MvPolynomial.isHomogeneous_monomial
  simp only [monomExp, map_add, Finsupp.degree_single]
  have := p.2
  omega

theorem map_basisMonom {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (d : ℕ) (p : MonomIdx d) :
    MvPolynomial.map φ (basisMonom R d p) = basisMonom S d p := by
  simp [basisMonom]

/-- Every homogeneous polynomial of degree `d` is uniquely a linear combination of `basisMonom`. -/
theorem homogeneous_eq_sum_basisMonom {R : Type*} [CommRing R] {d : ℕ}
    {f : MvPolynomial (Fin 3) R} (hf : f.IsHomogeneous d) :
    f = ∑ p : MonomIdx d, MvPolynomial.C (f.coeff (monomExp d p)) * basisMonom R d p := by
  classical
  ext α
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ p : MonomIdx d,
      (MvPolynomial.C (f.coeff (monomExp d p)) * basisMonom R d p).coeff α =
      if monomExp d p = α then f.coeff α else 0 := by
    intro p
    rw [basisMonom, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    by_cases h : monomExp d p = α
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  by_cases hdeg : ∑ i : Fin 3, α i = d
  · let p₀ : MonomIdx d := ⟨(α 0, α 1), by
      have : α 0 + α 1 + α 2 = d := by simpa [Fin.sum_univ_three] using hdeg
      omega⟩
    have hp₀ : monomExp d p₀ = α := by
      ext i
      have hsum : α 0 + α 1 + α 2 = d := by simpa [Fin.sum_univ_three] using hdeg
      fin_cases i <;> simp [monomExp, p₀]
      omega
    rw [Finset.sum_eq_single p₀]
    · simp [hp₀]
    · intro p _ hne
      rw [ite_eq_right_iff]
      intro hEq
      exfalso
      apply hne
      have h0 : p.1.1 = α 0 := by simpa [monomExp] using DFunLike.congr_fun hEq 0
      have h1 : p.1.2 = α 1 := by simpa [monomExp] using DFunLike.congr_fun hEq 1
      exact Subtype.ext (Prod.ext h0 h1)
    · intro hnot; exact absurd (Finset.mem_univ p₀) hnot
  · have hf0 : f.coeff α = 0 := by
      by_contra hne
      exact hdeg (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hf hne)
    rw [hf0]
    simp

/-- Evaluation of the interpolation matrix at a point tuple `Q : Fin r → R × R`. -/
noncomputable def interpMatrix {R : Type*} [CommRing R] (d r : ℕ) (m : Fin r → ℕ)
    (Q : Fin r → R × R) : Matrix (RowIdx r m) (MonomIdx d) R :=
  fun row col =>
    (translateDehom (Q row.1).1 (Q row.1).2 (basisMonom R d col)).coeff
      (Finsupp.single 0 row.2.1.1 + Finsupp.single 1 row.2.1.2)

/-- Base-change of `interpMatrix` along any ring homomorphism `φ : R →+* S`. -/
theorem map_interpMatrix {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (d r : ℕ) (m : Fin r → ℕ) (Q : Fin r → R × R) :
    (interpMatrix d r m Q).map φ = interpMatrix d r m (fun i => (φ (Q i).1, φ (Q i).2)) := by
  ext row col
  simp only [Matrix.map_apply, interpMatrix, ← MvPolynomial.coeff_map, map_translateDehom,
    map_basisMonom]

/-- `mulVec (interpMatrix d r m Q) c = 0` iff the homogeneous form `∑ c_p basisMonom_p`
has multiplicity `≥ m i` at `(Q i)` for every `i`. -/
theorem mulVec_interpMatrix_eq_zero_iff {R : Type*} [CommRing R] (d r : ℕ) (m : Fin r → ℕ)
    (Q : Fin r → R × R) (c : MonomIdx d → R) :
    (interpMatrix d r m Q).mulVec c = 0 ↔
      ∀ i : Fin r, hasMultGe (Q i).1 (Q i).2 (m i)
        (∑ p : MonomIdx d, MvPolynomial.C (c p) * basisMonom R d p) := by
  constructor
  · intro hmul i α hα
    have hrow := congrFun hmul ⟨i, ⟨(α 0, α 1), hα⟩⟩
    simp only [Matrix.mulVec, dotProduct, interpMatrix, Pi.zero_apply] at hrow
    rw [map_sum, MvPolynomial.coeff_sum]
    have hαeq : Finsupp.single (0 : Fin 2) (α 0) + Finsupp.single (1 : Fin 2) (α 1) = α := by
      ext j; fin_cases j <;> simp
    rw [← hrow]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, translateDehom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul, mul_comm, hαeq]
  · intro hmult
    ext ⟨i, ⟨⟨a, b⟩, hab⟩⟩
    simp only [Matrix.mulVec, dotProduct, interpMatrix, Pi.zero_apply]
    have h0 := (hmult i) (Finsupp.single 0 a + Finsupp.single 1 b) (by simpa using hab)
    rw [map_sum, MvPolynomial.coeff_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_mul, translateDehom, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeff_C_mul, mul_comm]

/-- Trivial kernel of `interpMatrix d r m Q` is equivalent to no nonzero degree-`d` form
having multiplicity `≥ m i` at each `Q i`. -/
theorem interpMatrix_ker_eq_bot_iff {L : Type*} [Field L] (d r : ℕ) (m : Fin r → ℕ)
    (Q : Fin r → L × L) :
    (∀ c : MonomIdx d → L, (interpMatrix d r m Q).mulVec c = 0 → c = 0) ↔
      (∀ f : MvPolynomial (Fin 3) L, f.IsHomogeneous d →
        (∀ i : Fin r, hasMultGe (Q i).1 (Q i).2 (m i) f) → f = 0) := by
  constructor
  · intro hker f hf hmult
    rw [homogeneous_eq_sum_basisMonom hf] at hmult ⊢
    have hmul : (interpMatrix d r m Q).mulVec (fun p => f.coeff (monomExp d p)) = 0 :=
      (mulVec_interpMatrix_eq_zero_iff d r m Q _).mpr hmult
    have hc0 := hker _ hmul
    have hc0' : ∀ p : MonomIdx d, f.coeff (monomExp d p) = 0 := fun p => congrFun hc0 p
    simp [hc0']
  · intro hform c hmul
    have hmult := (mulVec_interpMatrix_eq_zero_iff d r m Q c).mp hmul
    let f : MvPolynomial (Fin 3) L := ∑ p : MonomIdx d, MvPolynomial.C (c p) * basisMonom L d p
    have hfhom : f.IsHomogeneous d := by
      apply MvPolynomial.IsHomogeneous.sum
      intro p _
      simpa using (basisMonom_isHomogeneous L d p).C_mul (c p)
    have hf0 : f = 0 := hform f hfhom hmult
    ext p
    have hcoeff := congrArg (fun g : MvPolynomial (Fin 3) L => g.coeff (monomExp d p)) hf0
    simp only [f, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single p] at hcoeff
    · simpa [basisMonom] using hcoeff
    · intro q _ hqp
      rw [basisMonom, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        ite_eq_right_iff]
      intro hEq
      exfalso
      apply hqp
      exact Subtype.ext (Prod.ext (by simpa [monomExp] using DFunLike.congr_fun hEq 0)
        (by simpa [monomExp] using DFunLike.congr_fun hEq 1))
    · intro hnot; exact absurd (Finset.mem_univ p) hnot

/-! ### Square submatrix criterion for injective `mulVec` -/

/-- If `M : Matrix m n L` has injective `mulVec` over a field `L`, then `M` has a nonsingular
`n × n` square submatrix `M.submatrix rowSel id`. -/
theorem exists_nonsingular_submatrix_of_mulVec_inj {m n L : Type*} [Finite m] [Fintype n]
    [DecidableEq n] [Field L] (M : Matrix m n L)
    (hinj : ∀ c : n → L, M.mulVec c = 0 → c = 0) :
    ∃ rowSel : n → m, (M.submatrix rowSel id).det ≠ 0 := by
  classical
  have hspan : Submodule.span L (Set.range (fun i : m => M i)) = ⊤ := by
    by_contra hne
    have hlt : Module.finrank L (Submodule.span L (Set.range (fun i : m => M i))) <
        Module.finrank L (n → L) :=
      Submodule.finrank_lt hne
    have hne_bot : (Submodule.span L (Set.range (fun i : m => M i))).dualAnnihilator ≠ ⊥ := by
      intro hbot
      have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq
        (Submodule.span L (Set.range (fun i : m => M i)))
      rw [hbot, finrank_bot, add_zero] at hdim
      omega
    obtain ⟨φ, hφmem, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let c : n → L := fun j => φ (Pi.single j 1)
    have hmul : M.mulVec c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, c]
      have hφi : φ (M i) = 0 :=
        (Submodule.mem_dualAnnihilator _).mp hφmem (M i) (Submodule.subset_span ⟨i, rfl⟩)
      have hMi : M i = ∑ j : n, M i j • Pi.single j (1 : L) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hMi, map_sum] at hφi
      simpa [map_smul, smul_eq_mul] using hφi
    have hc0 : c = 0 := hinj c hmul
    apply hφne
    apply LinearMap.ext
    intro v
    have hv : v = ∑ j : n, v j • Pi.single j (1 : L) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, show ∀ j, φ (Pi.single j 1) = 0 from fun j => congrFun hc0 j]
  obtain ⟨s, hs_sub, hs_span, hs_indep⟩ :=
    exists_linearIndependent L (Set.range (fun i : m => M i))
  rw [hspan] at hs_span
  have hfin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
  let : Fintype s := hfin.fintype
  let b : Basis s L (n → L) := Basis.mk hs_indep
    (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span])
  have hcard : Fintype.card s = Fintype.card n := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at h1
    exact h1.symm
  let e : n ≃ s := (Fintype.equivOfCardEq hcard).symm
  have hchoose : ∀ j : n, ∃ i : m, M i = (e j).1 := fun j => hs_sub (e j).2
  choose rowSel hrowSel using hchoose
  refine ⟨rowSel, ?_⟩
  let A := M.submatrix rowSel id
  let bA : Basis n L (n → L) := b.reindex e.symm
  have hbA : ∀ j : n, bA j = A j := by
    intro j
    simp only [bA, b, Basis.reindex_apply, Equiv.symm_symm, Basis.mk_apply]
    ext k
    exact (congrFun (hrowSel j) k).symm
  let N : Matrix n n L := fun i j => bA.repr (Pi.single i 1) j
  have hNA : N * A = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hlin := bA.sum_repr (Pi.single i (1 : L))
    have hk := congrFun hlin k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hbA, Pi.single_apply] at hk
    simpa [N, eq_comm] using hk
  have hdet := congrArg Matrix.det hNA
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- Converse: if `M.submatrix rowSel id` has nonzero determinant, then `M.mulVec` is injective. -/
theorem mulVec_inj_of_submatrix_det_ne_zero {m n L : Type*} [Fintype n]
    [DecidableEq n] [Field L] (M : Matrix m n L) (rowSel : n → m)
    (hdet : (M.submatrix rowSel id).det ≠ 0) :
    ∀ c : n → L, M.mulVec c = 0 → c = 0 := by
  intro c hmul
  have hsub : (M.submatrix rowSel id).mulVec c = 0 := by
    ext j
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using congrFun hmul (rowSel j)
  have h1 := congrArg (fun v => (M.submatrix rowSel id)⁻¹.mulVec v) hsub
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  exact h1

/-! ### Generic field `F = k(X₁, Y₁, ..., Xᵣ, Yᵣ)` and Lemma 2.1(ii) -/

/-- The polynomial ring `k[X₁, ..., Xᵣ, Y₁, ..., Yᵣ]`. -/
abbrev GenericPoly (k : Type*) [Field k] (r : ℕ) := MvPolynomial (Fin r ⊕ Fin r) k

/-- The rational function field `F = k(X₁, Y₁, ..., Xᵣ, Yᵣ)`. -/
abbrev GenericField (k : Type*) [Field k] (r : ℕ) := FractionRing (GenericPoly k r)

/-- The algebraic closure `F̄` of `F = k(X₁, Y₁, ..., Xᵣ, Yᵣ)`. -/
abbrev GenericAlgClosure (k : Type*) [Field k] (r : ℕ) := AlgebraicClosure (GenericField k r)

/-- Generic coordinate tuple `P_i = (X_i, Y_i)` in `GenericField k r`. -/
@[expose] noncomputable def genericPointsF (k : Type*) [Field k] (r : ℕ) :
    Fin r → GenericField k r × GenericField k r :=
  fun i =>
    (algebraMap (GenericPoly k r) (GenericField k r) (MvPolynomial.X (.inl i)),
     algebraMap (GenericPoly k r) (GenericField k r) (MvPolynomial.X (.inr i)))

/-- Generic coordinate tuple `P_i = (X_i, Y_i)` in `GenericAlgClosure k r`. -/
@[expose] noncomputable def genericPoints (k : Type*) [Field k] (r : ℕ) :
    Fin r → GenericAlgClosure k r × GenericAlgClosure k r :=
  fun i =>
    (algebraMap (GenericField k r) (GenericAlgClosure k r) (genericPointsF k r i).1,
     algebraMap (GenericField k r) (GenericAlgClosure k r) (genericPointsF k r i).2)

/-- **Lemma 2.1(i) (Prime-field polynomial equations for the affine incidence locus)**:
For any field extension `L / k` and any affine `r`-tuple `Q = ((a_i, b_i)) ∈ L^{2r}`,
there exists a nonzero form `f ∈ S_d(L)` with `mult_{Q_i}(f) ≥ m_i` for all `i` if and only if
every `MonomIdx d`-sized minor of the universal interpolation matrix `A(U, V)` over the prime
subfield `k₀ = (⊥ : Subfield k)` vanishes under `U_i ↦ a_i`, `V_i ↦ b_i`. -/
theorem lemma2_1_i_affine_locus {k L : Type*} [Field k] [Field L] [Algebra k L]
    (d r : ℕ) (m : Fin r → ℕ) (Q : Fin r → L × L) :
    (∃ f : MvPolynomial (Fin 3) L, f.IsHomogeneous d ∧ f ≠ 0 ∧
      ∀ i : Fin r, hasMultGe (Q i).1 (Q i).2 (m i) f) ↔
    ∀ rowSel : MonomIdx d → RowIdx r m,
      MvPolynomial.aeval (R := (⊥ : Subfield k))
        (Sum.elim (fun i => (Q i).1) (fun i => (Q i).2))
        (((interpMatrix d r m (fun i =>
          (MvPolynomial.X (R := (⊥ : Subfield k)) (.inl i),
           MvPolynomial.X (R := (⊥ : Subfield k)) (.inr i)))).submatrix rowSel id).det) = 0 := by
  classical
  let k₀ := (⊥ : Subfield k)
  let Quniv : Fin r → GenericPoly k₀ r × GenericPoly k₀ r :=
    fun i => (MvPolynomial.X (.inl i), MvPolynomial.X (.inr i))
  let evQ : GenericPoly k₀ r →+* L :=
    (MvPolynomial.aeval (R := k₀) (Sum.elim (fun i => (Q i).1) (fun i => (Q i).2))).toRingHom
  have hdet_map : ∀ rowSel : MonomIdx d → RowIdx r m,
      evQ (((interpMatrix d r m Quniv).submatrix rowSel id).det) =
      ((interpMatrix d r m Q).submatrix rowSel id).det := by
    intro rowSel
    rw [RingHom.map_det]
    congr 1
    ext row col
    have h := map_interpMatrix evQ d r m Quniv
    have hEntry := congrFun (congrFun h (rowSel row)) col
    simpa [evQ, Quniv] using hEntry
  constructor
  · rintro ⟨f, hf, hfne, hmult⟩ rowSel
    change evQ (((interpMatrix d r m Quniv).submatrix rowSel id).det) = 0
    rw [hdet_map rowSel]
    by_contra hdet
    have hinj := mulVec_inj_of_submatrix_det_ne_zero (interpMatrix d r m Q) rowSel hdet
    exact hfne ((interpMatrix_ker_eq_bot_iff d r m Q).mp hinj f hf hmult)
  · intro hall
    by_contra hno
    push Not at hno
    have hker := (interpMatrix_ker_eq_bot_iff d r m Q).mpr
      (fun f hf hmult => by_contra fun hfne =>
        let ⟨i, hi⟩ := hno f hf hfne
        hi (hmult i))
    obtain ⟨rowSel, hdet⟩ := exists_nonsingular_submatrix_of_mulVec_inj (interpMatrix d r m Q) hker
    have h0 : evQ (((interpMatrix d r m Quniv).submatrix rowSel id).det) = 0 := hall rowSel
    rw [hdet_map rowSel] at h0
    exact hdet h0

/-- **Lemma 2.1(ii) (Specialization to the geometric generic tuple)**:
If there exist a field extension `L / k` and a witness tuple `Q : Fin r → L × L` such that
no nonzero form in `S_d(L)` has multiplicity `≥ m i` at every `Q i`, then the same vanishing
holds at the geometric generic tuple `P_i = (X_i : Y_i : 1)` over `F̄`. -/
theorem lemma2_1_specialization {k L : Type*} [Field k] [Field L] [Algebra k L]
    (d r : ℕ) (m : Fin r → ℕ) (Q : Fin r → L × L)
    (hwitness : ∀ f : MvPolynomial (Fin 3) L, f.IsHomogeneous d →
      (∀ i : Fin r, hasMultGe (Q i).1 (Q i).2 (m i) f) → f = 0) :
    ∀ f : MvPolynomial (Fin 3) (GenericAlgClosure k r), f.IsHomogeneous d →
      (∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 (m i) f) →
      f = 0 := by
  classical
  have hkerQ := (interpMatrix_ker_eq_bot_iff d r m Q).mpr hwitness
  obtain ⟨rowSel, hdetQ⟩ := exists_nonsingular_submatrix_of_mulVec_inj (interpMatrix d r m Q) hkerQ
  let Quniv : Fin r → GenericPoly k r × GenericPoly k r :=
    fun i => (MvPolynomial.X (.inl i), MvPolynomial.X (.inr i))
  let evQ : GenericPoly k r →+* L :=
    (MvPolynomial.aeval (Sum.elim (fun i => (Q i).1) (fun i => (Q i).2))).toRingHom
  have hmapQ : (interpMatrix d r m Quniv).map evQ = interpMatrix d r m Q := by
    rw [map_interpMatrix]
    congr 1; ext i <;> simp [evQ, Quniv]
  have hdet_univ_ne : ((interpMatrix d r m Quniv).submatrix rowSel id).det ≠ 0 := by
    intro h0
    apply hdetQ
    have h1 := congrArg evQ h0
    rw [RingHom.map_det, map_zero] at h1
    have h2 : evQ.mapMatrix ((interpMatrix d r m Quniv).submatrix rowSel id) =
        (interpMatrix d r m Q).submatrix rowSel id := by
      change ((interpMatrix d r m Quniv).submatrix rowSel id).map evQ = _
      rw [← hmapQ]; rfl
    rw [h2] at h1
    exact h1
  let emb : GenericPoly k r →+* GenericAlgClosure k r :=
    (algebraMap (GenericField k r) (GenericAlgClosure k r)).comp
      (algebraMap (GenericPoly k r) (GenericField k r))
  have hemb_inj : Function.Injective emb :=
    (algebraMap (GenericField k r) (GenericAlgClosure k r)).injective.comp
      (IsFractionRing.injective (GenericPoly k r) (GenericField k r))
  have hmapP : (interpMatrix d r m Quniv).map emb =
      interpMatrix d r m (genericPoints k r) := by
    rw [map_interpMatrix]
    rfl
  have hdetP : ((interpMatrix d r m (genericPoints k r)).submatrix rowSel id).det ≠ 0 := by
    have h2 : emb.mapMatrix ((interpMatrix d r m Quniv).submatrix rowSel id) =
        (interpMatrix d r m (genericPoints k r)).submatrix rowSel id := by
      change ((interpMatrix d r m Quniv).submatrix rowSel id).map emb = _
      rw [← hmapP]; rfl
    rw [← h2, ← RingHom.map_det]
    intro h0
    exact hdet_univ_ne (hemb_inj (h0.trans (map_zero emb).symm))
  exact (interpMatrix_ker_eq_bot_iff d r m (genericPoints k r)).mp
    (mulVec_inj_of_submatrix_det_ne_zero _ rowSel hdetP)

/-! ### Theorem 1.2 Steps 1–2: Cubing and Nagata's cyclic-product symmetrization -/

/-- **Theorem 1.2, Step 1 (Equal multiplicities in arbitrary degree)**:
Given Proposition 4.1 (equal-multiplicity vanishing in degrees `3h`), cubing `f ↦ f^3`
establishes equal-multiplicity vanishing in every degree `d ≥ 1` with `d^2 ≤ r * m^2`. -/
theorem thm1_2_step1_equal_mult {k : Type*} [Field k] {r : ℕ}
    (hProp4_1 : ∀ h m : ℕ, 0 < h → 0 < m → 9 * h ^ 2 ≤ r * m ^ 2 →
      ∀ f : MvPolynomial (Fin 3) (GenericAlgClosure k r), f.IsHomogeneous (3 * h) →
        (∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m f) → f = 0)
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hbound : d ^ 2 ≤ r * m ^ 2)
    {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)} (hf : f.IsHomogeneous d)
    (hmult : ∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m f) :
    f = 0 := by
  have h3hom : (f ^ 3).IsHomogeneous (3 * d) := by
    simpa [mul_comm] using hf.pow 3
  have h3mult : ∀ i : Fin r,
      hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 (3 * m) (f ^ 3) :=
    fun i => hasMultGe_pow (hmult i) 3
  have h3bound : 9 * d ^ 2 ≤ r * (3 * m) ^ 2 := by nlinarith
  have hf3 : f ^ 3 = 0 := hProp4_1 d (3 * m) hd (by omega) h3bound (f ^ 3) h3hom h3mult
  exact eq_zero_of_pow_eq_zero hf3

/-- Cyclic shift automorphism `τ_j` of `k[X₁, ..., Xᵣ, Y₁, ..., Yᵣ]` shifting index `i ↦ i + j`. -/
noncomputable def cyclicPolyShift (k : Type*) [Field k] {r : ℕ} [NeZero r] (j : Fin r) :
    GenericPoly k r ≃+* GenericPoly k r :=
  MvPolynomial.renameEquiv k
    (Equiv.sumCongr (Equiv.addRight j) (Equiv.addRight j))

/-- Cyclic shift automorphism `τ_j` of `F = k(X₁, Y₁, ..., Xᵣ, Yᵣ)`. -/
noncomputable def cyclicFieldShift (k : Type*) [Field k] {r : ℕ} [NeZero r] (j : Fin r) :
    GenericField k r ≃+* GenericField k r :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (GenericPoly k r))
    (T := nonZeroDivisors (GenericPoly k r)) (GenericField k r) (GenericField k r)
    (cyclicPolyShift k j) (by
      ext x
      simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (map_ne_zero_iff _ (cyclicPolyShift k j).injective).mpr hy
      · intro hx
        refine ⟨(cyclicPolyShift k j).symm x, ?_, (cyclicPolyShift k j).apply_symm_apply x⟩
        exact (map_ne_zero_iff _ (cyclicPolyShift k j).symm.injective).mpr hx)

theorem cyclicFieldShift_points (k : Type*) [Field k] {r : ℕ} [NeZero r] (j i : Fin r) :
    cyclicFieldShift k j (genericPointsF k r i).1 = (genericPointsF k r (i + j)).1 ∧
    cyclicFieldShift k j (genericPointsF k r i).2 = (genericPointsF k r (i + j)).2 := by
  constructor
  · simp only [cyclicFieldShift, genericPointsF]
    rw [IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors (GenericPoly k r))
      (T := nonZeroDivisors (GenericPoly k r))]
    simp [cyclicPolyShift]
  · simp only [cyclicFieldShift, genericPointsF]
    rw [IsLocalization.ringEquivOfRingEquiv_eq (M := nonZeroDivisors (GenericPoly k r))
      (T := nonZeroDivisors (GenericPoly k r))]
    simp [cyclicPolyShift]

/-- **Theorem 1.2, Step 2 (Unequal multiplicities via Nagata's cyclic-product symmetrization)**:
Given Step 1, every nonzero homogeneous form `f ∈ S_d(F̄)` of degree `d ≥ 1` satisfies
`(∑ i, mult_{P_i}(f))^2 < r * d^2` (and hence `∑ i, mult_{P_i}(f) < d * √r`). -/
theorem thm1_2_step2_unequal_mult {k : Type*} [Field k] {r : ℕ} (hr : 10 ≤ r)
    (hStep1 : ∀ d m : ℕ, 0 < d → 0 < m → d ^ 2 ≤ r * m ^ 2 →
      ∀ f : MvPolynomial (Fin 3) (GenericAlgClosure k r), f.IsHomogeneous d →
        (∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m f) → f = 0)
    {d : ℕ} (hd : 0 < d) {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)}
    (hf : f.IsHomogeneous d) (hfne : f ≠ 0) :
    (∑ i : Fin r, mult (genericPoints k r i).1 (genericPoints k r i).2 f) ^ 2 < r * d ^ 2 := by
  classical
  have : NeZero r := ⟨by omega⟩
  let m : Fin r → ℕ := fun i => mult (genericPoints k r i).1 (genericPoints k r i).2 f
  let M : ℕ := ∑ i : Fin r, m i
  by_contra hge
  push Not at hge
  change r * d ^ 2 ≤ M ^ 2 at hge
  have hMpos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hge
    have : 0 < r * d ^ 2 := by positivity
    omega
  have hkerF : ∃ g : MvPolynomial (Fin 3) (GenericField k r),
      g.IsHomogeneous d ∧ g ≠ 0 ∧
      ∀ i : Fin r, hasMultGe (genericPointsF k r i).1 (genericPointsF k r i).2 (m i) g := by
    by_contra hall
    push Not at hall
    have hall' : ∀ g : MvPolynomial (Fin 3) (GenericField k r), g.IsHomogeneous d →
        (∀ i : Fin r, hasMultGe (genericPointsF k r i).1 (genericPointsF k r i).2 (m i) g) →
        g = 0 := by
      intro g hgh hgm
      by_contra hgne
      obtain ⟨i, hi⟩ := hall g hgh hgne
      exact hi (hgm i)
    have hkerF' := (interpMatrix_ker_eq_bot_iff d r m (genericPointsF k r)).mpr hall'
    obtain ⟨rowSel, hdetF⟩ :=
      exists_nonsingular_submatrix_of_mulVec_inj (interpMatrix d r m (genericPointsF k r)) hkerF'
    let ι : GenericField k r →+* GenericAlgClosure k r :=
      algebraMap (GenericField k r) (GenericAlgClosure k r)
    have hdetFbar : ((interpMatrix d r m (genericPoints k r)).submatrix rowSel id).det ≠ 0 := by
      have hmap : ι.mapMatrix ((interpMatrix d r m (genericPointsF k r)).submatrix rowSel id) =
          (interpMatrix d r m (genericPoints k r)).submatrix rowSel id := by
        change ((interpMatrix d r m (genericPointsF k r)).submatrix rowSel id).map ι = _
        rw [← Matrix.submatrix_map, map_interpMatrix]; rfl
      rw [← hmap, ← RingHom.map_det]
      exact map_ne_zero_of_mem_nonZeroDivisors ι ι.injective (mem_nonZeroDivisors_of_ne_zero hdetF)
    have hf0 := (interpMatrix_ker_eq_bot_iff d r m (genericPoints k r)).mp
      (mulVec_inj_of_submatrix_det_ne_zero _ rowSel hdetFbar) f hf
      (fun i => hasMultGe_mult _ _ f)
    exact hfne hf0
  obtain ⟨g, hghom, hgne, hgmult⟩ := hkerF
  let G : MvPolynomial (Fin 3) (GenericField k r) :=
    ∏ j : Fin r, MvPolynomial.map (cyclicFieldShift k j : GenericField k r →+* GenericField k r) g
  have hGhom : G.IsHomogeneous (r * d) := by
    have h1 : G.IsHomogeneous (∑ _j : Fin r, d) := by
      apply MvPolynomial.IsHomogeneous.prod
      intro j _
      exact hghom.map _
    simpa [Finset.sum_const, smul_eq_mul] using h1
  have hGne : G ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h0
    apply hgne
    exact MvPolynomial.map_injective _ (cyclicFieldShift k j).injective
      (h0.trans (map_zero _).symm)
  have hGmult : ∀ i : Fin r,
      hasMultGe (genericPointsF k r i).1 (genericPointsF k r i).2 M G := by
    intro i
    have hsum_m : ∑ j : Fin r, m (i - j) = M := by
      refine Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun j => rfl)
    rw [← hsum_m]
    apply hasMultGe_prod Finset.univ (fun j => m (i - j))
      (fun j => MvPolynomial.map (cyclicFieldShift k j : GenericField k r →+* GenericField k r) g)
    intro j _
    have h1 := hasMultGe_map (cyclicFieldShift k j : GenericField k r →+* GenericField k r)
      (hgmult (i - j))
    obtain ⟨hp1, hp2⟩ := cyclicFieldShift_points k j (i - j)
    have hidx : (i - j) + j = i := sub_add_cancel i j
    rw [hidx] at hp1 hp2
    simpa [hp1, hp2] using h1
  let ι : GenericField k r →+* GenericAlgClosure k r :=
    algebraMap (GenericField k r) (GenericAlgClosure k r)
  let Gbar := MvPolynomial.map ι G
  have hGbar_hom : Gbar.IsHomogeneous (r * d) := hGhom.map ι
  have hGbar_ne : Gbar ≠ 0 := fun h0 =>
    hGne (MvPolynomial.map_injective ι ι.injective (h0.trans (map_zero _).symm))
  have hGbar_mult : ∀ i : Fin r,
      hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 M Gbar :=
    fun i => hasMultGe_map ι (hGmult i)
  have hbound' : (r * d) ^ 2 ≤ r * M ^ 2 := by
    have : (r * d) ^ 2 = r * (r * d ^ 2) := by ring
    rw [this]
    exact Nat.mul_le_mul_left r hge
  have hGbar0 : Gbar = 0 :=
    hStep1 (r * d) M (by positivity) hMpos hbound' Gbar hGbar_hom hGbar_mult
  exact hGbar_ne hGbar0

/-- Real-valued corollary: `∑ i, (mult_{P_i}(f) : ℝ) < d * √r`. -/
theorem real_sqrt_of_sq_lt {M r d : ℕ} (h : M ^ 2 < r * d ^ 2) :
    (M : ℝ) < (d : ℝ) * Real.sqrt r := by
  have hR : ((M : ℝ)) ^ 2 < ((d : ℝ) * Real.sqrt r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r), mul_comm ((d : ℝ) ^ 2)]
    exact_mod_cast h
  have hnonneg : 0 ≤ (d : ℝ) * Real.sqrt r := by positivity
  nlinarith [sq_nonneg ((d : ℝ) * Real.sqrt r - (M : ℝ))]

end NagataElementary
