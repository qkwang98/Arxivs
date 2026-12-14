/-
Lean 4 formalization of Section 4 (Proposition 4.1: Equal multiplicities in degrees divisible
by 3; Theorem 1.2: Strict Nagata inequality in arbitrary characteristic) of
"Elementary Proof of Nagata's Inequality for Plane Curves in Arbitrary Characteristic"
(nagata_elementary_v20.pdf; revised from v9-edited).
-/
module

public import PaperLib.AlgebraicGeometry.Nagata.TruncRing

public section

open Finset MvPolynomial LaurentPolynomial

namespace NagataElementary

section MainTheorem

/-- The cardinality of `MonomIdx d` is `(d + 2).choose 2`. -/
theorem card_monomIdx (d : ℕ) : Fintype.card (MonomIdx d) = (d + 2).choose 2 := by
  have h1 : Fintype.card (MonomIdx d) =
      ∑ a ∈ Finset.range (d + 1), (d + 1 - a) := by
    let S : Finset (ℕ × ℕ) :=
      (Finset.range (d + 1) ×ˢ Finset.range (d + 1)).filter (fun p => p.1 + p.2 ≤ d)
    have hcard : Fintype.card (MonomIdx d) = S.card := by
      let e : MonomIdx d ≃ S :=
        { toFun := fun p => ⟨p.1, by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            have := p.2; exact ⟨⟨by omega, by omega⟩, this⟩⟩
          invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simpa [Fintype.card_coe] using Fintype.card_congr e
    rw [hcard]
    have hS : S = (Finset.range (d + 1)).biUnion fun a =>
        (Finset.range (d + 1 - a)).map
          ⟨fun b => (a, b), fun _ _ hEq => (Prod.mk.inj hEq).2⟩ := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨⟨ha, _⟩, hab⟩
        exact ⟨a, ha, b, by omega, rfl⟩
      · rintro ⟨a', ha', b', hb', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨ha', by omega⟩, by omega⟩
    rw [hS, Finset.card_biUnion]
    · simp only [Finset.card_map, Finset.card_range]
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, h1⟩
      rcases hp₂ with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj (h1.trans h2.symm)).1
  rw [h1]
  have hsum : ∀ n : ℕ, ∑ a ∈ Finset.range (n + 1), (n + 1 - a) = (n + 2).choose 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have hshift : ∑ k ∈ Finset.range (n + 1), (n + 1 + 1 - (k + 1)) =
          ∑ k ∈ Finset.range (n + 1), (n + 1 - k) := by
        refine Finset.sum_congr rfl fun k _ => by omega
      rw [hshift, ih, Nat.sub_zero]
      have hc : (n + 1 + 2).choose 2 = (n + 2).choose 2 + (n + 2) := by
        have h2 : (n + 2 + 1).choose 2 = (n + 2).choose 1 + (n + 2).choose 2 :=
          Nat.choose_succ_succ (n + 2) 1
        rw [Nat.choose_one_right] at h2
        have h3 : n + 1 + 2 = n + 2 + 1 := by omega
        rw [h3, h2]; omega
      omega
  exact hsum d


/-- Generic dimension-counting injectivity lemma on `S_d(E)`: if `|ι| = (d + 2).choose 2` and
`T : MvPolynomial (Fin 3) E →ₗ[E] M` maps a family of `|ι|` degree-`d` homogeneous forms to an
`E`-linearly independent family in `M`, then `T` is injective on `S_d(E)`. -/
private theorem inj_of_eval_li {E : Type*} [Field E] {r m d : ℕ}
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard : Fintype.card ι = (d + 2).choose 2)
    (Phi : Fin r → Fin 3 → TruncRing E m)
    (F : ι → MvPolynomial (Fin 3) E) (hF : ∀ i, (F i).IsHomogeneous d)
    (hli : LinearIndependent E
      (fun col : ι => fun i : Fin r => MvPolynomial.aeval (Phi i) (F col))) :
    ∀ f : MvPolynomial (Fin 3) E, f.IsHomogeneous d →
      (∀ i : Fin r, MvPolynomial.aeval (Phi i) f = 0) → f = 0 := by
  classical
  let V := MonomIdx d → E
  let polyOf : V →ₗ[E] MvPolynomial (Fin 3) E :=
    { toFun := fun v => ∑ idx : MonomIdx d, MvPolynomial.C (v idx) * basisMonom E d idx
      map_add' := fun v w => by
        change ∑ idx : MonomIdx d, MvPolynomial.C (v idx + w idx) * basisMonom E d idx = _
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        change ∑ idx : MonomIdx d, MvPolynomial.C (a * v idx) * basisMonom E d idx = a • _
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun idx _ => ?_
        rw [map_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc] }
  let T : MvPolynomial (Fin 3) E →ₗ[E] (Fin r → TruncRing E m) :=
    LinearMap.pi fun i => (MvPolynomial.aeval (Phi i)).toLinearMap
  let evalLin : V →ₗ[E] (Fin r → TruncRing E m) := T.comp polyOf
  let coords : ι → V := fun i idx => (F i).coeff (monomExp d idx)
  have hpoly_coords : ∀ i : ι, polyOf (coords i) = F i :=
    fun i => (homogeneous_eq_sum_basisMonom (hF i)).symm
  have hcoords_li : LinearIndependent E coords := by
    have hcomp : (evalLin ∘ coords) =
        (fun col : ι => fun i : Fin r => MvPolynomial.aeval (Phi i) (F col)) := by
      ext col i; simp [evalLin, T, hpoly_coords col]
    exact LinearIndependent.of_comp evalLin (hcomp ▸ hli)
  have hcard_eq : Fintype.card ι = Module.finrank E V := by
    rw [Module.finrank_pi, card_monomIdx, hcard]
  let B : Module.Basis ι E V := basisOfLinearIndependentOfCardEqFinrank hcoords_li hcard_eq
  intro f hf hvan
  let v : V := fun idx => f.coeff (monomExp d idx)
  have hfv : polyOf v = f := (homogeneous_eq_sum_basisMonom hf).symm
  have hev0 : evalLin v = 0 := by ext i; simp [evalLin, T, hfv, hvan i]
  have hv_rep : v = ∑ i : ι, B.repr v i • coords i := by
    simpa [B, coe_basisOfLinearIndependentOfCardEqFinrank] using (B.sum_repr v).symm
  have hsum0 : ∑ i : ι, B.repr v i •
      (fun j : Fin r => MvPolynomial.aeval (Phi j) (F i)) = 0 := by
    have h1 : evalLin (∑ i : ι, B.repr v i • coords i) = 0 := by rw [← hv_rep, hev0]
    have hT : ∀ g, T g = fun j => MvPolynomial.aeval (Phi j) g := fun _ => rfl
    rw [map_sum] at h1
    simp only [evalLin, LinearMap.comp_apply, map_smul, hpoly_coords, hT] at h1
    exact h1
  rw [Fintype.linearIndependent_iff] at hli
  have hrepr0 : ∀ i : ι, B.repr v i = 0 := hli _ hsum0
  have hv0 : v = 0 := by rw [hv_rep]; simp [hrepr0]
  rw [← hfv, hv0, map_zero]

set_option maxHeartbeats 800000 in
-- Multi-step deformation proof combining formal theta series, divided-column minor,
-- and specialization.
/-- **Proposition 4.1**: Equal multiplicities in degrees divisible by `3`.
For any field `k`, integers `r ≥ 10`, `h ≥ 1`, `m ≥ 1` with `9 h^2 ≤ r m^2` (i.e. `3h ≤ m √r`),
no nonzero form in `S_{3h}(F̄)` has multiplicity `≥ m` at all `r` geometric generic points. -/
theorem proposition4_1_equal_mult_3h (k : Type*) [Field k] {r h m : ℕ}
    (hr : 10 ≤ r) (hh : 0 < h) (hm : 0 < m) (hdeg : 9 * h ^ 2 ≤ r * m ^ 2) :
    ∀ f : MvPolynomial (Fin 3) (GenericAlgClosure k r), f.IsHomogeneous (3 * h) →
      (∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m f) →
      f = 0 := by
  classical
  -- Step 1: Base field setup `κ = k(w)`, `K = κ((t))`, `E = K(s)`.
  let κ := RatFunc k
  have : Infinite κ :=
    Infinite.of_injective (algebraMap (Polynomial k) (RatFunc k))
      (RatFunc.algebraMap_injective k)
  let K := KField κ
  let E := RatFunc K
  let kToK : k →+* K := (HahnSeries.C : κ →+* K).comp (algebraMap k κ)
  let kToE : k →+* E := (algebraMap K E).comp kToK
  let _ : Algebra k E := kToE.toAlgebra
  have hrm_gt : 9 * h < r * m := nine_mul_lt_of_deg_bound hr hh hm hdeg
  let N : ℕ := 18 * h ^ 2
  have hN : 0 < N := by positivity
  let b : ℤ := 1 - 2 * (h : ℤ) * ((r : ℤ) * m - 9 * h)
  -- Step 2: Formal cubic `G` from Proposition 3.2(ii) and `r` good nodes from `κ = k(w)`.
  obtain ⟨G, hGhom, _, _, _, _, hGB, hDB_ne, hB2_ne⟩ := prop3_2_ii_formal_cubic (κ := κ) hN b
  obtain ⟨lam, hlam, hinj, hB2_node_ne, hD_node_ne⟩ :=
    exists_good_nodes (κ := κ) hm r hB2_ne hDB_ne
  let evNode : Fin r → (LSeries κ →ₐ[K] TruncRing K m) :=
    fun i => evalLSeriesAtNode hm (lam i) (hlam i)
  let Bnode : Fin r → Fin 3 → TruncRing K m :=
    fun i t => evNode i (thetaB κ N hN b t)
  let Dnode : Fin r → TruncRing K m :=
    fun i => evNode i (MvPolynomial.aeval (thetaB κ N hN b) (MvPolynomial.pderiv 0 G))
  let Dinv : Fin r → TruncRing K m := fun i => truncInv hm (Dnode i)
  have hDinv : ∀ i, Dnode i * Dinv i = 1 := fun i => mul_truncInv hm (hD_node_ne i)
  -- Step 3: First-order transverse perturbation `Φ` over `R_s = TruncRing (Polynomial K) m`.
  let R_s := TruncRing (Polynomial K) m
  let toPoly : TruncRing K m →+* R_s := truncMap m Polynomial.C
  let s_el : R_s := algebraMap (Polynomial K) R_s Polynomial.X
  let v_el : R_s := truncMk (Polynomial K) m (1 + MvPolynomial.X 1)
  let Phi_s : Fin r → Fin 3 → R_s := fun i =>
    ![toPoly (Bnode i 0) + s_el * (v_el * toPoly (Dinv i)),
      toPoly (Bnode i 1), toPoly (Bnode i 2)]
  -- For each `i`, `G(Φ_i) = s_el * (v_el + s_el * W_i)`.
  have hG_phi : ∀ i : Fin r, ∃ W : R_s,
      MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C G) =
        s_el * (v_el + s_el * W) := by
    intro i
    obtain ⟨W, hW⟩ := mvPoly_taylor_first_order (R := Polynomial K) (A := R_s)
      (fun t => toPoly (Bnode i t)) (v_el * toPoly (Dinv i)) s_el
      (MvPolynomial.map Polynomial.C G)
    refine ⟨W, ?_⟩
    have hcomp_eval : ∀ P : MvPolynomial (Fin 3) K,
        MvPolynomial.aeval (fun t => toPoly (Bnode i t)) (MvPolynomial.map Polynomial.C P) =
          toPoly (evNode i (MvPolynomial.aeval (thetaB κ N hN b) P)) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes]
        exact (truncMap_algebraMap m Polynomial.C c).symm
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p t hp =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp, Bnode]
    have hG0 : MvPolynomial.aeval (fun t => toPoly (Bnode i t))
        (MvPolynomial.map Polynomial.C G) = 0 := by
      rw [hcomp_eval G, hGB, map_zero, map_zero]
    have hpderiv_map : MvPolynomial.pderiv 0 (MvPolynomial.map Polynomial.C G) =
        MvPolynomial.map Polynomial.C (MvPolynomial.pderiv 0 G) := by
      rw [MvPolynomial.pderiv_map]
    have hD_eval : MvPolynomial.aeval (fun t => toPoly (Bnode i t))
        (MvPolynomial.pderiv 0 (MvPolynomial.map Polynomial.C G)) = toPoly (Dnode i) := by
      rw [hpderiv_map, hcomp_eval (MvPolynomial.pderiv 0 G)]
    have hEq : MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C G) =
        MvPolynomial.aeval (fun t => toPoly (Bnode i t)) (MvPolynomial.map Polynomial.C G) +
          s_el * (v_el * toPoly (Dinv i)) *
            MvPolynomial.aeval (fun t => toPoly (Bnode i t))
              (MvPolynomial.pderiv 0 (MvPolynomial.map Polynomial.C G)) +
          s_el ^ 2 * W := hW
    rw [hG0, hD_eval, zero_add] at hEq
    have hcancel : toPoly (Dinv i) * toPoly (Dnode i) = 1 := by
      rw [← map_mul, mul_comm, hDinv i, map_one]
    calc
      MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C G)
          = s_el * v_el * (toPoly (Dinv i) * toPoly (Dnode i)) + s_el ^ 2 * W := by
            rw [hEq]; ring
      _ = s_el * (v_el + s_el * W) := by rw [hcancel]; ring
  choose W_s hW_s using hG_phi
  -- Step 4: Construct `L_{e,ℓ}` for every `p = (j, ℓ) ∈ expTriangle r h m` via Prop 3.2(iii).
  let Col := {p : ℕ × ℕ // p ∈ expTriangle r h m}
  have hL_ex : ∀ col : Col,
      ∃ L : MvPolynomial (Fin 3) K,
        L.IsHomogeneous (3 * (h - col.1.1)) ∧
        col.1.1 ≤ h ∧
        isIntegralSeries (MvPolynomial.aeval (thetaB κ N hN b) L) ∧
        (MvPolynomial.aeval (thetaB κ N hN b) L).coeff 0 = LaurentPolynomial.T (col.1.2 : ℤ) := by
    intro ⟨p, hp⟩
    rcases mem_expTriangle.mp hp with rfl | ⟨e, he1, heh, hp1, hlo, hhi⟩
    · refine ⟨1, ?_, le_refl h, ?_, ?_⟩
      · simpa using MvPolynomial.isHomogeneous_one (Fin 3) K
      · simpa using isIntegralSeries_one (κ := κ)
      · simp [HahnSeries.coeff_one, LaurentPolynomial.T_zero]
    · obtain ⟨L, hLhom, hLint, hL0⟩ :=
        prop3_2_iii_lift (κ := κ) hh he1 heh (le_of_lt hrm_gt) hlo hhi
      have hsub : h - p.1 = e := by omega
      refine ⟨L, by rwa [hsub], by dsimp only; omega, hLint, hL0⟩
  choose L_p hL_hom hL_le hL_int hL_coeff0 using hL_ex
  let F_p : Col → MvPolynomial (Fin 3) K := fun col => G ^ col.1.1 * L_p col
  have hF_hom : ∀ col : Col, (F_p col).IsHomogeneous (3 * h) := by
    intro col
    have h1 := (hGhom.pow col.1.1).mul (hL_hom col)
    have hdegEq : 3 * col.1.1 + 3 * (h - col.1.1) = 3 * h := by
      have := hL_le col; omega
    rwa [hdegEq] at h1
  let C_s : Col → Fin r → R_s := fun col i =>
    (v_el + s_el * W_s i) ^ col.1.1 *
      MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C (L_p col))
  have hF_phi : ∀ (col : Col) (i : Fin r),
      MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C (F_p col)) =
        s_el ^ col.1.1 * C_s col i := by
    intro col i
    simp only [F_p, C_s, map_mul, map_pow, hW_s i, mul_pow]
    ring
  -- Step 5: Divided-column matrix `M_s` over `Polynomial K`, specialized at `s = 0` then mod `t`.
  let rowExp : RowIdx r (fun _ => m) → (Fin 2 →₀ ℕ) :=
    fun row => Finsupp.single 0 row.2.1.2 + Finsupp.single 1 row.2.1.1
  have hrowExp_lt : ∀ row : RowIdx r (fun _ => m), rowExp row 0 + rowExp row 1 < m := by
    intro row
    have hlt : row.2.1.1 + row.2.1.2 < m := row.2.2
    have h0 : rowExp row 0 = row.2.1.2 := by simp [rowExp]
    have h1 : rowExp row 1 = row.2.1.1 := by simp [rowExp]
    omega
  let M_s : Matrix (RowIdx r (fun _ => m)) Col (Polynomial K) :=
    fun row col => truncCoeff (rowExp row) (hrowExp_lt row) (C_s col row.1)
  let ev0 : Polynomial K →+* K := Polynomial.evalRingHom 0
  let M_K : Matrix (RowIdx r (fun _ => m)) Col K := M_s.map ev0
  -- Evaluate `C_s col i` at `s = 0`: equals `v_K ^ j * evNode i (aeval B L_p)`.
  let v_K : TruncRing K m := truncMk K m (1 + MvPolynomial.X 1)
  have hC_ev0 : ∀ (col : Col) (i : Fin r),
      truncMap m ev0 (C_s col i) =
        v_K ^ col.1.1 * evNode i (MvPolynomial.aeval (thetaB κ N hN b) (L_p col)) := by
    intro col i
    have hcomp_ev0 : ∀ x : TruncRing K m, truncMap m ev0 (toPoly x) = x := by
      intro x
      apply truncRing_ext; intro α hα
      rw [truncCoeff_truncMap, truncCoeff_truncMap]
      simp [ev0]
    have hs0 : truncMap m ev0 s_el = 0 := by
      rw [truncMap_algebraMap]; simp [ev0]
    have hv0 : truncMap m ev0 v_el = v_K := by
      change truncMap m ev0 (truncMk (Polynomial K) m (1 + MvPolynomial.X 1)) = v_K
      rw [truncMap_mk, map_add, map_one, MvPolynomial.map_X]
    have hPhi0 : ∀ t : Fin 3, truncMap m ev0 (Phi_s i t) = Bnode i t := by
      intro t
      fin_cases t
      · change truncMap m ev0 (Phi_s i 0) = Bnode i 0
        simp only [Phi_s, Matrix.cons_val_zero, map_add, map_mul, hs0, zero_mul, add_zero,
          hcomp_ev0]
      · change truncMap m ev0 (Phi_s i 1) = Bnode i 1
        simp only [Phi_s, Matrix.cons_val_one, Matrix.cons_val_zero, hcomp_ev0]
      · change truncMap m ev0 (Phi_s i 2) = Bnode i 2
        simp only [Phi_s, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hcomp_ev0]
    have hL_ev0 : ∀ P : MvPolynomial (Fin 3) K,
        truncMap m ev0 (MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C P)) =
          evNode i (MvPolynomial.aeval (thetaB κ N hN b) P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes]
        rw [truncMap_algebraMap m ev0 (Polynomial.C c)]
        simp [ev0]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p t hp =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp, hPhi0 t, Bnode]
    simp only [C_s, map_mul, map_pow, map_add, hs0, zero_mul, add_zero, hv0, hL_ev0]
  -- Check integrality of `M_K` and identify its mod-`t` reduction `M_κ`.
  have hM_K_int_and_bar : ∀ (row : RowIdx r (fun _ => m)) (col : Col),
      isIntegralK (M_K row col) ∧
      (M_K row col).coeff 0 =
        ((MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam row.1)) ^ col.1.2 *
          (MvPolynomial.X (1 : Fin 2) + 1) ^ col.1.1).coeff (rowExp row) := by
    intro row col
    have hMK_eq : M_K row col =
        truncCoeff (rowExp row) (hrowExp_lt row)
          (v_K ^ col.1.1 * evNode row.1 (MvPolynomial.aeval (thetaB κ N hN b) (L_p col))) := by
      change ev0 (truncCoeff (rowExp row) (hrowExp_lt row) (C_s col row.1)) = _
      rw [← truncCoeff_truncMap, hC_ev0]
    -- Represent `v_K ^ j * evNode i (L(B))` by `((1 + X 1)^j * sum_β ...)`.
    let q_K : MvPolynomial (Fin 2) K :=
      ∑ β ∈ truncMonoms m,
        MvPolynomial.monomial β
          (if hβ : β 0 + β 1 < m then
            truncCoeff β hβ (evNode row.1 (MvPolynomial.aeval (thetaB κ N hN b) (L_p col)))
          else 0)
    have hq_K_eq : truncMk K m q_K =
        evNode row.1 (MvPolynomial.aeval (thetaB κ N hN b) (L_p col)) := by
      apply truncRing_ext; intro α hα
      simp only [q_K, truncCoeff_mk, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single α]
      · simp [hα]
      · intro β _ hne; simp [hne]
      · intro hnot; exact absurd (mem_truncMonoms.mpr hα) hnot
    have hMK_poly : M_K row col =
        ((1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ col.1.1 * q_K).coeff
          (rowExp row) := by
      rw [hMK_eq, ← hq_K_eq]
      change truncCoeff (rowExp row) (hrowExp_lt row)
        (truncMk K m ((1 + MvPolynomial.X 1) ^ col.1.1 * q_K)) = _
      rfl
    have hq_K_coeff : ∀ β : Fin 2 →₀ ℕ,
        isIntegralK (q_K.coeff β) ∧
        (q_K.coeff β).coeff 0 =
          if hβ : β 0 + β 1 < m then
            ((MvPolynomial.C (lam row.1) + MvPolynomial.X (0 : Fin 2)) ^ col.1.2).coeff β
          else 0 := by
      intro β
      have hcoeff : q_K.coeff β =
          if hβ : β 0 + β 1 < m then
            truncCoeff β hβ (evNode row.1 (MvPolynomial.aeval (thetaB κ N hN b) (L_p col)))
          else 0 := by
        simp only [q_K, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        by_cases hβ : β 0 + β 1 < m
        · rw [Finset.sum_eq_single β]
          · simp [hβ]
          · intro γ _ hne; simp [hne]
          · intro hnot; exact absurd (mem_truncMonoms.mpr hβ) hnot
        · rw [dite_eq_right_iff.mpr (fun h => absurd h hβ), Finset.sum_eq_zero]
          intro γ hγ
          have hne : γ ≠ β := fun h => hβ (h ▸ mem_truncMonoms.mp hγ)
          simp [hne]
      rw [hcoeff]
      split_ifs with hβ
      · refine ⟨isIntegralK_truncCoeff_evalLSeriesAtNode hm (lam row.1) (hlam row.1)
          (hL_int col) β hβ, ?_⟩
        rw [coeff_zero_truncCoeff_evalLSeriesAtNode, hL_coeff0 col,
          evalLaurentAtNode_T_nat hm (lam row.1) (hlam row.1) col.1.2, truncCoeff_mk]
      · exact ⟨fun d _ => by simp, by simp⟩
    have hv_pow_coeff : ∀ (j : ℕ) (γ : Fin 2 →₀ ℕ),
        isIntegralK (((1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ j).coeff γ) ∧
        (((1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ j).coeff γ).coeff 0 =
          ((1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) κ) ^ j).coeff γ := by
      intro j γ
      have hmap : (1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K) ^ j =
          MvPolynomial.map (HahnSeries.C : κ →+* K)
            ((1 + MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) κ) ^ j) := by
        symm; rw [map_pow, map_add, map_one, MvPolynomial.map_X]
      rw [hmap, MvPolynomial.coeff_map]
      refine ⟨fun d hd => ?_, ?_⟩
      · change (HahnSeries.single (0 : ℤ) _).coeff d = 0
        rw [HahnSeries.coeff_single]; split_ifs with h0 <;> [omega; rfl]
      · change (HahnSeries.single (0 : ℤ) _).coeff 0 = _
        simp
    rw [hMK_poly, MvPolynomial.coeff_mul]
    refine ⟨?_, ?_⟩
    · intro d hd
      rw [HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero
      intro x _
      exact (IntegralK κ).mul_mem (hv_pow_coeff col.1.1 x.1).1 (hq_K_coeff x.2).1 d hd
    · rw [HahnSeries.coeff_sum]
      have hcomm : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam row.1)) ^ col.1.2 *
            (MvPolynomial.X (1 : Fin 2) + 1) ^ col.1.1 =
          (1 + MvPolynomial.X (1 : Fin 2)) ^ col.1.1 *
            (MvPolynomial.C (lam row.1) + MvPolynomial.X (0 : Fin 2)) ^ col.1.2 := by ring
      rw [hcomm, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      have h0 : x.1 0 + x.2 0 = rowExp row 0 := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hx
      have h1 : x.1 1 + x.2 1 = rowExp row 1 := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hx
      have hx2 : x.2 0 + x.2 1 < m := by have := hrowExp_lt row; omega
      have hmul0 : (((1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ col.1.1).coeff x.1 *
          q_K.coeff x.2).coeff 0 =
          (((1 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ col.1.1).coeff x.1).coeff 0 *
          (q_K.coeff x.2).coeff 0 :=
        (coeff0Hom κ).map_mul ⟨_, (hv_pow_coeff col.1.1 x.1).1⟩ ⟨_, (hq_K_coeff x.2).1⟩
      rw [hmul0, (hv_pow_coeff col.1.1 x.1).2, (hq_K_coeff x.2).2,
        dite_eq_left_iff.mpr (fun h => absurd hx2 h)]
  -- Step 6: Lift `M_K` to `IntegralK κ`, apply `prop2_3_ii`, extract nonzero minor `J(s) ≠ 0`.
  let M_int : Matrix (RowIdx r (fun _ => m)) Col (IntegralK κ) :=
    fun row col => ⟨M_K row col, (hM_K_int_and_bar row col).1⟩
  let M_κ : Matrix (RowIdx r (fun _ => m)) Col κ := M_int.map (coeff0Hom κ)
  have hM_κ_inj : ∀ c : Col → κ, M_κ.mulVec c = 0 → c = 0 := by
    intro c hc
    let cFull : ℕ × ℕ → κ := fun p => if hp : p ∈ expTriangle r h m then c ⟨p, hp⟩ else 0
    have hvan : ∀ (i : Fin r) (a b' : ℕ), a + b' < m →
        (MvPolynomial.aeval
          ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i), MvPolynomial.X (1 : Fin 2) + 1]
          (∑ p ∈ expTriangle r h m,
            MvPolynomial.C (cFull p) * (MvPolynomial.X (0 : Fin 2)) ^ p.2 *
              (MvPolynomial.X (1 : Fin 2)) ^ p.1)).coeff
          (Finsupp.single 0 b' + Finsupp.single 1 a) = 0 := by
      intro i a b' hab
      let row : RowIdx r (fun _ => m) := ⟨i, ⟨(a, b'), hab⟩⟩
      have hrow := congrFun hc row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [map_sum, MvPolynomial.coeff_sum]
      have hsumEq : ∑ p ∈ expTriangle r h m,
          (MvPolynomial.aeval
            ![MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (lam i), MvPolynomial.X (1 : Fin 2) + 1]
            (MvPolynomial.C (cFull p) * (MvPolynomial.X (0 : Fin 2)) ^ p.2 *
              (MvPolynomial.X (1 : Fin 2)) ^ p.1)).coeff (rowExp row) =
          ∑ col : Col, M_κ row col * c col := by
        rw [← Finset.sum_coe_sort (expTriangle r h m)]
        refine Finset.sum_congr rfl fun col _ => ?_
        simp only [cFull, col.2, ↓reduceDIte, map_mul, map_pow, MvPolynomial.aeval_C,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, AddMonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, smul_eq_mul]
        have hMK_entry : M_κ row col = (M_K row col).coeff 0 := rfl
        rw [hMK_entry, (hM_K_int_and_bar row col).2, mul_comm]
      exact hsumEq.trans hrow
    have hzero := prop2_3_ii hr hh hm hdeg lam hinj hlam cFull hvan
    ext col
    have := hzero col.1 col.2
    simpa [cFull, col.2] using this
  obtain ⟨rowSel, hdet_κ⟩ := exists_nonsingular_submatrix_of_mulVec_inj M_κ hM_κ_inj
  have hdet_s_ne : (M_s.submatrix rowSel id).det ≠ 0 := by
    intro h0
    have hK0 : (M_K.submatrix rowSel id).det = 0 := by
      change (ev0.mapMatrix (M_s.submatrix rowSel id)).det = 0
      rw [← RingHom.map_det, h0, map_zero]
    have hint0 : (M_int.submatrix rowSel id).det = 0 := by
      apply Subtype.ext
      change (IntegralK κ).subtype (M_int.submatrix rowSel id).det = 0
      rw [RingHom.map_det]
      exact hK0
    apply hdet_κ
    change ((coeff0Hom κ).mapMatrix (M_int.submatrix rowSel id)).det = 0
    rw [← RingHom.map_det, hint0, map_zero]
  -- Step 7: Pass to `E = RatFunc K`, multiply columns by `s^j ≠ 0`, deduce injectivity on `S_{3h}`.
  let polyToE : Polynomial K →+* E := algebraMap (Polynomial K) E
  let M_E : Matrix (RowIdx r (fun _ => m)) Col E := M_s.map polyToE
  have hdet_E_ne : (M_E.submatrix rowSel id).det ≠ 0 := by
    change (polyToE.mapMatrix (M_s.submatrix rowSel id)).det ≠ 0
    rw [← RingHom.map_det]
    intro h0
    exact hdet_s_ne (IsFractionRing.injective (Polynomial K) E (by simpa [polyToE] using h0))
  have hM_E_inj : ∀ c : Col → E, M_E.mulVec c = 0 → c = 0 :=
    mulVec_inj_of_submatrix_det_ne_zero M_E rowSel hdet_E_ne
  let Phi_E : Fin r → Fin 3 → TruncRing E m :=
    fun i t => truncMap m polyToE (Phi_s i t)
  let F_E : Col → MvPolynomial (Fin 3) E :=
    fun col => MvPolynomial.map (algebraMap K E) (F_p col)
  have hF_E_hom : ∀ col : Col, (F_E col).IsHomogeneous (3 * h) :=
    fun col => (hF_hom col).map (algebraMap K E)
  have hsE_ne : polyToE Polynomial.X ≠ 0 := by
    intro h0
    exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial K) E
      (by rw [map_zero]; exact h0))
  have hFE_eval : ∀ (col : Col) (i : Fin r),
      MvPolynomial.aeval (Phi_E i) (F_E col) =
        (algebraMap E (TruncRing E m) (polyToE Polynomial.X)) ^ col.1.1 *
          truncMap m polyToE (C_s col i) := by
    intro col i
    have hmap_eval : ∀ P : MvPolynomial (Fin 3) K,
        MvPolynomial.aeval (Phi_E i) (MvPolynomial.map (algebraMap K E) P) =
          truncMap m polyToE (MvPolynomial.aeval (Phi_s i) (MvPolynomial.map Polynomial.C P)) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
          truncMap_algebraMap]
        congr 1
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p t hp =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hp, Phi_E]
    rw [hmap_eval (F_p col), hF_phi col i, map_mul, map_pow, truncMap_algebraMap]
  -- Linear independence of `(fun i => aeval (Phi_E i) (F_E col))` over `E`.
  have hFE_li : LinearIndependent E (fun col : Col =>
      fun i : Fin r => MvPolynomial.aeval (Phi_E i) (F_E col)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c' : Col → E := fun col => c col * (polyToE Polynomial.X) ^ col.1.1
    have hmul0 : M_E.mulVec c' = 0 := by
      ext row
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hi := congrFun hc row.1
      have hcoef := congrArg (truncCoeff (rowExp row) (hrowExp_lt row)) hi
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, map_sum, map_smul, map_zero,
        smul_eq_mul] at hcoef
      rw [← hcoef]
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hFE_eval col row.1, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul]
      have hME : M_E row col = truncCoeff (rowExp row) (hrowExp_lt row)
          (truncMap m polyToE (C_s col row.1)) := by
        change polyToE (truncCoeff (rowExp row) (hrowExp_lt row) (C_s col row.1)) = _
        exact (truncCoeff_truncMap polyToE (rowExp row) (hrowExp_lt row) (C_s col row.1)).symm
      rw [hME]
      simp only [c']; ring
    have hc'0 := hM_E_inj c' hmul0
    intro col
    have := congrFun hc'0 col
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hsE_ne)
  -- Since `|Col| = |MonomIdx (3*h)| = dim_E S_{3h}(E)`, `f ↦ (aeval (Phi_E i) f)_i` is injective.
  have hPhi_inj : ∀ f : MvPolynomial (Fin 3) E, f.IsHomogeneous (3 * h) →
      (∀ i : Fin r, MvPolynomial.aeval (Phi_E i) f = 0) → f = 0 := by
    have : Nonempty Col := ⟨⟨(h, 0), mem_expTriangle.mpr (Or.inl rfl)⟩⟩
    exact inj_of_eval_li (by simpa [Col] using card_expTriangle hh (le_of_lt hrm_gt))
      Phi_E F_E hF_E_hom hFE_li
  -- Step 8: Define witness points `Q_i ∈ U_2(E)` and apply `aeval_eq_pow_mul_translateDehom`
  -- + `truncComp` + `lemma2_1_specialization`.
  have hPhi2_const_ne : ∀ i : Fin r, truncConst hm (Phi_E i 2) ≠ 0 := by
    intro i h0
    have hPhi2 : Phi_E i 2 = truncMap m (algebraMap K E) (Bnode i 2) := by
      apply truncRing_ext; intro α hα
      simp only [Phi_E, Phi_s, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        toPoly, truncCoeff_truncMap]
      rfl
    rw [hPhi2, truncConst_eq_truncCoeff_zero hm, truncCoeff_truncMap,
      ← truncConst_eq_truncCoeff_zero hm] at h0
    exact hB2_node_ne i ((map_eq_zero_iff (algebraMap K E) (RingHom.injective _)).mp h0)
  let wInv : Fin r → TruncRing E m := fun i => truncInv hm (Phi_E i 2)
  have hwInv : ∀ i : Fin r, Phi_E i 2 * wInv i = 1 :=
    fun i => mul_truncInv hm (hPhi2_const_ne i)
  let Q : Fin r → E × E := fun i =>
    (truncConst hm (Phi_E i 0 * wInv i), truncConst hm (Phi_E i 1 * wInv i))
  have hwitness : ∀ f : MvPolynomial (Fin 3) E, f.IsHomogeneous (3 * h) →
      (∀ i : Fin r, hasMultGe (Q i).1 (Q i).2 m f) → f = 0 := by
    intro f hf hmult
    apply hPhi_inj f hf
    intro i
    have hPhi_eq : Phi_E i = ![Phi_E i 0, Phi_E i 1, Phi_E i 2] := by
      ext t; fin_cases t <;> rfl
    rw [hPhi_eq, aeval_eq_pow_mul_translateDehom hf (Phi_E i 0) (Phi_E i 1) (Phi_E i 2) (wInv i)
      (hwInv i) (Q i).1 (Q i).2]
    have ha0 : truncConst hm (Phi_E i 0 * wInv i - algebraMap E (TruncRing E m) (Q i).1) = 0 := by
      rw [map_sub, truncConst_algebraMap]; exact sub_self _
    have hb0 : truncConst hm (Phi_E i 1 * wInv i - algebraMap E (TruncRing E m) (Q i).2) = 0 := by
      rw [map_sub, truncConst_algebraMap]; exact sub_self _
    rw [← truncComp_mk hm _ _ ha0 hb0]
    have hmem : translateDehom (Q i).1 (Q i).2 f ∈ truncIdeal E m := fun α hα => hmult i α hα
    have hmk0 : truncMk E m (translateDehom (Q i).1 (Q i).2 f) = 0 := by
      rw [truncMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    rw [hmk0, map_zero, mul_zero]
  exact lemma2_1_specialization (k := k) (L := E) (3 * h) r (fun _ => m) Q hwitness

/-- **Theorem 1.2 (Strict Nagata inequality, integer form)**:
For any field `k` of arbitrary characteristic and any integer `r ≥ 10`, every nonzero homogeneous
form `f ∈ S_d(F̄)` of degree `d ≥ 1` satisfies `(∑_{i=1}^r mult_{P_i}(f))^2 < r * d^2` at the
geometric generic `r`-tuple `P_1, ..., P_r ∈ ℙ²(F̄)`. -/
theorem theorem1_2_strict_nagata_sq (k : Type*) [Field k] {r d : ℕ}
    (hr : 10 ≤ r) (hd : 0 < d) {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)}
    (hf : f.IsHomogeneous d) (hfne : f ≠ 0) :
    (∑ i : Fin r, mult (genericPoints k r i).1 (genericPoints k r i).2 f) ^ 2 < r * d ^ 2 := by
  have hStep1 : ∀ d' m' : ℕ, 0 < d' → 0 < m' → d' ^ 2 ≤ r * m' ^ 2 →
      ∀ g : MvPolynomial (Fin 3) (GenericAlgClosure k r), g.IsHomogeneous d' →
        (∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m' g) →
        g = 0 := by
    intro d' m' hd' hm' hbound g hg hmult
    exact thm1_2_step1_equal_mult
      (fun h m hh hm hdeg => proposition4_1_equal_mult_3h k hr hh hm hdeg)
      hd' hm' hbound hg hmult
  exact thm1_2_step2_unequal_mult hr hStep1 hd hf hfne

/-- **Theorem 1.2 (Strict Nagata inequality, real square-root form)**:
`∑_{i=1}^r mult_{P_i}(f) < d * √r`. -/
theorem theorem1_2_strict_nagata (k : Type*) [Field k] {r d : ℕ}
    (hr : 10 ≤ r) (hd : 0 < d) {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)}
    (hf : f.IsHomogeneous d) (hfne : f ≠ 0) :
    ((∑ i : Fin r, mult (genericPoints k r i).1 (genericPoints k r i).2 f : ℕ) : ℝ) <
      (d : ℝ) * Real.sqrt r :=
  real_sqrt_of_sq_lt (theorem1_2_strict_nagata_sq k hr hd hf hfne)

/-- **Theorem 1.2 (Equal-multiplicity corollary)**:
If `f ∈ S_d(F̄)` is nonzero of degree `d ≥ 1` and `mult_{P_i}(f) ≥ m` for all `1 ≤ i ≤ r`
with `r ≥ 10` and `m ≥ 1`, then `m * √r < d`. -/
theorem theorem1_2_equal_mult (k : Type*) [Field k] {r d m : ℕ}
    (hr : 10 ≤ r) (hd : 0 < d) {f : MvPolynomial (Fin 3) (GenericAlgClosure k r)}
    (hf : f.IsHomogeneous d) (hfne : f ≠ 0)
    (hmult : ∀ i : Fin r, hasMultGe (genericPoints k r i).1 (genericPoints k r i).2 m f) :
    (m : ℝ) * Real.sqrt r < (d : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, zero_mul]
    exact_mod_cast hd
  · have hrm_sq : r * m ^ 2 < d ^ 2 := by
      by_contra hle
      push Not at hle
      exact hfne (thm1_2_step1_equal_mult
        (fun h' m' hh' hm' hdeg => proposition4_1_equal_mult_3h k hr hh' hm' hdeg)
        hd hm hle hf hmult)
    have hreal : ((r : ℝ) * (m : ℝ) ^ 2) < (d : ℝ) ^ 2 := by exact_mod_cast hrm_sq
    have hsq_eq : ((m : ℝ) * Real.sqrt r) ^ 2 = (r : ℝ) * (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [sq_nonneg ((d : ℝ) - (m : ℝ) * Real.sqrt r),
      mul_nonneg (Nat.cast_nonneg m) (Real.sqrt_nonneg r)]

end MainTheorem

end NagataElementary
