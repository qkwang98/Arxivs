import Std

/-!
Recovery of the oriented label from the two numerical counts in §9.3.
Lean 4.19.0 and Std suffice. All numerical inputs are variables, including q ≥ 2.
The displayed formulae for the counts are hypotheses of the implication.
There is no formalisation here of the geometry of the slice or of Haar measure.
-/

namespace Hitchin.Counts

/-- A block factor lies in [q^r, q^(r+1)), even for equal blocks and q = 2. -/
theorem block_bounds (q r s : Nat) (hq : 2 ≤ q) (order : s ≤ r) :
    q ^ r ≤ q ^ r + q ^ s - 1 ∧ q ^ r + q ^ s - 1 < q ^ (r+1) := by
  have hs : 0 < q ^ s := Nat.pow_pos (by omega)
  have hsr := Nat.pow_le_pow_right (n := q) (by omega) order
  have hdouble := Nat.mul_le_mul_left (q ^ r) hq
  rw [Nat.pow_succ]
  omega

/-- Moving from (r,s) to (u,v) with r+s=u+v and s<v decreases the factor. -/
theorem block_decreases (q r s u v : Nat) (hq : 2 ≤ q)
    (hr : s ≤ r) (hu : v ≤ u) (same : r+s = u+v) (move : s < v) :
    q ^ u + q ^ v - 1 < q ^ r + q ^ s - 1 := by
  have left := (block_bounds q u v hq hu).2
  have right := (block_bounds q r s hq hr).1
  have mid := Nat.pow_le_pow_right (n := q) (i := u+1) (j := r) (by omega) (by omega)
  omega

/-- The depth-three expression for positive labels, with N=T+g. -/
def third (q N g T k : Nat) : Nat :=
  q ^ (N+g) * (q ^ (T-k) + q ^ (k-1) - 1)

theorem third_decreases (q N g T i j : Nat) (hq : 2 ≤ q)
    (hi : 0 < i) (hij : i < j) (hj : 2*j ≤ T+1) :
    third q N g T j < third q N g T i := by
  unfold third
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by omega))
  exact block_decreases q (T-i) (i-1) (T-j) (j-1) hq
    (by omega) (by omega) (by omega) (by omega)

/-- Every positive label gives a strictly smaller C₃ than the zero label. -/
theorem third_below_zero (q N g T i : Nat) (hq : 2 ≤ q)
    (dim : N = T+g) (hi : 0 < i) (upper : 2*i ≤ T+1) :
    third q N g T i < q ^ (2*N) := by
  have bound := (block_bounds q (T-i) (i-1) hq (by omega)).2
  have h := Nat.pow_le_pow_right (n := q) (i := T-i+1) (j := T) (by omega) (by omega)
  rw [show 2*N = (N+g)+T by omega, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le bound h) (Nat.pow_pos (by omega))

/-- No value of C₃ is needed for negative k. The inequality is the orientation
condition k ≤ (n−1)(g−1), expressed using T = 2(n−1)(g−1)−1. -/
def MatchesCounts (q N g T : Nat) (k : Int) (C₂ C₃ : Nat) : Prop :=
  2*k ≤ (T : Int) + 1 ∧
  C₂ = q ^ (N + (-k).toNat) ∧
  (k = 0 → C₃ = q ^ (2*N)) ∧
  (0 < k → C₃ = third q N g T k.toNat)

/-- No two oriented labels in increasing order give the same counts. -/
theorem exclude_increasing (q N g T C₂ C₃ : Nat) (i j : Int)
    (hq : 2 ≤ q) (dim : N = T+g)
    (a : MatchesCounts q N g T i C₂ C₃) (b : MatchesCounts q N g T j C₂ C₃) :
    ¬ i < j := by
  intro lt
  obtain ⟨_, ai, a0, ap⟩ := a
  obtain ⟨bj, b2, _, bp⟩ := b
  have same := (Nat.pow_le_pow_iff_right (a := q) (by omega)).mp
    (show q ^ (N + (-i).toNat) ≤ q ^ (N + (-j).toNat) by omega)
  have c := bp (by omega)
  by_cases zero : i = 0
  · have := a0 zero
    have bound := third_below_zero q N g T j.toNat hq dim (by omega) (by omega)
    omega
  · have := ap (by omega)
    have bound := third_decreases q N g T i.toNat j.toNat hq (by omega) (by omega) (by omega)
    omega

/-- Injectivity for all integer k in the oriented range, for fixed q,N,g,T. -/
theorem recover_label (q N g T C₂ C₃ : Nat) (i j : Int)
    (hq : 2 ≤ q) (dim : N = T+g)
    (a : MatchesCounts q N g T i C₂ C₃) (b : MatchesCounts q N g T j C₂ C₃) :
    i = j := by
  have h := exclude_increasing q N g T C₂ C₃ i j hq dim a b
  have h' := exclude_increasing q N g T C₂ C₃ j i hq dim b a
  omega

/-- The actual dimensions in §9.3 satisfy the identity used above. -/
theorem dimension_identity (n g : Nat) (hn : 3 ≤ n) (hg : 2 ≤ g) :
    (2*n-1)*(g-1) = (2*(n-1)*(g-1)-1)+g := by
  have h : 0 < 2*(n-1)*(g-1) := Nat.mul_pos (by omega) (by omega)
  rw [show 2*n-1 = 2*(n-1)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- Fixed-rank, fixed-genus version, including the nonpositive range. -/
theorem recover_at_rank_genus (n g q C₂ C₃ : Nat) (i j : Int)
    (hn : 3 ≤ n) (hg : 2 ≤ g) (hq : 2 ≤ q)
    (a : MatchesCounts q ((2*n-1)*(g-1)) g (2*(n-1)*(g-1)-1) i C₂ C₃)
    (b : MatchesCounts q ((2*n-1)*(g-1)) g (2*(n-1)*(g-1)-1) j C₂ C₃) :
    i = j :=
  recover_label q _ g _ C₂ C₃ i j hq (dimension_identity n g hn hg) a b

/-- For n ≥ 4 and k ≤ 0 the equations have order at least three. Consequently
all lifts reducing to zero at depths two and three are allowed. This definition
records both numerical formulas, including the one unused in MatchesCounts. -/
def lowPair (n g q : Nat) (k : Int) : Nat × Nat :=
  let D := (2*n-1)*(g-1) + (-k).toNat
  (q^D, q^(2*D))

set_option exponentiation.threshold 512 in
/-- Fixed (n,g) = (4,3). Even two different prime powers of the same prime
can give equal counts for different stable labels if q is not supplied. -/
theorem varying_q_collision (ℓ : Nat) (hℓ : 2 ≤ ℓ) :
    2 ≤ ℓ^14 ∧ ℓ^14 < ℓ^15 ∧
    lowPair 4 3 (ℓ^15) 0 = (ℓ^210, ℓ^420) ∧
    lowPair 4 3 (ℓ^14) (-1) = (ℓ^210, ℓ^420) := by
  have qmin := Nat.le_trans hℓ (Nat.le_pow (b := 14) (by decide))
  have grows := (Nat.pow_lt_pow_iff_right (a := ℓ) (by omega)).mpr
    (show (14 : Nat) < 15 by decide)
  refine ⟨qmin, grows, ?_, ?_⟩
  · change ((ℓ^15)^14, (ℓ^15)^28) = _
    rw [← Nat.pow_mul, ← Nat.pow_mul]
  · change ((ℓ^14)^15, (ℓ^14)^30) = _
    rw [← Nat.pow_mul, ← Nat.pow_mul]

#print axioms block_bounds
#print axioms block_decreases
#print axioms third_decreases
#print axioms third_below_zero
#print axioms exclude_increasing
#print axioms recover_label
#print axioms dimension_identity
#print axioms recover_at_rank_genus
#print axioms varying_q_collision

end Hitchin.Counts
