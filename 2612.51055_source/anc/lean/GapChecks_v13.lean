import Std

/-!
Arithmetic of the order on specialisations in §4, Lean 4.19.0.
Translate an interval b < j < L to 0 < j < n+1, where n = L-b-1.
Thus index 0 is b, index n+1 is L, and n = 0 is an empty gap.
d and d' are special and generic degrees. The sequence r records losses.
The geometric origin of the second difference and the torsion inequality
is outside the scope of this file. They appear as explicit hypotheses.
-/

namespace Hitchin.Gap

abbrev Seq := Nat → Int
def tail (f : Seq) : Seq := fun j => f (j + 1)

/-- Sum of degrees at 1,...,n. -/
def D : Nat → Seq → Int
  | 0, _ => 0
  | n+1, d => d 1 + D n (tail d)

/-- Weighted sum of degrees, with weights n,...,1 from left to right. -/
def W : Nat → Seq → Int
  | 0, _ => 0
  | n+1, d => ((n : Int)+1) * d 1 + W n (tail d)

def Differences (n : Nat) (r d d' : Seq) : Prop :=
  ∀ i, i < n → d' (i+1) - d (i+1) = -2 * r (i+1) + r i + r (i+2)

theorem tail_diff {n : Nat} {r d d' : Seq} (h : Differences (n+1) r d d') :
    Differences n (tail r) (tail d) (tail d') := by
  intro i hi
  exact h (i+1) (by omega)

/-- First telescoping identity, with no sign or endpoint assumptions. -/
theorem telescope_D {n : Nat} {r d d' : Seq} (h : Differences n r d d') :
    D n d' - D n d = r 0 - r 1 - r n + r (n+1) := by
  induction n generalizing r d d' with
  | zero => simp [D]; omega
  | succ n ih =>
    have t := ih (tail_diff h)
    have a := h 0 (by omega)
    simp only [D, tail, Nat.zero_add, show (1:Nat)+1=2 from rfl] at a t ⊢
    omega

/-- Second telescoping identity, again valid for arbitrary integral data. -/
theorem telescope_W {n : Nat} {r d d' : Seq} (h : Differences n r d d') :
    W n d' - W n d = (n : Int)*r 0 - ((n : Int)+1)*r 1 + r (n+1) := by
  induction n generalizing r d d' with
  | zero => simp [W]; omega
  | succ n ih =>
    have t := ih (tail_diff h)
    have a := congrArg (fun z : Int => ((n : Int)+1)*z) (h 0 (by omega))
    simp only [W, tail, Nat.zero_add, show (1:Nat)+1=2 from rfl, Int.natCast_succ, Int.mul_sub, Int.mul_add, Int.add_mul,
      Int.one_mul, show ∀ v : Int, -2*v = -(v+v) by intro v; omega, Int.mul_neg] at a t ⊢
    omega

/-- One gap, with the torsion estimate required only when its upper loss
    vanishes. Nonnegativity at the two relevant indices is sufficient. -/
structure Interval where
  n : Nat
  r : Seq
  d : Seq
  d' : Seq
  diff : Differences n r d d'
  lower : 0 ≤ r 0
  last : 0 ≤ r n
  torsion : r (n+1) = 0 → D n d' ≤ D n d - r n

namespace Interval

def earlier (g : Interval) : Prop :=
  D g.n g.d' < D g.n g.d ∨
  (D g.n g.d' = D g.n g.d ∧ W g.n g.d' < W g.n g.d)

def tied (g : Interval) : Prop :=
  D g.n g.d' = D g.n g.d ∧ W g.n g.d' = W g.n g.d

def boundaryZeros (g : Interval) : Prop :=
  g.r 0 = 0 ∧ g.r 1 = 0 ∧ g.r g.n = 0 ∧ g.r (g.n+1) = 0

/-- Equality of the unweighted sums forces the final interior loss to
    vanish. The difference of the weighted sums is minus the lower loss. -/
theorem first_tie (g : Interval) (top : g.r (g.n+1) = 0)
    (hd : D g.n g.d' = D g.n g.d) :
    g.r g.n = 0 ∧ g.r 0 = g.r 1 ∧ W g.n g.d' - W g.n g.d = -g.r 0 := by
  have h := g.torsion top
  have t := telescope_D g.diff
  have z := g.last
  have b : g.r 0 = g.r 1 := by omega
  have w := telescope_W g.diff
  rw [Int.add_mul, Int.one_mul, ← b] at w
  omega

/-- The single-gap comparison includes n = 0 without a positivity condition. -/
theorem step (g : Interval) (top : g.r (g.n+1) = 0) :
    g.earlier ∨ (g.tied ∧ g.boundaryZeros) := by
  have h := g.torsion top
  have z := g.last
  have b := g.lower
  by_cases hd : D g.n g.d' = D g.n g.d
  · obtain ⟨u,v,w⟩ := g.first_tie top hd
    unfold earlier tied boundaryZeros
    omega
  · exact Or.inl (Or.inl (by omega))

theorem empty_gap (g : Interval) (empty : g.n = 0) (top : g.r (g.n+1) = 0) :
    g.tied ∧ g.boundaryZeros := by
  have eq : D g.n g.d' = D g.n g.d := by rw [empty, D, D]
  have wall := g.first_tie top eq
  rw [empty] at wall top
  unfold tied boundaryZeros
  simp only [empty, D, W, Nat.zero_add] at wall top ⊢
  exact ⟨⟨trivial, trivial⟩, wall.1, top, wall.1, top⟩

end Interval

/-- Read from largest occupied length downwards. The upper loss of
    each gap is the lower loss of the preceding gap. -/
def linked : List Interval → Int → Prop
  | [], _ => True
  | g::gs, x => g.r (g.n+1) = x ∧ linked gs (g.r 0)

def tupleEarlier : List Interval → Prop
  | [] => False
  | g::gs => g.earlier ∨ (g.tied ∧ tupleEarlier gs)

/-- For any finite chain of adjacent gaps the generic tuple is earlier,
    or all pairs agree and every endpoint loss vanishes. -/
theorem triangular (gs : List Interval) (chain : linked gs 0) :
    tupleEarlier gs ∨ (∀ g ∈ gs, g.tied ∧ g.boundaryZeros) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨top, rest⟩ := chain
    rcases g.step top with early | ⟨eq, zeros⟩
    · exact Or.inl (Or.inl early)
    · rw [zeros.1] at rest
      rcases ih rest with e | done
      · exact Or.inl (Or.inr ⟨eq, e⟩)
      · exact Or.inr (List.forall_mem_cons.mpr ⟨⟨eq, zeros⟩, done⟩)

/-- Equality of all gap pairs forces zero loss at all occupied lengths. -/
theorem tied_losses (gs : List Interval) (chain : linked gs 0)
    (eq : ∀ g ∈ gs, g.tied) : ∀ g ∈ gs, g.boundaryZeros := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨top, rest⟩ := chain
    obtain ⟨h, eqs⟩ := List.forall_mem_cons.mp eq
    obtain ⟨hd, hw⟩ := h
    obtain ⟨u,v,w⟩ := g.first_tie top hd
    have z : g.r 0 = 0 := by omega
    rw [z] at rest
    exact List.forall_mem_cons.mpr ⟨⟨z, v.symm.trans z, u, top⟩, ih rest eqs⟩

/-- Degrees of the j-th kernel quotient minus the next, with a common
    correction c(j) for the canonical twist. j starts at one. -/
def label (k c : Seq) (j : Nat) : Int :=
  (k j - k (j-1)) - (k (j+1) - k j) + c j

/-- The degree definitions imply the second difference. -/
theorem from_kernel_degrees (n : Nat) (k k' c : Seq) :
    Differences n (fun i => k i - k' i) (label k c) (label k' c) := by
  intro i _
  simp only [label, Nat.add_sub_cancel, show i+1+1 = i+2 from rfl]
  omega

end Hitchin.Gap

#print axioms Hitchin.Gap.tail_diff
#print axioms Hitchin.Gap.telescope_D
#print axioms Hitchin.Gap.telescope_W
#print axioms Hitchin.Gap.Interval.first_tie
#print axioms Hitchin.Gap.Interval.step
#print axioms Hitchin.Gap.Interval.empty_gap
#print axioms Hitchin.Gap.triangular
#print axioms Hitchin.Gap.tied_losses
#print axioms Hitchin.Gap.from_kernel_degrees
