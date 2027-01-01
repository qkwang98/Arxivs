import HitchinChecks_v13
import CountChecks_v13
import CountDepth

/-!
Numerical translations of (1.3) and (9.4), with manuscript variables.
The input in (1.3) is ν. The index used internally by numericalM is k.
The count is for the monomial order problem. No field or geometric slice
has been introduced into Lean.
-/

namespace Hitchin.Paper
open Hitchin.Depth
open Hitchin.Counts

/-- The whole right hand side of (1.3), using Pascal binomials. -/
theorem equation_1_3 (n g : Nat) (ν : Int) :
    let k := ν - ((g : Int) - 1)
    let m := n-1
    let T := 2*m*(g-1)-1
    numericalM n g k = n^g * sumN (T+1) (fun j =>
      bin T j * m ^ (max ((j : Int)-k) (k-1-j)).toNat) := by
  dsimp only [numericalM]
  rw [explicit_sum]

/-- Exact values for the second and third depths, for arbitrary block sizes. -/
theorem depth_two (q g r s n : Nat) (hq : 2 ≤ q) (hn : 3 ≤ n) :
    count q g r s 2 (ceilDiv 2 n) = q^((1+r+s)+g) := by
  have c : ceilDiv 2 n = 1 := by
    have := ceilDiv_bound 2 n (by decide) (by omega)
    omega
  rw [depth_identity q g r s 2 n hq (by decide) hn, c]
  simp [cleared, side, sumTo, ge]
  simp only [Nat.pow_add]
  ac_rfl

theorem depth_three (q g r s n : Nat) (hq : 2 ≤ q) (hn : 3 ≤ n) :
    count q g r s 3 (ceilDiv 3 n) =
       q^((1+r+s)+g+g) * (q^r+q^s-1) := by
  have c : ceilDiv 3 n = 1 := by
    have h := (ceilDiv_bound 3 n (by decide) (by omega)).1
    have k : ceilDiv 3 n ≤ 1 := by
      unfold ceilDiv
      rw [Nat.div_le_iff_le_mul (by omega)]
      omega
    omega
  rw [depth_identity q g r s 3 n hq (by decide) hn, c]
  simp [cleared, side, sumTo, ge]
  have rp : 0 < q^r := Nat.pow_pos (by omega)
  have sp : 0 < q^s := Nat.pow_pos (by omega)
  have tot : q^r + q^s - 1 = 1+(q^r-1)+(q^s-1) := by omega
  rw [show r+(1+s)=1+r+s by omega, show s+(1+r)=1+r+s by omega,
    show 1+r+s+g+g = g*2+(1+r+s) by omega, tot,
    Nat.pow_add q (g*2) (1+r+s), Nat.mul_assoc]
  simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm (q^r-1), Nat.mul_comm (q^s-1)]

/-- The orientation condition ties r and s to the geometric indices. -/
theorem count_hypotheses (q g n k : Nat) (hq : 2 ≤ q) (hg : 2 ≤ g) (hn : 3 ≤ n)
    (hk : 1 ≤ k) (ho : k ≤ (n-1)*(g-1)) :
    let T := 2*(n-1)*(g-1)-1
    let r := T-k
    let s := k-1
    let N := (2*n-1)*(g-1)
    MatchesCounts q N g T (k : Int)
      (count q g r s 2 (ceilDiv 2 n)) (count q g r s 3 (ceilDiv 3 n)) := by
  intro T r s N
  have id : N = T+g := dimension_identity n g hn hg
  have orient : 2*k ≤ T+1 := by
    unfold T
    rw [Nat.mul_assoc]
    omega
  have bl : 1+r+s = T := by unfold r s; omega
  rw [depth_two q g r s n hq hn, depth_three q g r s n hq hn, bl, ←id]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [show (-(k:Int)).toNat = 0 by omega, Nat.add_zero]
  · intro z
    omega
  · intro _
    rfl

/-- The two independently enumerated counts determine any positive oriented
label uniquely among all labels matching the v14 hypotheses, even negative ones. -/
theorem identify_from_orders (q g n k : Nat) (i : Int) (hq : 2 ≤ q)
    (hg : 2 ≤ g) (hn : 3 ≤ n) (hk : 1 ≤ k) (ho : k ≤ (n-1)*(g-1)) :
    let T := 2*(n-1)*(g-1)-1
    let r := T-k
    let s := k-1
    let N := (2*n-1)*(g-1)
    MatchesCounts q N g T i (count q g r s 2 (ceilDiv 2 n))
      (count q g r s 3 (ceilDiv 3 n)) → i = (k:Int) := by
  intro T r s N e
  exact recover_at_rank_genus n g q _ _ i k hn hg hq e
    (count_hypotheses q g n k hq hg hn hk ho)

#print axioms equation_1_3
#print axioms depth_two
#print axioms depth_three
#print axioms count_hypotheses
#print axioms identify_from_orders

end Hitchin.Paper
