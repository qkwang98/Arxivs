import CountDepth

/-!
A finite alphabet model for the weights in Equation (9.4).
At depth a, a block of j coordinates is encoded by a word of length a.
Each letter is one of q^j column symbols, with symbol 0 representing
the zero column. We enumerate these words and compute the order of
each word by searching for its first nonzero letter. In particular
no multiplicity for a prescribed order is an input to wordCount.

No assertion about a valuation ring or a geometric slice is used.
-/

namespace Hitchin.Words
open Hitchin.Depth

/-- Prefix each word by each symbol 0,...,k-1. -/
def prepend (L : List (List Nat)) : Nat → List (List Nat)
  | 0 => []
  | k+1 => prepend L k ++ L.map (k :: ·)

/-- All length-a words over a k-symbol alphabet. -/
def words (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | a+1 => prepend (words k a) k

theorem mem_prepend (L : List (List Nat)) (k : Nat) (v : List Nat) :
    v ∈ prepend L k ↔ ∃ x w, x < k ∧ w ∈ L ∧ v = x :: w := by
  induction k with
  | zero => simp [prepend]
  | succ k ih =>
    rw [prepend, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨x,w,hx,hw,rfl⟩ | ⟨w,hw,rfl⟩)
      · exact ⟨x,w,by omega,hw,rfl⟩
      · exact ⟨k,w,by omega,hw,rfl⟩
    · rintro ⟨x,w,hx,hw,rfl⟩
      by_cases h : x = k
      · exact Or.inr ⟨w,hw,by rw [h]⟩
      · exact Or.inl ⟨x,w,by omega,hw,rfl⟩

theorem mem_words (k a : Nat) (v : List Nat) :
    v ∈ words k a ↔ v.length = a ∧ ∀ x ∈ v, x < k := by
  induction a generalizing v with
  | zero => simp [words]; rintro rfl; simp
  | succ a ih =>
    rw [words, mem_prepend]
    cases v with
    | nil => simp
    | cons x w =>
      constructor
      · rintro ⟨y,u,hy,hu,e⟩
        cases e
        obtain ⟨len,h⟩ := (ih w).mp hu
        exact ⟨by simp [len], by simp [hy]; exact h⟩
      · rintro ⟨len,h⟩
        exact ⟨x,w,h x (by simp), (ih w).mpr ⟨by simpa using len,
          fun b hb => h b (List.mem_cons_of_mem _ hb)⟩,rfl⟩

theorem prepend_nodup (L : List (List Nat)) (k : Nat) (hL : L.Nodup) :
    (prepend L k).Nodup := by
  induction k with
  | zero => simp [prepend]
  | succ k ih =>
    rw [prepend, List.Nodup, List.pairwise_append, List.pairwise_map]
    refine ⟨ih, List.Pairwise.imp ?_ hL, ?_⟩
    · intro a b h e
      cases e
      exact h rfl
    · intro a ha b hb e
      obtain ⟨x,w,hx,_,rfl⟩ := (mem_prepend L k a).mp ha
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
      cases e
      omega

theorem words_nodup (k a : Nat) : (words k a).Nodup := by
  induction a with
  | zero => simp [words]
  | succ a ih => exact prepend_nodup _ _ ih

theorem prepend_length (L : List (List Nat)) (k : Nat) :
    (prepend L k).length = k * L.length := by
  induction k with
  | zero => simp [prepend]
  | succ k ih => simp [prepend, ih, Nat.succ_mul]

theorem words_length (k a : Nat) : (words k a).length = k^a := by
  induction a with
  | zero => simp [words]
  | succ a ih => rw [words, prepend_length, ih, Nat.pow_succ, Nat.mul_comm]

/-- The first nonzero position, with the full length for the zero word. -/
def order : List Nat → Nat
  | [] => 0
  | x :: w => if x = 0 then order w + 1 else 0

theorem append_sum (L R : List Nat) : (L ++ R).sum = L.sum + R.sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem prepend_sum (L : List (List Nat)) (k : Nat) (f : Nat → Nat) :
    ((prepend L (k+1)).map (fun w => f (order w))).sum =
      k * L.length * f 0 + (L.map (fun w => f (order w + 1))).sum := by
  induction k with
  | zero => simp [prepend,List.map_map,Function.comp_def,order]
  | succ k ih =>
    rw [prepend, List.map_append, append_sum, ih, List.map_map]
    simp only [Function.comp_def, order, Nat.succ_ne_zero, if_false,
      List.map_const', List.sum_replicate_nat, Nat.succ_mul, Nat.add_mul]
    omega

theorem sum_start (n : Nat) (f : Nat → Nat) :
    sumTo (n+1) f = f 0 + sumTo n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [sumTo, ih, sumTo, Nat.add_assoc]

theorem block_step (q j a : Nat) (f : Nat → Nat) :
    block q j (a+1) f = (q^j-1) * (q^j)^a * f 0 +
      block q j a (fun i => f (i+1)) := by
  unfold block
  rw [sum_start]
  simp only [weight, Nat.zero_lt_succ, if_true, Nat.sub_zero,
    Nat.succ_sub_one, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, Nat.pow_mul]

def wordBlock (q j a : Nat) (f : Nat → Nat) :=
  ((words (q^j) a).map (fun w => f (order w))).sum

theorem wordBlock_eq (q j a : Nat) (hq : 0 < q) (f : Nat → Nat) :
    wordBlock q j a f = block q j a f := by
  induction a generalizing f with
  | zero => simp [wordBlock, words, order, block, sumTo, weight]
  | succ a ih =>
    rw [block_step, ← ih, wordBlock, wordBlock, words]
    have hp : 1 ≤ q^j := Nat.pow_pos hq
    have h := prepend_sum (words (q^j) a) (q^j-1) f
    rw [Nat.sub_add_cancel hp, words_length] at h
    exact h

theorem sum_single (m i : Nat) (f : Nat → Nat) :
    sumTo m (fun h => f h * (if h = i then 1 else 0)) =
      if i < m then f i else 0 := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    rw [sumTo, ih]
    by_cases e : m = i
    · subst i; simp
    by_cases h : i < m
    · simp [e, h, show i < m + 1 by omega]
    · simp [e, h, show ¬i < m + 1 by omega]

theorem filter_order (L : List (List Nat)) (i : Nat) :
    (L.filter (fun w => decide (order w = i))).length =
    (L.map (fun w => if order w = i then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases h : order x = i
    · simp [h, ih, List.filter_cons, Nat.add_comm]
    · simp [h, ih, List.filter_cons]

/-- Exact cardinality of the order-i fibre, including the terminal order
and the out-of-range case. The enumeration is exhaustive and duplicate-free
by mem_words and words_nodup. -/
theorem order_card (q j a i : Nat) (hq : 0 < q) :
    ((words (q^j) a).filter (fun w => decide (order w = i))).length =
      if i ≤ a then weight q j a i else 0 := by
  rw [filter_order]
  have e := wordBlock_eq q j a hq (fun h => if h = i then 1 else 0)
  unfold wordBlock block at e
  rw [e, sum_single]
  simp only [Nat.lt_succ_iff]

/-- Direct enumeration on words, without the order weights. Each surviving
quadruple contributes one to the sum. -/
def wordCount (q g r s a b : Nat) :=
  wordBlock q g a fun z => ge b z *
    (wordBlock q r a fun u => wordBlock q s a fun v =>
      wordBlock q 1 a fun x => permitted a b x u v)

theorem wordCount_eq (q g r s a b : Nat) (hq : 0 < q) :
    wordCount q g r s a b = count q g r s a b := by
  simp only [wordCount, count, wordBlock_eq q _ _ hq]

/-- Integer form of (9.4) with the left side enumerating actual words. -/
theorem word_depth_identity (q g r s a n : Nat) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hn : 3 ≤ n) :
    wordCount q g r s a (ceilDiv a n) =
      cleared q g r s a (ceilDiv a n) ((a+1)/2) := by
  rw [wordCount_eq q _ _ _ _ _ (by omega), depth_identity q g r s a n hq ha hn]

#print axioms mem_prepend
#print axioms mem_words
#print axioms prepend_nodup
#print axioms words_nodup
#print axioms prepend_length
#print axioms words_length
#print axioms append_sum
#print axioms prepend_sum
#print axioms sum_start
#print axioms block_step
#print axioms wordBlock_eq
#print axioms sum_single
#print axioms filter_order
#print axioms order_card
#print axioms wordCount_eq
#print axioms word_depth_identity

end Hitchin.Words
