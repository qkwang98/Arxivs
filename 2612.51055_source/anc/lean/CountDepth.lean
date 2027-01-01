import Std

/-!
Equation (9.4) as an integer identity, with a finite sum over the four
truncated orders of c, u, v, z.  A block of size j and depth a is modelled
by a word of a columns, each chosen from q^j symbols with one zero symbol.
Its exact-order weight for i < a counts a first nonzero column at i and
an arbitrary suffix. The all-zero word has order a and weight one.
The proof starts with these weights. It uses no measure theory, geometry,
or assertion that a geometric model has these counts.
-/

namespace Hitchin.Depth

def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

theorem sum_ext (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, sumTo, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumTo, ih]
    ac_rfl

theorem sum_mul (n k : Nat) (f : Nat → Nat) :
    sumTo n (fun i => k * f i) = k * sumTo n f := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Nat.mul_add]

theorem mul_sum (n k : Nat) (f : Nat → Nat) :
    sumTo n (fun i => f i * k) = sumTo n f * k := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Nat.add_mul]

theorem sum_zero (n : Nat) : sumTo n (fun _ => 0) = 0 := by
  induction n <;> simp_all [sumTo]

theorem swap_sum (n m : Nat) (f : Nat → Nat → Nat) :
    sumTo n (fun i => sumTo m (f i)) =
    sumTo m (fun j => sumTo n (fun i => f i j)) := by
  induction n with
  | zero => simp [sumTo, sum_zero]
  | succ n ih =>
    simp only [sumTo, ih]
    exact (sum_add m _ _).symm

theorem truncate (n h : Nat) (f : Nat → Nat) (hh : h ≤ n) :
    sumTo n (fun i => if i < h then f i else 0) = sumTo h f := by
  induction n with
  | zero => have : h = 0 := by omega
            rw [this]
            rfl
  | succ n ih =>
    by_cases l : h ≤ n
    · rw [sumTo, if_neg (by omega), Nat.add_zero, ih l]
    · have : h = n+1 := by omega
      subst h
      apply sum_ext
      intro i hi
      exact if_pos hi

def weight (q j a i : Nat) : Nat :=
  if i < a then (q^j - 1) * q^(j * (a-i-1)) else 1

def block (q j a : Nat) (f : Nat → Nat) :=
  sumTo (a+1) (fun i => weight q j a i * f i)

theorem block_add (q j a : Nat) (f g : Nat → Nat) :
    block q j a (fun i => f i + g i) = block q j a f + block q j a g := by
  unfold block
  simp only [Nat.mul_add, sum_add]

theorem block_mul (q j a k : Nat) (f : Nat → Nat) :
    block q j a (fun i => f i * k) = block q j a f * k := by
  unfold block
  simp only [← Nat.mul_assoc, mul_sum]

theorem mul_block (q j a k : Nat) (f : Nat → Nat) :
    block q j a (fun i => k * f i) = k * block q j a f := by
  calc
    _ = block q j a (fun i => f i * k) := by simp only [Nat.mul_comm k]
    _ = _ := by rw [block_mul, Nat.mul_comm]

theorem swap_block (q j l a : Nat) (f : Nat → Nat → Nat) :
    block q j a (fun i => block q l a (f i)) =
    block q l a (fun k => block q j a (fun i => f i k)) := by
  unfold block
  simp only [← sum_mul]
  rw [swap_sum]
  apply sum_ext
  intro k _
  apply sum_ext
  intro i _
  exact Nat.mul_left_comm _ _ _

def ge (b i : Nat) : Nat := if b ≤ i then 1 else 0

theorem mass_step (q j a i : Nat) (hq : 0 < q) (hi : i < a) :
    weight q j a i + q^(j * (a-(i+1))) = q^(j * (a-i)) := by
  have hp : 1 ≤ q^j := Nat.pow_pos hq
  unfold weight
  rw [if_pos hi, show a-i-1 = a-(i+1) by omega]
  rw [show a-i = 1 + (a-(i+1)) by omega, Nat.mul_add, Nat.mul_one, Nat.pow_add]
  generalize q^(j * (a-(i+1))) = y
  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]

theorem partial_mass (q j a b m : Nat) (hq : 0 < q) (hb : b ≤ m) (hm : m ≤ a) :
    sumTo m (fun i => weight q j a i * ge b i) + q^(j*(a-m)) = q^(j*(a-b)) := by
  induction m with
  | zero =>
    have : b = 0 := by omega
    subst b
    simp [sumTo]
  | succ m ih =>
    by_cases h : b ≤ m
    · rw [sumTo, show ge b m = 1 by exact if_pos h, Nat.mul_one, Nat.add_assoc,
          mass_step q j a m hq (by omega)]
      exact ih h (by omega)
    · have hzero : sumTo (m+1) (fun i => weight q j a i * ge b i) = 0 := by
        rw [← sum_zero (m+1)]
        apply sum_ext
        intro i hi
        have l : ¬b ≤ i := by omega
        simp [ge, l]
      rw [hzero, Nat.zero_add, show b = m+1 by omega]

theorem tail_mass (q j a b : Nat) (hq : 0 < q) (hb : b ≤ a) :
    block q j a (ge b) = q^(j*(a-b)) := by
  have r := partial_mass q j a b a hq hb (by omega)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.pow_zero] at r
  unfold block
  rw [sumTo, show weight q j a a = 1 by simp [weight],
    show ge b a = 1 by exact if_pos hb, Nat.one_mul]
  exact r

/-- Indicator of the monomial order conditions on c, u and v. -/
def permitted (a b x u v : Nat) : Nat :=
  if b ≤ x ∧ b ≤ u ∧ b ≤ v ∧ a ≤ min x u + min x v then 1 else 0

def central (h x u v : Nat) := ge h x * ge h v * ge h u

def lower (a b h x u v : Nat) :=
  ge (a-u) x * ge (a-u) v * (if u < h then ge b u else 0)

theorem partition (a b h x u v : Nat) (hh : h = (a+1)/2) (hb : b ≤ h) :
    permitted a b x u v = central h x u v + lower a b h x u v + lower a b h x v u := by
  unfold permitted central lower ge
  by_cases lu : u < h
  · by_cases lv : v < h
    · rw [if_neg (by omega : ¬(b ≤ x ∧ b ≤ u ∧ b ≤ v ∧ a ≤ min x u + min x v))]
      simp [lu, lv, show ¬h ≤ v by omega, show ¬a-u ≤ v by omega, show ¬a-v ≤ u by omega]
    · simp only [show (b ≤ x ∧ b ≤ u ∧ b ≤ v ∧ a ≤ min x u + min x v) ↔
                (a-u ≤ x ∧ a-u ≤ v ∧ b ≤ u) by omega]
      simp only [if_pos lu, if_neg lv, if_neg (show ¬h ≤ u by omega), Nat.mul_zero,
        Nat.zero_add, Nat.add_zero]
      split <;> split <;> split <;> split <;> first | rfl | omega
  · by_cases lv : v < h
    · simp only [show (b ≤ x ∧ b ≤ u ∧ b ≤ v ∧ a ≤ min x u + min x v) ↔
                (a-v ≤ x ∧ a-v ≤ u ∧ b ≤ v) by omega]
      simp only [if_neg lu, if_pos lv, if_neg (show ¬h ≤ v by omega), Nat.mul_zero,
        Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      split <;> split <;> split <;> split <;> first | rfl | omega
    · simp only [show (b ≤ x ∧ b ≤ u ∧ b ≤ v ∧ a ≤ min x u + min x v) ↔ h ≤ x by omega]
      simp [lu, lv, show h ≤ u by omega, show h ≤ v by omega]

def centralSum (q r s a h : Nat) :=
  block q r a fun u => block q s a fun v => block q 1 a fun x => central h x u v

def lowerSum (q r s a b h : Nat) :=
  block q r a fun u => block q s a fun v => block q 1 a fun x => lower a b h x u v

theorem central_formula (q r s a h : Nat) (hq : 0 < q) (hh : h ≤ a) :
    centralSum q r s a h = q^((1+r+s)*(a-h)) := by
  unfold centralSum central
  simp only [block_mul, mul_block, tail_mass q _ a h hq hh, Nat.add_mul, Nat.pow_add]
  ac_rfl

/-- The summand obtained by multiplying (1 - q^(-j)) q^(-ji-(T-j)(a-i))
by q^(Ta), where T = 1+j+l. The exact-order factor removes one column. -/
def side (q j l a b h : Nat) :=
  sumTo h fun i =>
    (q^j - 1) * q^(j*(a-i-1) + (1+l)*i) * ge b i

theorem side_formula (q j l a b h : Nat) (hq : 0 < q) (hh : h ≤ a) :
    lowerSum q j l a b h = side q j l a b h := by
  unfold lowerSum lower
  simp only [block_mul, mul_block, tail_mass q _ a (a-_) hq (Nat.sub_le _ _)]
  unfold block side
  rw [← truncate (a+1) h _ (by omega)]
  apply sum_ext
  intro i hi
  by_cases low : i < h
  · have hia : i < a := by omega
    simp only [weight, if_pos hia, if_pos low, show a-(a-i) = i by omega,
      Nat.add_mul, Nat.pow_add]
    ac_rfl
  · simp [low]

/-- Direct weighted enumeration. The four orders all run independently from zero
through a, with weight one at the terminal value a for the zero block. -/
def count (q g r s a b : Nat) :=
  block q g a fun z => ge b z *
    (block q r a fun u => block q s a fun v =>
      block q 1 a fun x => permitted a b x u v)

def cleared (q g r s a b h : Nat) :=
  q^(g*(a-b)) *
    (q^((1+r+s)*(a-h)) + side q r s a b h + side q s r a b h)

theorem split_count (q g r s a b h : Nat) (hh : h = (a+1)/2) (hb : b ≤ h) :
    count q g r s a b =
      block q g a (ge b) *
        (centralSum q r s a h + lowerSum q r s a b h + lowerSum q s r a b h) := by
  unfold count
  rw [block_mul]
  simp only [partition a b h _ _ _ hh hb, block_add]
  unfold centralSum lowerSum
  rw [swap_block q r s a (fun u v => block q 1 a fun x => lower a b h x v u)]

def ceilDiv (a n : Nat) := (a+n-1)/n

theorem ceilDiv_bound (a n : Nat) (ha : 1 ≤ a) (hn : 2 ≤ n) :
    1 ≤ ceilDiv a n ∧ ceilDiv a n ≤ (a+1)/2 := by
  unfold ceilDiv
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  · rw [Nat.div_le_iff_le_mul (by omega)]
    have r := Nat.mul_le_mul_left ((a+1)/2) hn
    omega

/-- Arbitrary-depth integer identity for (9.4). The side terms are both retained
even when r=s, and a zero-dimensional block contributes no side term. -/
theorem depth_identity (q g r s a n : Nat) (hq : 2 ≤ q) (ha : 1 ≤ a) (hn : 3 ≤ n) :
    count q g r s a (ceilDiv a n) = cleared q g r s a (ceilDiv a n) ((a+1)/2) := by
  have hb := (ceilDiv_bound a n ha (by omega)).2
  have hh : (a+1)/2 ≤ a := by omega
  have qp : 0 < q := by omega
  rw [split_count q g r s a _ _ rfl hb, tail_mass q g a _ qp (by omega),
    central_formula q r s a _ qp hh, side_formula q r s a _ _ qp hh,
    side_formula q s r a _ _ qp hh]
  rfl

/-- Exponent check for clearing the side term by q^(N*a),
where N = g + T and T = j + (1+l). -/
theorem side_exponents (g j l a b i : Nat) (hb : b ≤ a) (hi : i < a) :
    g*(a-b) + (j*(a-i-1) + (1+l)*i) + j + (g*b + j*i + (1+l)*(a-i)) =
      (g + (j + (1+l)))*a := by
  have eq1 : g*(a-b) + g*b = g*a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have eq2 : j*(a-i-1) + j + j*i = j*a := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, ← Nat.mul_add,
      show a-i-1+1+i = a by omega]
  have eq3 : (1+l)*i + (1+l)*(a-i) = (1+l)*a := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  rw [Nat.add_mul g, Nat.add_mul j]
  omega

/-- Exponent check for clearing the central term by q^(N*a). -/
theorem central_exponents (g T a b h : Nat) (hb : b ≤ a) (hh : h ≤ a) :
    g*(a-b) + T*(a-h) + (g*b + T*h) = (g+T)*a := by
  have eq1 : g*(a-b) + g*b = g*a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hb]
  have eq2 : T*(a-h) + T*h = T*a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hh]
  rw [Nat.add_mul]
  omega

#print axioms sum_ext
#print axioms sum_add
#print axioms sum_mul
#print axioms mul_sum
#print axioms sum_zero
#print axioms swap_sum
#print axioms truncate
#print axioms block_add
#print axioms block_mul
#print axioms mul_block
#print axioms swap_block
#print axioms mass_step
#print axioms partial_mass
#print axioms tail_mass
#print axioms partition
#print axioms central_formula
#print axioms side_formula
#print axioms split_count
#print axioms ceilDiv_bound
#print axioms depth_identity
#print axioms side_exponents
#print axioms central_exponents

end Hitchin.Depth
