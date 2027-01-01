import Std

/-!
Arithmetic checks for the Hitchin manuscript, using only Lean 4.19.0 and Std.
All indices k are integers. The parameter m is n - 1. The multiplicity formula
is taken as a numerical expression. No theorem about algebraic geometry is
assumed as an axiom or claimed as a conclusion here.
-/

namespace Hitchin

/-- Pascal's operator on functions of an integer, iterated t times. -/
def row : Nat → (Int → Nat) → Int → Nat
  | 0, f, k => f k
  | t+1, f, k => row t f k + row t f (k-1)

def delta (k : Int) : Nat := if k = 0 then 1 else 0
/-- Binomial coefficients with zero extension, by Pascal's rule. -/
def bin (t : Nat) (j : Int) := row t delta j

theorem pascal (t : Nat) (j : Int) : bin (t+1) j = bin t j + bin t (j-1) := rfl

theorem outside (t : Nat) (j : Int) (h : j < 0 ∨ (t:Int) < j) : bin t j = 0 := by
  induction t generalizing j with
  | zero => simp [bin, row, delta, show j ≠ 0 by omega]
  | succ t ih => rw [pascal, ih j (by omega), ih (j-1) (by omega)]

def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | b+1, f => sumN b f + f b

theorem sum_head (b : Nat) (f : Nat → Nat) :
    sumN (b+1) f = f 0 + sumN b (fun i => f (i+1)) := by
  induction b with
  | zero => simp [sumN]
  | succ b ih => rw [sumN, ih, sumN, Nat.add_assoc]

theorem sum_add (b : Nat) (f g : Nat → Nat) :
    sumN b (fun j => f j + g j) = sumN b f + sumN b g := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [sumN, ih]; omega

theorem sum_congr (b : Nat) (f g : Nat → Nat) (h : ∀ j, f j = g j) :
    sumN b f = sumN b g := by rw [funext h]

/-- Explicit expansion. This connects the Pascal recursion to the
    ordinary weighted binomial sum in the manuscript. -/
theorem expansion (t : Nat) (f : Int → Nat) (k : Int) :
    row t f k = sumN (t+1) (fun j => bin t j * f (k-j)) := by
  induction t generalizing k with
  | zero => simp [row, sumN, bin, delta]
  | succ t ih =>
    rw [row, ih, ih]
    let a (j : Nat) := bin t j * f (k-j)
    let b (j : Nat) := bin t ((j:Int)-1) * f (k-j)
    have eq : (fun j : Nat => bin (t+1) j * f (k-j)) = fun j => a j + b j := by
      funext j
      simp only [a, b, pascal, Nat.add_mul]
    have ea : sumN (t+2) a = sumN (t+1) a := by
      rw [sumN, show a (t+1) = 0 by
            unfold a; rw [outside t _ (by omega), Nat.zero_mul], Nat.add_zero]
    have eb : sumN (t+2) b = sumN (t+1) (fun j => bin t j * f (k-1-j)) := by
      rw [sum_head, show b 0 = 0 by
            unfold b; rw [outside t _ (by omega), Nat.zero_mul], Nat.zero_add]
      apply sum_congr
      intro j
      unfold b
      rw [show ((↑(j+1) : Int)-1) = j by omega, show k - (↑(j+1) : Int) = k-1-j by omega]
    rw [eq, sum_add, ea, eb]

def weight (m : Nat) (k : Int) := m ^ (max (-k) (k-1)).toNat
def F (m t : Nat) (k : Int) := row t (weight m) k

theorem explicit_sum (m t : Nat) (k : Int) :
    F m t k = sumN (t+1) (fun j => bin t j * m ^ (max (j-k) (k-1-j)).toNat) := by
  rw [F, expansion]
  apply sum_congr
  intro j
  unfold weight
  rw [show -(k - (j:Int)) = j-k by omega, show k-(j:Int)-1 = k-1-j by omega]

theorem step (m t : Nat) (k : Int) :
    F m (t+1) k = F m t k + F m t (k-1) := rfl

theorem reflection (m t : Nat) (k : Int) : F m t ((t:Int)+1-k) = F m t k := by
  induction t generalizing k with
  | zero =>
    change weight m _ = weight m _
    unfold weight
    congr 2
    omega
  | succ t ih =>
    rw [step, show (↑(t+1):Int)+1-k = (t:Int)+1-(k-1) by omega,
        show (t:Int)+1-(k-1)-1 = (t:Int)+1-k by omega, ih, ih, step, Nat.add_comm]

theorem kernel_rec (m : Nat) (hm : 1 ≤ m) (k : Int) :
    m * (weight m (k-1) + weight m (k+1)) =
    (m*m+1) * weight m k + (m-1) * bin 1 k := by
  by_cases h : k = 0 ∨ k = 1
  · rcases h with rfl | rfl
    · change m * (m ^ 1 + m ^ 0) = (m*m+1) * m^0 + (m-1) * 1
      simp [Nat.mul_add]; omega
    · change m * (m ^ 0 + m ^ 1) = (m*m+1) * m^0 + (m-1) * 1
      simp [Nat.mul_add]; omega
  have zero := outside 1 k (by omega)
  rw [zero, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.add_mul, Nat.one_mul]
  unfold weight
  let a := (max (-k) (k-1)).toNat
  have aux (b c : Nat) (hb : b = a+1) (hc : a = c+1) :
      m * m^b + m * m^c = m*m*m^a + m^a := by
    rw [hb, Nat.pow_succ, ← show m^a = m * m^c by rw [hc, Nat.pow_succ, Nat.mul_comm]]
    ac_rfl
  by_cases hk : k < 0
  · apply aux <;> unfold a <;> omega
  · rw [Nat.add_comm]
    apply aux <;> unfold a <;> omega

/-- Equation (9.3), written without subtraction of natural numbers. -/
theorem recurrence (m t : Nat) (hm : 1 ≤ m) (k : Int) :
    m * (F m t (k-1) + F m t (k+1)) =
    (m*m+1) * F m t k + (m-1) * bin (t+1) k := by
  induction t generalizing k with
  | zero => exact kernel_rec m hm k
  | succ t ih =>
    rw [step, step, step, pascal (t+1), Nat.mul_add (m*m+1), Nat.mul_add (m-1)]
    have e := ih (k-1)
    rw [show k-1+1=k by omega] at e
    rw [show k+1-1=k by omega]
    have e' := ih k
    simp only [Nat.mul_add m] at e e' ⊢
    omega

theorem positive (m t : Nat) (hm : 0 < m) (k : Int) : 0 < F m t k := by
  induction t with
  | zero => exact Nat.pow_pos hm
  | succ t ih => rw [step]; omega

theorem strict_convexity (m t : Nat) (hm : 2 ≤ m) (k : Int) :
    F m t k + F m t k < F m t (k-1) + F m t (k+1) := by
  have u : m + m < m*m+1 := by
    have v := Nat.mul_le_mul_left m hm
    rw [Nat.mul_two] at v
    omega
  have b := Nat.mul_lt_mul_of_pos_right u (positive m t (by omega) k)
  rw [Nat.add_mul] at b
  apply Nat.lt_of_mul_lt_mul_left (a:=m)
  rw [recurrence m t (by omega), Nat.mul_add]
  omega

/-- Strict growth to the right of the centre of an odd row. -/
theorem growing (m t : Nat) (hm : 2 ≤ m) (H : Int)
    (centre : (t:Int)+1 = 2*H) (i : Nat) :
    F m t (H+i) < F m t (H+i+1) := by
  induction i with
  | zero =>
    simp only [Int.ofNat_zero, Int.add_zero]
    have h := reflection m t (H+1)
    rw [show (t:Int)+1-(H+1) = H-1 by omega] at h
    have h' := strict_convexity m t hm H
    omega
  | succ i ih =>
    have h := strict_convexity m t hm (H+i+1)
    rw [show H+i+1-1 = H+i by omega] at h
    rw [show H+((i+1:Nat):Int)=H+i+1 by omega]
    omega

theorem unique_minimum (m t : Nat) (hm : 2 ≤ m) (H k : Int)
    (centre : (t:Int)+1 = 2*H) (hk : k ≠ H) : F m t H < F m t k := by
  have inc (i : Nat) : F m t H < F m t (H+i+1) := by
    induction i with
    | zero => simpa using growing m t hm H centre 0
    | succ i ih =>
      have h := growing m t hm H centre (i+1)
      rw [show H+((i+1:Nat):Int) = H+i+1 by omega] at h ⊢
      omega
  by_cases side : k > H
  · simpa only [show H+((k-H-1).toNat : Int)+1=k by omega] using inc (k-H-1).toNat
  · rw [← reflection m t k]
    simpa only [show H+((H-k-1).toNat : Int)+1=(t:Int)+1-k by omega] using inc (H-k-1).toNat

/-- The k ≤ 0 side of the numerical formula. -/
theorem low (m t : Nat) (k : Int) (hk : k ≤ 0) :
    F m t k = m ^ (-k).toNat * (m+1)^t := by
  induction t generalizing k with
  | zero =>
    change weight m k = _
    unfold weight
    rw [show max (-k) (k-1) = -k by omega, Nat.pow_zero, Nat.mul_one]
  | succ t ih =>
    rw [step, ih _ hk, ih _ (by omega), show (-(k-1)).toNat = (-k).toNat+1 by omega,
        Nat.pow_succ m, Nat.pow_succ (m+1), Nat.mul_add ((m+1)^t), Nat.mul_one, Nat.mul_add]
    ac_rfl

/-- The exact first-wall correction after clearing a denominator. -/
theorem first_wall (m t : Nat) (hm : 1 ≤ m) :
    m * F m t 1 = (m+1)^t + (m-1) := by
  induction t with
  | zero =>
    change m * m^0 = _
    rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one]
    omega
  | succ t ih =>
    rw [step, show (1:Int)-1=0 by decide, low m t 0 (by decide)]
    simp only [Int.neg_zero, Int.toNat_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_add, ih]
    rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm m ((m+1)^t)]
    omega

/-- The resource allocation equivalence in Lemma 9.1. -/
theorem allocate (x u v b : Nat) :
    (b-u)+(b-v) ≤ x ↔ b ≤ x+u ∧ b ≤ x+v ∧ 2*b ≤ x+u+v := by omega

/-- Feasibility after clearing the factor n-2, with D the total degree.
    Here d=n-2, L=x+u+v, D=L+w and n*a is denoted by R. -/
theorem scaled_bounds (x u v w d R : Nat) :
    let D := x+u+v+w
    let L := x+u+v
    let b := R-D
    (R ≤ D + d*(x+u) ∧ R ≤ D + d*(x+v) ∧ 2*R ≤ 2*D + d*L) ↔
    (b-d*u)+(b-d*v) ≤ d*x := by
  dsimp
  rw [allocate]
  simp only [Nat.mul_add]
  omega

def numericalM (n g : Nat) (k : Int) : Nat :=
  n^g * F (n-1) (2*(n-1)*(g-1)-1) k

theorem example_lengths :
    numericalM 3 2 1 = 126 ∧ numericalM 3 2 2 = 90 ∧
    numericalM 3 2 0 = 243 ∧ numericalM 4 2 2 = 1920 ∧
    numericalM 3 3 1 = 29538 := by decide

/-- Local saturation argument in Lemmas 3.3 and 4.6. The internal vertex i+1
    has defect e i. Cumulative defects bound the loss of slope. -/
theorem slopes (r e : Nat → Nat) (L : Nat)
    (bound : ∀ i, i < L → 2*r (i+1) ≤ r i + r (i+2) + e i)
    (i j : Nat) (hij : i ≤ j) (hj : j ≤ L) :
    r (i+1) + r j + sumN i e ≤ r i + r (j+1) + sumN j e := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i; omega
    have h := ih (by omega) (by omega)
    have h' := bound j (by omega)
    rw [show j+2 = j+1+1 by omega] at h'
    rw [sumN]
    omega

theorem plateau (r e : Nat → Nat) (L : Nat)
    (left : r 0 = 0) (right : r (L+1) = 0)
    (simple : sumN L e ≤ 1)
    (bound : ∀ i, i < L → 2*r (i+1) ≤ r i + r (i+2) + e i)
    (j : Nat) (hj : j ≤ L+1) : r j = 0 := by
  have up (t : Nat) (pos : r t > 0) : ∃ i, i < t ∧ r i < r (i+1) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : r t < r (t+1)
      · exact ⟨t, by omega, h⟩
      obtain ⟨i,hi,hi'⟩ := ih (by omega)
      exact ⟨i, by omega,hi'⟩
  by_cases pos : r j > 0
  · obtain ⟨i,hi,hi'⟩ := up j pos
    have cap (a b : Nat) (h : a ≤ b) : sumN a e ≤ sumN b e := by
      induction b with
      | zero => have : a = 0 := by omega
                subst a; omega
      | succ b ih =>
        by_cases he : a = b+1
        · rw [he]; exact Nat.le_refl _
        have := ih (by omega)
        rw [sumN]
        omega
    have lower (t : Nat) (h : j ≤ t) (h' : t ≤ L+1) : r j ≤ r t := by
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases he : j = t+1
        · rw [he]; exact Nat.le_refl _
        have := ih (by omega) (by omega)
        have h1 := cap t L (by omega)
        have h2 := slopes r e L bound i t (by omega) (by omega)
        omega
    have := lower (L+1) hj (by omega)
    omega
  · omega

theorem bin_zero (t : Nat) : bin t 0 = 1 := by
  induction t with
  | zero => decide
  | succ t ih => rw [pascal, ih, outside t _ (by omega)]

theorem bin_one (t : Nat) : bin t 1 = t := by
  induction t with
  | zero => decide
  | succ t ih => rw [pascal, ih, show (1:Int)-1=0 by decide, bin_zero]

/-- Rank three, second positive label. -/
theorem second_wall (t : Nat) : 4 * F 2 t 2 = 3^t + (2*t+7) := by
  have h := recurrence 2 t (by decide) 1
  rw [show (1:Int)-1=0 by decide, show (1:Int)+1=2 by decide,
      low 2 t 0 (by decide), bin_one] at h
  have a := first_wall 2 t (by decide)
  change 2 * F 2 t 1 = 3 ^ t + 1 at a
  change 2 * (2^0 * 3^t + F 2 t 2) = 5 * F 2 t 1 + 1*(t+1) at h
  rw [Nat.pow_zero, Nat.one_mul] at h
  omega

theorem cancel_four (r x : Nat) : 3^r ∣ 4*x ↔ 3^r ∣ x := by
  constructor
  · induction r generalizing x with
    | zero => simp
    | succ r ih =>
      intro h
      rw [Nat.pow_succ'] at h
      have a := Nat.dvd_trans (Nat.dvd_mul_right 3 (3^r)) h
      have hx : 3 ∣ x := by omega
      obtain ⟨y,hy⟩ := hx
      rw [hy, Nat.mul_left_comm] at h
      rw [hy, Nat.pow_succ']
      exact Nat.mul_dvd_mul_left 3 (ih y (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h))
  · intro h; exact Nat.dvd_mul_left_of_dvd h 4

theorem small_term (t : Nat) (ht : 3 ≤ t) : 2*t+7 < 3^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 2
    · subst t; decide
    have a := ih (by omega)
    rw [Nat.pow_succ]
    omega

theorem second_dvd (t r : Nat) (ht : 3 ≤ t) :
    3^r ∣ F 2 t 2 ↔ 3^r ∣ 2*t+7 := by
  rw [← cancel_four, second_wall]
  have h := small_term t ht
  by_cases hr : r ≤ t
  · exact (Nat.dvd_add_iff_right (Nat.pow_dvd_pow 3 hr)).symm
  have big := Nat.pow_le_pow_right (n:=3) (by decide) (show t+1 ≤ r by omega)
  rw [Nat.pow_succ] at big
  constructor
  · intro a
    have := Nat.le_of_dvd (by omega) a
    omega
  · intro a
    have := Nat.le_of_dvd (by omega) a
    omega

/-- Divisibility reformulation of v₃(M(3,g,g+1)) = g + v₃(8g-3). -/
theorem rank_three_valuation (g r : Nat) (hg : 2 ≤ g) :
    3^(g+r) ∣ numericalM 3 g 2 ↔ 3^r ∣ 8*g-3 := by
  let t := 2*(3-1)*(g-1)-1
  have ht : 3 ≤ t := by unfold t; omega
  have hex : 8*g-3 = 2*t+7 := by unfold t; omega
  change 3^(g+r) ∣ 3^g * F 2 t 2 ↔ 3^r ∣ 8*g-3
  rw [Nat.pow_add, hex, ← second_dvd t r ht]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)), Nat.mul_dvd_mul_left _⟩

/-! From the two section polynomials in §9.1 to the numerical multiplicity.
    This starts AFTER integration. It includes both changes of binomial
    basis and the cancellation of the two polynomials at b=2. -/
def half (m : Nat) (h : Int) : Nat := if h < 0 then 0 else m ^ h.toNat

theorem split_weight (m : Nat) (k : Int) :
    weight m k = half m (k-1) + half m (-k) := by
  unfold weight half
  by_cases h : k ≤ 0
  · rw [show max (-k) (k-1) = -k by omega, if_pos (by omega), if_neg (by omega), Nat.zero_add]
  · rw [show max (-k) (k-1) = k-1 by omega, if_neg (by omega), if_pos (by omega), Nat.add_zero]

theorem split_row (m t : Nat) (k : Int) :
    F m t k = row t (half m) (k-1) + row t (half m) ((t:Int)-k) := by
  induction t generalizing k with
  | zero =>
    simp only [Int.natCast_zero, Int.zero_sub, row, F]
    exact split_weight m k
  | succ t ih =>
    rw [step, ih, ih, row, row,
        show (↑(t+1):Int)-k = t-(k-1) by omega, show (t:Int)-(k-1)-1 = t-k by omega]
    omega

theorem half_step (m : Nat) (k : Int) :
    half m (k+1) = delta (k+1) + m * half m k := by
  unfold half delta
  by_cases h : k < -1
  · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), Nat.mul_zero]
  by_cases z : k = -1
  · subst k; simp
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.zero_add,
      show (k+1).toNat = k.toNat+1 by omega, Nat.pow_succ']

theorem row_step (m t : Nat) (k : Int) :
    row t (half m) (k+1) = bin t (k+1) + m * row t (half m) k := by
  induction t generalizing k with
  | zero => exact half_step m k
  | succ t ih =>
    rw [row, ih, show k+1-1 = k-1+1 by omega, ih, pascal,
        show k+1-1 = k-1+1 by omega, row, Nat.mul_add]
    omega

theorem half_negative (m t : Nat) (k : Int) (h : k < 0) : row t (half m) k = 0 := by
  induction t generalizing k with
  | zero => simp [row, half, h]
  | succ t ih => rw [row, ih k h, ih _ (by omega)]

theorem half_zero (m t : Nat) : row t (half m) 0 = 1 := by
  induction t with
  | zero => simp [row, half]
  | succ t ih => rw [row, ih, half_negative m t _ (by decide), Nat.add_zero]

/-- The first polynomial F_{t,h}(b) in the volume computation. -/
def poly (b t h : Nat) :=
  sumN (h+1) (fun i => bin (t-1-i) ((h:Int)-i) * b^i)

theorem sum_scale (a j : Nat) (f : Nat → Nat) :
    sumN j (fun i => a*f i) = a * sumN j f := by
  induction j with
  | zero => simp [sumN]
  | succ j ih => rw [sumN, ih, sumN, Nat.mul_add]

theorem poly_step (b t h : Nat) :
    poly b (t+1) (h+1) = bin t (h+1) + b * poly b t h := by
  unfold poly
  rw [sum_head]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, Int.natCast_zero, Int.sub_zero, Nat.pow_zero,
     Nat.mul_one, Int.natCast_add, Int.natCast_one]
  rw [← sum_scale]
  congr 1
  apply sum_congr
  intro i
  rw [show t-(i+1) = t-1-i by omega, show (h:Int)+1-(i+1)=h-i by omega, Nat.pow_succ']
  ac_rfl

/-- Binomial basis change, obtained by the same recursion in t and h. -/
theorem section_poly (m t h : Nat) (bound : h < t) :
    poly (m+1) t h = row t (half m) h := by
  induction h generalizing t with
  | zero => simp [poly, sumN, bin_zero, half_zero]
  | succ h ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [poly_step, ih t (by omega), Int.natCast_add, Int.natCast_one, row, row_step,
          show (h:Int)+1-1 = h by omega, Nat.add_mul, Nat.one_mul]
      omega

theorem two_sections (m t k : Nat) (lo : 0 < k) (hi : k ≤ t) :
    poly (m+1) t (k-1) + poly (m+1) t (t-k) = F m t k := by
  rw [section_poly m _ _ (by omega), section_poly m _ _ (by omega), split_row,
      show (↑(k-1):Int)=k-1 by omega,show (↑(t-k):Int)=t-k by omega]

theorem flat_row (t : Nat) (k : Int) : F 1 t k = 2^t := by
  induction t generalizing k with
  | zero => simp [F, row, weight]
  | succ t ih => rw [step, ih, ih, Nat.pow_succ, Nat.mul_two]

/-- The given normalised volume expression equals the binomial sum.
    k is positive. The section sizes are s=k−1 and r=t−k. -/
theorem volume_identity (m t k : Nat) (lo : 0 < k) (hi : k ≤ t) :
    2^t + (poly (m+1) t (k-1) + poly (m+1) t (t-k)) -
          (poly 2 t (k-1) + poly 2 t (t-k)) = F m t k := by
  rw [two_sections m t k lo hi, two_sections 1 t k lo hi, flat_row]
  omega

/-- Additive version with dimensions and the factor n^g restored.
    The 2^T term and the two b=2 terms encode the subtraction in §9.1.
    No integral, geometry, or assertion relating length and volume is used. -/
theorem multiplicity_expression (n g k : Nat) (hn : 3 ≤ n)
    (lo : 1 ≤ k) (orient : k ≤ (n-1)*(g-1)) :
    let t := 2*(n-1)*(g-1)-1
    n^g * (2^t + (poly n t (k-1) + poly n t (t-k))) =
      numericalM n g k + n^g * (poly 2 t (k-1) + poly 2 t (t-k)) := by
  intro t
  have hi : k ≤ t := by
    unfold t
    rw [Nat.mul_assoc]
    omega
  have a := two_sections (n-1) t k lo hi
  rw [show n-1+1 = n by omega] at a
  have b := two_sections 1 t k lo hi
  rw [flat_row] at b
  rw [a, b, Nat.add_comm, Nat.mul_add]
  rfl

end Hitchin

#print axioms Hitchin.pascal
#print axioms Hitchin.outside
#print axioms Hitchin.sum_head
#print axioms Hitchin.sum_add
#print axioms Hitchin.sum_congr
#print axioms Hitchin.expansion
#print axioms Hitchin.explicit_sum
#print axioms Hitchin.step
#print axioms Hitchin.reflection
#print axioms Hitchin.kernel_rec
#print axioms Hitchin.recurrence
#print axioms Hitchin.positive
#print axioms Hitchin.strict_convexity
#print axioms Hitchin.growing
#print axioms Hitchin.unique_minimum
#print axioms Hitchin.low
#print axioms Hitchin.first_wall
#print axioms Hitchin.allocate
#print axioms Hitchin.scaled_bounds
#print axioms Hitchin.example_lengths
#print axioms Hitchin.slopes
#print axioms Hitchin.plateau
#print axioms Hitchin.bin_zero
#print axioms Hitchin.bin_one
#print axioms Hitchin.second_wall
#print axioms Hitchin.cancel_four
#print axioms Hitchin.small_term
#print axioms Hitchin.second_dvd
#print axioms Hitchin.rank_three_valuation
#print axioms Hitchin.split_weight
#print axioms Hitchin.split_row
#print axioms Hitchin.half_step
#print axioms Hitchin.row_step
#print axioms Hitchin.half_negative
#print axioms Hitchin.half_zero
#print axioms Hitchin.sum_scale
#print axioms Hitchin.poly_step
#print axioms Hitchin.section_poly
#print axioms Hitchin.two_sections
#print axioms Hitchin.flat_row
#print axioms Hitchin.volume_identity
#print axioms Hitchin.multiplicity_expression
