import AnalyticTools.CertifiedArithmetic.BallArith

namespace CertCheck.TK

local notation "U" => ((Taylor.unit : ℤ) : ℝ)

@[simp] theorem unit_cast : ((unit : ℕ) : ℝ) = U := by norm_num [unit, Taylor.unit]

namespace Signed

@[simp] theorem val_pos (n : ℕ) : (pos n).val = n := rfl

@[simp] theorem val_neg (n : ℕ) : (neg n).val = -n := rfl

@[simp] theorem force_eq {α : Type} (x : Signed) (k : Signed → α) : x.force k = k x := by
  cases x <;> simp [force, withNat_eq]

@[simp] theorem positivePart_val (x : Signed) : ((x.positivePart : ℕ) : ℝ) = max 0 (x.val : ℝ) := by
  cases x <;> simp [positivePart]

@[simp] theorem val_diff (a b : ℕ) : (diff a b).val = (a : ℤ) - b := by
  by_cases h : b ≤ a <;> simp [diff, h, Nat.ble_eq] <;> omega

@[simp] theorem val_add (x y : Signed) : (x.add y).val = x.val + y.val := by
  cases x <;> cases y <;> simp [add] <;> omega

@[simp] theorem val_flip (x : Signed) : x.flip.val = -x.val := by cases x <;> simp [flip]

@[simp] theorem val_mul (x y : Signed) : (x.mul y).val = x.val * y.val := by
  cases x <;> cases y <;> simp [mul]

@[simp] theorem val_times (x : Signed) (n : ℕ) : (x.times n).val = x.val * n := by
  cases x <;> simp [times]

@[simp] theorem le_eq_true (x y : Signed) : x.le y = true ↔ x.val ≤ y.val := by
  cases x <;> cases y <;> simp [le, Nat.ble_eq] <;> omega

theorem ceilNat_spec (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) ≤ d * ceilNat n d ∧ (d : ℝ) * ceilNat n d < n + d := by
  change (n : ℝ) ≤ d * ((n + (d - 1)) / d : ℕ) ∧ (d : ℝ) * ((n + (d - 1)) / d : ℕ) < n + d
  have := Nat.div_add_mod (n + (d - 1)) d
  have := Nat.mod_lt (n + (d - 1)) hd
  constructor <;> norm_cast <;> omega

theorem floor_spec (s : Signed) {d : ℕ} (hd : 0 < d) :
    0 ≤ (s.val : ℝ) - d * (s.floor d).val ∧ (s.val : ℝ) - d * (s.floor d).val < d := by
  cases s with
  | pos a =>
    change 0 ≤ ((a : ℤ) : ℝ) - d * (((a / d : ℕ) : ℤ) : ℝ) ∧ ((a : ℤ) : ℝ) - d * (((a / d : ℕ) : ℤ) : ℝ) < d
    have hdiv : (d : ℝ) * ((a / d : ℕ) : ℝ) + ((a % d : ℕ) : ℝ) = a := by
      exact_mod_cast Nat.div_add_mod a d
    have hmod : ((a % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt a hd
    simp only [Int.cast_natCast]
    constructor <;> linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ ((a % d : ℕ) : ℝ))]
  | neg a =>
    have := ceilNat_spec a d hd
    simp only [floor, val_neg]; push_cast
    constructor <;> linarith

theorem ceil_ge (x : Signed) {d : ℕ} (hd : 0 < d) : (x.val : ℝ) / d ≤ (x.ceil d).val := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  cases x with
  | pos a => have := (ceilNat_spec a d hd).1; simp only [ceil, val_pos]; push_cast; linarith
  | neg a =>
    change -((a : ℤ) : ℝ) ≤ -(((a / d : ℕ) : ℤ) : ℝ) * d
    have : ((a / d : ℕ) : ℝ) * d ≤ a := by exact_mod_cast Nat.div_mul_le_self a d
    simp only [Int.cast_natCast]; linarith

end Signed

@[simp] theorem Model.force_eq {α : Type} (m : Model) (k : Model → α) : m.force k = k m := by
  rcases m with ⟨⟨a, b, c, d, e, f⟩, err⟩; simp [Model.force, withNat_eq]

@[simp] theorem absolute_val (s : Signed) : ((absolute s : ℕ) : ℝ) = |(s.val : ℝ)| := by
  cases s <;> simp [absolute]

noncomputable def ev (p : Coeffs) (x : ℝ) : ℝ :=
  p.c0.val * x^0 + p.c1.val * x^1 + p.c2.val * x^2 + p.c3.val * x^3 + p.c4.val * x^4 + p.c5.val * x^5

def Model.Holds (m : Model) (x y : ℝ) : Prop := |y * U - ev m.coeff x| ≤ m.err

def Model.Above (m : Model) (x y : ℝ) : Prop := y * U ≤ ev m.coeff x + m.err

variable {x : ℝ}

theorem term_le (hx : |x| ≤ 1) (c : ℝ) (k : ℕ) : |c * x^k| ≤ |c| := by
  rw [abs_mul, abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

theorem ev_abs (hx : |x| ≤ 1) (p : Coeffs) : |ev p x| ≤ p.size := by
  have h := fun c k => abs_le.1 (term_le hx c k)
  simp only [ev, Coeffs.size]; push_cast [absolute_val]; rw [abs_le]
  constructor <;> linarith [h p.c0.val 0, h p.c1.val 1, h p.c2.val 2, h p.c3.val 3, h p.c4.val 4,
    h p.c5.val 5]

theorem ev_add (p q : Coeffs) : ev (p.add q) x = ev p x + ev q x := by
  simp only [ev, Coeffs.add, Signed.val_add]; push_cast; ring

theorem floor_map (hx : |x| ≤ 1) (p : Coeffs) {d : ℕ} (hd : 0 < d) :
    |ev p x - d * ev (p.map (·.floor d)) x| ≤ 6 * d := by
  have h := fun (s : Signed) k => abs_le.1 ((term_le hx _ k).trans
    (abs_le.2 ⟨by linarith [(s.floor_spec hd).1], (s.floor_spec hd).2.le⟩))
  simp only [ev, Coeffs.map]; rw [abs_le]
  constructor <;> linarith [h p.c0 0, h p.c1 1, h p.c2 2, h p.c3 3, h p.c4 4, h p.c5 5]

theorem point_holds (a : Signed) : (Model.point a).Holds x (a.val / U) := by
  simp [Model.Holds, Model.point, ev, Coeffs.constant, zero, U_pos.ne']

theorem add_holds {a b : Model} {y z : ℝ} (ha : a.Holds x y) (hb : b.Holds x z) :
    (a.add b).Holds x (y + z) := by
  unfold Model.Holds at *; rw [abs_le] at *
  simp only [Model.add, ev_add]; push_cast
  constructor <;> linarith

theorem scale_holds {a : Model} {y : ℝ} (ha : a.Holds x y) (k : Signed) :
    (a.scale k).Holds x (k.val * y) := by
  have e : ev (a.coeff.map (k.mul ·)) x = k.val * ev a.coeff x := by
    simp only [ev, Coeffs.map, Signed.val_mul]; push_cast; ring
  unfold Model.Holds at *
  simp only [Model.scale, e]; push_cast [absolute_val]
  rw [show (k.val : ℝ) * y * U - k.val * ev a.coeff x = k.val * (y * U - ev a.coeff x) by ring, abs_mul]
  gcongr

theorem div_holds (hx : |x| ≤ 1) {a : Model} {y : ℝ} (ha : a.Holds x y) {d : ℕ} (hd : 0 < d) :
    (a.div d).Holds x (y / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hround := floor_map hx a.coeff hd
  have hceil := (Signed.ceilNat_spec a.err d hd).1
  unfold Model.Holds at *
  simp only [Model.div]; push_cast
  rw [show y / d * U - ev (a.coeff.map (·.floor d)) x =
    ((y * U - ev a.coeff x) + (ev a.coeff x - d * ev (a.coeff.map (·.floor d)) x)) / d by
      field_simp; ring, abs_div, abs_of_pos hd', div_le_iff₀ hd']
  linarith [abs_add_le (y * U - ev a.coeff x) (ev a.coeff x - d * ev (a.coeff.map (·.floor d)) x)]

theorem round_holds (hx : |x| ≤ 1) {pre : Coeffs} {E : ℕ} {y : ℝ} (h : |y * U^2 - ev pre x| ≤ E) :
    (⟨pre.map (·.floor unit), Signed.ceilNat E unit + 6⟩ : Model).Holds x y := by
  have hround := floor_map hx pre (d := unit) (by decide)
  have hceil := (Signed.ceilNat_spec E unit (by decide)).1
  simp only [unit_cast] at hround hceil
  unfold Model.Holds; push_cast
  rw [show y * U - ev (pre.map (·.floor unit)) x =
    ((y * U^2 - ev pre x) + (ev pre x - U * ev (pre.map (·.floor unit)) x)) / U by
      field_simp [U_pos.ne']; ring, abs_div, abs_of_pos U_pos, div_le_iff₀ U_pos]
  linarith [abs_add_le (y * U^2 - ev pre x) (ev pre x - U * ev (pre.map (·.floor unit)) x)]

theorem mul_holds (hx : |x| ≤ 1) {a b : Model} {y z : ℝ} (ha : a.Holds x y) (hb : b.Holds x z) :
    (a.mul b).Holds x (y * z) := by
  apply round_holds hx
  have hhigh := (term_le hx (ev (a.coeff.high b.coeff) x) 6).trans (ev_abs hx _)
  have hsplit : ev a.coeff x * ev b.coeff x =
      ev (a.coeff.low b.coeff) x + ev (a.coeff.high b.coeff) x * x^6 := by
    simp only [ev, Coeffs.low, Coeffs.high, Signed.val_add, Signed.val_mul, zero, Signed.val_pos]
    push_cast; ring
  have hcross := prod_err ha hb
  have hA := ev_abs hx a.coeff
  have hB := ev_abs hx b.coeff
  rw [show y * z * U^2 - ev (a.coeff.low b.coeff) x =
    (y * U * (z * U) - ev a.coeff x * ev b.coeff x) + ev (a.coeff.high b.coeff) x * x^6 by rw [hsplit]; ring]
  refine (abs_add_le _ _).trans ?_
  push_cast
  nlinarith [(by positivity : (0:ℝ) ≤ a.err), (by positivity : (0:ℝ) ≤ b.err)]

theorem linear_holds (hx : |x| ≤ 1) {a : Model} {y : ℝ} (ha : a.Holds x y) (c h : Signed) :
    (a.linear c h).Holds x (y * ((c.val + h.val * x) / U)) := by
  let p := a.coeff
  let pre : Coeffs := ⟨c.mul p.c0, (c.mul p.c1).add (h.mul p.c0), (c.mul p.c2).add (h.mul p.c1),
    (c.mul p.c3).add (h.mul p.c2), (c.mul p.c4).add (h.mul p.c3), (c.mul p.c5).add (h.mul p.c4)⟩
  apply round_holds hx (pre := pre)

  have hsplit : y * ((c.val + h.val * x) / U) * U^2 - ev pre x =
      (c.val + h.val * x) * (y * U - ev p x) + h.val * p.c5.val * x^6 := by
    simp only [pre, ev, Signed.val_add, Signed.val_mul]; push_cast; field_simp [U_pos.ne']; ring
  have hdrop := term_le hx (h.val * p.c5.val : ℝ) 6
  have hlin : |(c.val : ℝ) + h.val * x| ≤ |(c.val : ℝ)| + |(h.val : ℝ)| :=
    (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (h.val : ℝ), abs_nonneg x])
  rw [hsplit]
  calc _ ≤ |(c.val + h.val * x : ℝ)| * |y * U - ev p x| + |h.val * p.c5.val * x^6| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (|(c.val : ℝ)| + |(h.val : ℝ)|) * a.err + |(h.val * p.c5.val : ℝ)| := by gcongr; exact ha
    _ = _ := by push_cast [absolute_val, Signed.val_mul, abs_mul]; ring

theorem above_of_holds {a : Model} {y : ℝ} (h : a.Holds x y) : a.Above x y := by
  unfold Model.Holds Model.Above at *; linarith [(abs_le.1 h).2]

theorem above_add {a b : Model} {y z : ℝ} (ha : a.Above x y) (hb : b.Above x z) :
    (a.add b).Above x (y + z) := by
  unfold Model.Above at *; simp only [Model.add, ev_add]; push_cast; linarith

theorem above_scale {a : Model} {y : ℝ} (ha : a.Above x y) (w : ℕ) :
    (a.scale (.pos w)).Above x (w * y) := by
  unfold Model.Above at *
  simp only [Model.scale, Coeffs.map, ev, Signed.val_mul, Signed.val_pos] at *; push_cast [absolute_val]
  simp only [Signed.val_pos, Int.cast_natCast, Nat.abs_cast]
  nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg w : (0:ℝ) ≤ w)]

theorem upper_ge (hx : |x| ≤ 1) {a : Model} {y : ℝ} (ha : a.Above x y) : y * U ≤ a.upper.val := by
  have odd := fun c k => (abs_le.1 (term_le hx c k)).2
  have even (c : ℝ) {k : ℕ} (hk : Even k) : c * x^k ≤ max 0 c := by
    have := hk.pow_nonneg x
    have : x^k ≤ 1 := by rw [← hk.pow_abs]; exact pow_le_one₀ (abs_nonneg _) hx
    rcases le_total 0 c with h | h <;> nlinarith [le_max_right 0 c, le_max_left 0 c]
  unfold Model.Above at ha
  simp only [Model.upper, Signed.val_add, Signed.val_pos, ev] at *
  push_cast [absolute_val, Signed.positivePart_val]
  linarith [odd a.coeff.c1.val 1, odd a.coeff.c3.val 3, odd a.coeff.c5.val 5,
    even a.coeff.c2.val even_two, even a.coeff.c4.val (by decide : Even 4)]

theorem mag_ge (hx : |x| ≤ 1) {a : Model} {y : ℝ} (ha : a.Holds x y) : |y| * U ≤ a.mag := by
  have := ev_abs hx a.coeff
  unfold Model.Holds at ha; simp only [Model.mag]; push_cast
  rw [← abs_of_pos U_pos, ← abs_mul]
  linarith [abs_sub_abs_le_abs_sub (y * U) (ev a.coeff x)]

end CertCheck.TK
