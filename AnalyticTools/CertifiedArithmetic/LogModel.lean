import AnalyticTools.CertifiedArithmetic.TaylorModel

namespace CertCheck.TK

local notation "U" => ((Taylor.unit : ℤ) : ℝ)

variable {x : ℝ}

theorem logPoly_holds (hx : |x| ≤ 1) {a : Model} {y : ℝ} (h : a.Holds x y) :
    (logPoly a).Holds x (y - y^2 / 2 + y^3 / 3 - y^4 / 4 + y^5 / 5) := by
  have h2 := mul_holds hx h h
  have h3 := mul_holds hx h2 h
  have h4 := mul_holds hx h3 h
  have h5 := mul_holds hx h4 h
  have hsum := add_holds (add_holds (add_holds (add_holds h
    (scale_holds (div_holds hx h2 (d := 2) (by decide)) (.neg 1))) (div_holds hx h3 (d := 3) (by decide)))
    (scale_holds (div_holds hx h4 (d := 4) (by decide)) (.neg 1))) (div_holds hx h5 (d := 5) (by decide))
  simp only [logPoly, Model.force_eq]
  convert hsum using 1; simp only [Signed.val_neg]; push_cast; ring

theorem logUpper_ge {w : ℕ} (hw : 0 < w) : Real.log (w / U) ≤ (logUpper w).val / U := by
  simp only [logUpper, logRound, withNat_eq]
  generalize Taylor.fastLog2 w = k
  have hp : 0 < 2^k := by positivity
  have hab : w - 2^k < w + 2^k := by omega
  have hsq := Nat.pow_lt_pow_left hab two_ne_zero
  have hg := Nat.sub_pos_of_lt hsq

  have hnum : logNumerator (w - 2^k) (w + 2^k) ((w + 2^k) * (w + 2^k)) =
      let a := w - 2^k; let b := w + 2^k
      (2 * ((45045 * a * b^14 + 15015 * a^3 * b^12 + 9009 * a^5 * b^10 + 6435 * a^7 * b^8 + 5005 * a^9 * b^6 +
        4095 * a^11 * b^4 + 3465 * a^13 * b^2) * (b^2 - a^2) + 45045 * a^15 * b^2), 45045 * b^15 * (b^2 - a^2)) := by
    simp only [logNumerator, withNat_eq, ← pow_two]; congr 1 <;> ring_nf
  rw [hnum]; dsimp only

  refine le_trans ?_ (div_le_div_of_nonneg_right (Signed.ceil_ge _ (by positivity)) U_pos.le)
  simp only [Signed.val_times, Signed.val_add, Signed.val_pos, Signed.val_diff]

  have hratio : (w:ℝ) * (w + 2^k - (w - 2^k : ℕ)) ≤ (w + 2^k + (w - 2^k : ℕ)) * 2^k := by
    rcases le_total (2^k) w with h | h
    · rw [Nat.cast_sub h]; push_cast; apply le_of_eq; ring
    · rw [Nat.sub_eq_zero_of_le h]; push_cast
      nlinarith [mul_le_mul_of_nonneg_left (by exact_mod_cast h : (w:ℝ) ≤ 2^k)
        (by positivity : (0:ℝ) ≤ w + 2^k)]
  have hAB : ((w - 2^k : ℕ) : ℝ) < w + 2^k := by exact_mod_cast hab

  have hsplit : Real.log (w / U) = Real.log (w / 2^k) + ((k:ℝ) - 112) * Real.log 2 := by
    rw [show (w:ℝ) / U = (w / 2^k) * (2:ℝ)^((k:ℤ) - 112) by
      rw [zpow_sub₀ two_ne_zero]; norm_num [Taylor.unit]; field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_zpow]; push_cast; ring
  push_cast [Nat.cast_sub hsq.le]
  have hA : (0:ℝ) ≤ ((w - 2^k : ℕ) : ℝ) := by positivity
  generalize ((w - 2^k : ℕ) : ℝ) = A at *
  have hB : (0:ℝ) < w + 2^k := by positivity
  set B : ℝ := w + 2^k
  set t := A / B
  have ht1 : t < 1 := (div_lt_one hB).2 hAB

  have hseries : Real.log (w / 2^k) ≤
      2 * (∑ i ∈ Finset.range 7, t^(2 * i + 1) / (2 * i + 1) + t^(2 * 7 + 1) / (1 - t^2)) := by
    have := Real.log_div_le_sum_range_add (by positivity) ht1 7
    have h2 : (w:ℝ) / 2^k ≤ (1 + t) / (1 - t) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      simp only [t]; field_simp; linarith
    linarith [Real.log_le_log (by positivity) h2]

  have hlog2 : ((k:ℝ) - 112) * Real.log 2 ≤
      ((k:ℝ) - 112) * ((if Nat.ble 112 k = true then 6931471808 else 6931471803 : ℝ) / 10000000000) := by
    split_ifs with h
    · have := Nat.le_of_ble_eq_true h
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by simp; exact_mod_cast this)
    · have : k < 112 := by simpa [Nat.ble_eq] using h
      exact mul_le_mul_of_nonpos_left (by linarith [Real.log_two_gt_d9]) (by simp; exact_mod_cast this.le)
  have h1 : B^2 - A^2 ≠ 0 := by nlinarith
  have hU := U_pos.ne'
  generalize (if Nat.ble 112 k = true then (6931471808:ℝ) else 6931471803) = c at hlog2 ⊢
  calc Real.log (w / U) = _ := hsplit
    _ ≤ _ := add_le_add hseries hlog2
    _ = _ := by simp only [t]; norm_num [Finset.sum_range_succ]; field_simp; ring

private theorem constant_above (hx : |x| ≤ 1) {m : Model} {y : ℝ} (hm : m.Holds x y) (hy : 0 < y) :
    (Model.point (logUpper (max 1 m.upper.positivePart))).Above x (Real.log y) := by
  have hup := upper_ge hx (above_of_holds hm)
  have hle : y ≤ (max 1 m.upper.positivePart : ℕ) / U := by
    rw [le_div_iff₀ U_pos]; push_cast [Signed.positivePart_val] at *
    linarith [le_max_right (1:ℝ) (max 0 (m.upper.val : ℝ)), le_max_right 0 (m.upper.val : ℝ)]
  have := (Real.log_le_log hy hle).trans
    (logUpper_ge (by have := le_max_left 1 m.upper.positivePart; omega))
  unfold Model.Above; simp [Model.point, ev, Coeffs.constant, zero]
  rwa [← le_div_iff₀ U_pos]

theorem logModel_above (hx : |x| ≤ 1) {m : Model} {y : ℝ} (hm : m.Holds x y) (hy : 0 < y) :
    (logModel m).Above x (Real.log y) := by
  simp only [logModel, withNat_eq, Model.force_eq]
  split_ifs with h0 h1
  · exact constant_above hx hm hy
  ·
    set a := m.coeff.c0.positivePart
    have ha : 0 < a := Nat.pos_of_ne_zero (by simpa [Nat.beq_eq] using h0)
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    set eta := ((m.scale (.pos unit)).div a).add (Model.point (.neg unit))
    set t := U * y / a - 1
    have ht : eta.Holds x t := by
      convert add_holds (div_holds hx (scale_holds hm (.pos unit)) ha) (point_holds (x := x) (.neg unit))
        using 1
      simp only [t, Signed.val_pos, Signed.val_neg]; push_cast [unit_cast]; field_simp [U_pos.ne']; ring

    have hsmall : (eta.mag : ℝ) * 4 ≤ U := by rw [← unit_cast]; exact_mod_cast Nat.le_of_ble_eq_true h1
    have htm : |t| ≤ eta.mag / U := by rw [le_div_iff₀ U_pos]; exact mag_ge hx ht
    have ht4 : |t| ≤ 1 / 4 := htm.trans (by rw [div_le_iff₀ U_pos]; linarith)

    have hT := Real.abs_log_sub_add_sum_range_le (show |-t| < 1 by rw [abs_neg]; linarith) 5
    norm_num [Finset.sum_range_succ, abs_neg] at hT
    have hrem : |t|^6 / (1-|t|) ≤ 2 * (eta.mag / U)^6 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg t) htm 6, pow_nonneg (abs_nonneg t) 6]
    have hL : Real.log (1 + t) ≤ t - t^2 / 2 + t^3 / 3 - t^4 / 4 + t^5 / 5 + 2 * (eta.mag / U)^6 := by
      linarith [(abs_le.1 hT).1, (abs_le.1 hT).2]

    have hc := (Signed.ceilNat_spec (2 * eta.mag^6) (unit^5) (pow_pos (by decide) 5)).1
    push_cast [unit_cast] at hc
    have hremU : 2 * ((eta.mag : ℝ) / U)^6 * U ≤ Signed.ceilNat (2 * eta.mag^6) (unit^5) := by
      rw [div_pow, show 2 * ((eta.mag:ℝ)^6 / U^6) * U = 2 * eta.mag^6 / U^5 by field_simp [U_pos.ne'],
        div_le_iff₀ (pow_pos U_pos 5)]
      linarith
    have hlog : Real.log y = Real.log (a / U) + Real.log (1 + t) := by
      rw [← Real.log_mul (div_pos ha' U_pos).ne'
        (by simp only [t]; have := div_pos (mul_pos U_pos hy) ha'; linarith)]
      congr 1; simp only [t]; field_simp; rw [eq_div_iff U_pos.ne']; ring
    have hP := above_of_holds (add_holds (point_holds (x := x) (logUpper a)) (logPoly_holds hx ht))
    have hup := logUpper_ge ha
    unfold Model.Above at hP ⊢
    push_cast
    rw [hlog]
    linarith [mul_le_mul_of_nonneg_right hup U_pos.le, mul_le_mul_of_nonneg_right hL U_pos.le]
  · exact constant_above hx hm hy

end CertCheck.TK
