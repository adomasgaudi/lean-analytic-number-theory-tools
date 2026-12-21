import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import AnalyticTools.RealAnalysis.Calculus

namespace AnalyticTools

open Finset

noncomputable section

def fejer (N : ℕ) (z : ℂ) : ℝ :=
  1 + 2 * ∑ n ∈ Ico 1 N, (1 - (n : ℝ) / N) * (z ^ n).re

def J (L : ℕ) (X : ℝ) : ℝ :=
  let t := 2 * (L : ℝ) * X
  2 * (L : ℝ) * (t - 1 + Real.exp (-t)) / t ^ 2

private theorem triangle (z : ℂ) (N : ℕ) :
    ∑ n ∈ range N, ((N : ℂ) - n) * z ^ n = ∑ n ∈ range N, ∑ k ∈ range (n + 1), z ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ (fun n => ∑ k ∈ range (n + 1), z ^ k), ← ih]
    simp only [sum_range_succ, Nat.cast_succ, add_sub_right_comm _ (1 : ℂ), add_mul, one_mul,
      sum_add_distrib]
    ring

private theorem mul_fejer {N : ℕ} (hN : 0 < N) (z : ℂ) :
    N * fejer N z = 2 * (∑ n ∈ range N, ∑ k ∈ range (n + 1), z ^ k).re - N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have e (n : ℕ) : (((N : ℂ) - n) * z ^ n).re = N * ((1 - (n : ℝ) / N) * (z ^ n).re) := by
    rw [show (N : ℂ) - n = ((N - n : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
    field_simp
  rw [← triangle, Complex.re_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot hN, zero_add]
  simp only [e, fejer, ← mul_sum, Nat.cast_zero, zero_div, sub_zero, pow_zero, Complex.one_re,
    mul_one, Complex.natCast_re]
  ring

theorem fejer_nonneg {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ fejer N z := by
  have key (N : ℕ) : 2 * (∑ n ∈ range N, ∑ k ∈ range (n + 1), z ^ k).re - N =
      ‖∑ k ∈ range N, z ^ k‖ ^ 2 + (1 - ‖z‖ ^ 2) * ∑ n ∈ range N, ‖∑ k ∈ range n, z ^ k‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hsq (w : ℂ) : ‖w + 1‖ ^ 2 = ‖w‖ ^ 2 + 2 * w.re + 1 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.one_re, Complex.one_im]
        ring
      rw [sum_range_succ (fun n => ∑ k ∈ range (n + 1), z ^ k),
        sum_range_succ (fun n => ‖∑ k ∈ range n, z ^ k‖ ^ 2), geom_sum_succ, hsq, norm_mul,
        Complex.add_re, Complex.add_re, Complex.one_re]
      push_cast
      linear_combination ih
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h := mul_fejer hN z
  rw [key] at h
  exact nonneg_of_mul_nonneg_right (h ▸ add_nonneg (sq_nonneg _)
    (mul_nonneg h1 (sum_nonneg fun _ _ => sq_nonneg _))) (by exact_mod_cast hN)

theorem fejer_closed {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : z ≠ 1) :
    fejer N z = 1 + 2 * (z / (1 - z)).re - 2 / N * (z * (1 - z ^ N) / (1 - z) ^ 2).re := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h2 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hS (N : ℕ) : ∑ n ∈ range N, ∑ k ∈ range (n + 1), z ^ k =
      N * (1 + z / (1 - z)) - z * (1 - z ^ N) / (1 - z) ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih, geom_sum_eq hz]
      push_cast
      field_simp
      ring
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h := mul_fejer hN z
  rw [hS, Complex.sub_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re,
    Complex.one_re] at h
  apply mul_left_cancel₀ hN'
  rw [h]
  field_simp
  ring

theorem poisson_kernel_eq {z : ℂ} (hz : z ≠ 1) :
    1 + 2 * (z / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have h : Complex.normSq (1 - z) ≠ 0 := Complex.normSq_eq_zero.not.mpr (sub_ne_zero.mpr hz.symm)
  rw [Complex.div_re, Complex.sq_norm, Complex.sq_norm]
  field_simp
  simp [Complex.normSq_apply]
  ring

private theorem exp_neg_bounds {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-x) ^ 2 ≤ x * (1 + Real.exp (-x) ^ 2) ∧
      2 * x * Real.exp (-x) ≤ 1 - Real.exp (-x) ^ 2 := by
  have hua : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have e1 : x * (Real.exp x * Real.exp (-x)) = x := by rw [hua, mul_one]
  have h1 := cube_le_mul_cosh_sub_sinh hx.le
  have h2 := Real.self_le_sinh_iff.mpr hx.le
  rw [Real.cosh_eq, Real.sinh_eq] at h1
  rw [Real.sinh_eq] at h2
  have ha := Real.exp_pos (-x)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 ha.le,
    pow_pos hx 3, mul_pos ha (pow_pos hx 3)]

theorem J_le_fejer {L d : ℕ} (hL : 0 < L) (hd : 0 < d) {X : ℝ} (hX : 0 < X) :
    J L X ≤ fejer (L * d) (Real.exp (-2 * X / d) : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hx : 0 < X / d := div_pos hX hd'
  have hq : Real.exp (-2 * X / d) = Real.exp (-(X / d)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hqN : Real.exp (-2 * X / d) ^ (L * d) = Real.exp (-(2 * L * X)) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hJ : J L X * d = 2 / (2 * X / d) -
      2 * (1 - Real.exp (-(2 * L * X))) / (L * d) * (1 / (2 * X / d) ^ 2) := by
    simp only [J]
    field_simp
    ring
  have hB : 0 ≤ 1 - Real.exp (-(2 * L * X)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  obtain ⟨b1, b2⟩ := exp_neg_bounds hx
  have ha0 := Real.exp_pos (-(X / d))
  have h1 : 0 < 1 - Real.exp (-(X / d)) ^ 2 := by nlinarith
  rw [le_div_iff₀ hd', hJ, fejer_closed (Nat.mul_pos hL hd) (Complex.ofReal_eq_one.not.mpr (by rw [hq]; exact (sub_pos.mp h1).ne)),
    show (Real.exp (-2 * X / d) : ℂ) / (1 - Real.exp (-2 * X / d)) =
      ((Real.exp (-2 * X / d) / (1 - Real.exp (-2 * X / d)) : ℝ) : ℂ) by norm_cast,
    show (Real.exp (-2 * X / d) : ℂ) * (1 - Real.exp (-2 * X / d) ^ (L * d)) /
      (1 - Real.exp (-2 * X / d)) ^ 2 = ((Real.exp (-2 * X / d) * (1 - Real.exp (-2 * X / d) ^ (L * d)) /
        (1 - Real.exp (-2 * X / d)) ^ 2 : ℝ) : ℂ) by norm_cast,
    Complex.ofReal_re, Complex.ofReal_re, hqN, hq]
  push_cast
  generalize Real.exp (-(X / d)) = a at *
  generalize 1 - Real.exp (-(2 * L * X)) = B at *
  have i1 : 2 / (2 * X / d) ≤ 1 + 2 * (a ^ 2 / (1 - a ^ 2)) := by
    rw [show 2 / (2 * X / d) = 1 / (X / d) by field_simp,
      show 1 + 2 * (a ^ 2 / (1 - a ^ 2)) = (1 + a ^ 2) / (1 - a ^ 2) by field_simp; ring,
      div_le_div_iff₀ hx h1]
    linarith
  have i2 : a ^ 2 / (1 - a ^ 2) ^ 2 ≤ 1 / (2 * X / d) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos h1 2) (pow_pos (div_pos (mul_pos two_pos hX) hd') 2)]
    linarith [pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two hx.le) ha0.le) b2 2,
      show a ^ 2 * (2 * X / d) ^ 2 = (2 * (X / d) * a) ^ 2 by ring]
  calc _ ≤ 1 + 2 * (a ^ 2 / (1 - a ^ 2)) - 2 * B / (L * d) * (a ^ 2 / (1 - a ^ 2) ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left i2 (div_nonneg (by linarith) (by positivity) :
          0 ≤ 2 * B / (L * d))]
    _ = _ := by ring

end
end AnalyticTools
