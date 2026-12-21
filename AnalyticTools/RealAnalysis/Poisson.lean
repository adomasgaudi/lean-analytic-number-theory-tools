import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AnalyticTools.RealAnalysis.Calculus

open Set
open scoped ComplexConjugate

namespace AnalyticTools

noncomputable section

def poisson (k z : ℝ) : ℝ := Real.sinh z / (Real.cosh z - k)

def radialLog (k x : ℝ) : ℝ := Real.log (Real.cosh x - k)

theorem mul_poisson_mono {k : ℝ} (hk : k ≤ 1) :
    MonotoneOn (fun z => z * poisson k z) (Set.Ioi 0) := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < Real.cosh x - k :=
    sub_pos.mpr (hk.trans_lt (Real.one_lt_cosh.mpr hx.ne'))
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun z => z * poisson k z)
        ((Real.cosh x - 1) * (Real.sinh x - x) / (Real.cosh x - k) ^ 2 +
          (1 - k) * (Real.sinh x + x * Real.cosh x) / (Real.cosh x - k) ^ 2) x := by
    have h := (hasDerivAt_id x).mul
      ((Real.hasDerivAt_sinh x).div ((Real.hasDerivAt_cosh x).sub_const k) (hp x hx).ne')
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.div_apply, one_mul]
      field_simp [(hp x hx).ne']
      nlinarith [Real.cosh_sq_sub_sinh_sq x,
      congrArg (fun t => x * t) (Real.cosh_sq_sub_sinh_sq x)]
  refine monotoneOn_of_hasDerivAt (convex_Ioi _) hderiv fun x hx => ?_
  rw [interior_Ioi] at hx
  apply add_nonneg
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_cosh x))
      (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hx.le))) (sq_nonneg _)
  · have hcosh := Real.cosh_pos x
    have hsinh := Real.sinh_nonneg_iff.mpr hx.le
    have hk' := sub_nonneg.mpr hk
    exact div_nonneg (mul_nonneg hk' (add_nonneg hsinh (mul_nonneg hx.le hcosh.le))) (sq_nonneg _)

theorem radial_pos {k x : ℝ} (hk : k ≤ 1) (hx : 0 < x) :
    0 < Real.cosh x - k := sub_pos.mpr (hk.trans_lt (Real.one_lt_cosh.mpr hx.ne'))

theorem radial_deriv {k x : ℝ} (hk : k ≤ 1) (hx : 0 < x) :
    HasDerivAt (radialLog k) (poisson k x) x :=
  ((Real.hasDerivAt_cosh x).sub_const k).log (radial_pos hk hx).ne'

theorem radialLog_mono {κ y z : ℝ} (hκ : κ ≤ 1) (hy : 0 < y) (hyz : y ≤ z) :
    radialLog κ y ≤ radialLog κ z :=
  Real.log_le_log (radial_pos hκ hy) (sub_le_sub_right (Real.cosh_le_cosh.mpr
    (by rwa [abs_of_pos hy, abs_of_pos (hy.trans_le hyz)])) κ)

theorem radial_step_upper {k a b X : ℝ} (hk : k ≤ 1) (ha : 0 < a) (hab : a ≤ b)
    (hbX : b ≤ X) :
    radialLog k b - radialLog k a ≤ X * poisson k X * (Real.log b - Real.log a) := by
  apply log_compare ha hab (fun x hx => radial_deriv hk (ha.trans_le hx.1))
  intro x hx
  exact mul_poisson_mono hk (ha.trans_le hx.1) (ha.trans_le (hab.trans hbX)) (hx.2.trans hbX)

theorem radial_step_lower {k a b : ℝ} (hk : k ≤ 1) (ha : 0 < a) (hab : a ≤ b) :
    a * poisson k a * (Real.log b - Real.log a) ≤ radialLog k b - radialLog k a := by
  have h := log_compare (K := -(a * poisson k a)) (f := fun x => -radialLog k x)
    (f' := fun x => -poisson k x) ha hab (fun x hx => (radial_deriv hk (ha.trans_le hx.1)).neg)
    (fun x hx => by
      rw [mul_neg, neg_le_neg_iff]
      exact mul_poisson_mono hk ha (ha.trans_le hx.1) hx.1)
  linarith

theorem polar_norm_sq {q : ℂ} (hq : ‖q‖ = 1) (x : ℝ) :
    ‖1 - (Real.exp (-x) : ℂ) * q‖ ^ 2 =
      2 * Real.exp (-x) * (Real.cosh x - q.re) := by
  have hq' := congrArg (fun x : ℝ => x ^ 2) hq
  rw [Complex.sq_norm, Complex.normSq_apply] at hq'
  rw [Complex.sq_norm, Complex.normSq_apply, Real.cosh_eq]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero, zero_sub]
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination Real.exp (-x) ^ 2 * hq' - he

theorem polar_log_norm {q : ℂ} (hq : ‖q‖ = 1) {x : ℝ}
    (hx : 1 - (Real.exp (-x) : ℂ) * q ≠ 0) :
    Real.log ‖1 - (Real.exp (-x) : ℂ) * q‖ =
      (Real.log 2 - x + radialLog q.re x) / 2 := by
  have hn := norm_pos_iff.mpr hx
  have hs := polar_norm_sq hq x
  have hp : 0 < Real.cosh x - q.re := by
    have h := hs ▸ (pow_pos hn 2)
    exact pos_of_mul_pos_right h (by positivity)
  have he := congrArg Real.log hs
  rw [Real.log_pow, Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at he
  unfold radialLog
  norm_num only [Nat.cast_ofNat] at he
  linarith

theorem polar_ne_zero_of_pos {q : ℂ} (hq : ‖q‖ = 1) {x : ℝ} (hx : 0 < x) :
    1 - (Real.exp (-x) : ℂ) * q ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hn := congrArg norm he
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    hq, mul_one] at hn
  have hlt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  linarith

end
end AnalyticTools
