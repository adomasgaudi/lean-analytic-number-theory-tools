import AnalyticTools.MahlerMeasure.Roots
import AnalyticTools.MahlerMeasure.ResultantLog
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Set Polynomial

namespace AnalyticTools.Trace

private theorem norm_le_on_disk {f : ℂ → ℂ} (hd : Differentiable ℂ f) {R M : ℝ} (hR : 0 < R)
    (hM : ∀ z, ‖z‖ = R → ‖f z‖ ≤ M) {z : ℂ} (hz : ‖z‖ ≤ R) : ‖f z‖ ≤ M :=
  Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0 : ℂ)) (r := R))
    hd.diffContOnCl (fun w hw => hM w (by
      simpa [frontier_ball (0 : ℂ) hR.ne', dist_zero_right] using hw))
    (by simpa [closure_ball (0 : ℂ) hR.ne', dist_zero_right] using hz)

open Complex.HadamardThreeLines in

theorem norm_le_of_circle_caps {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    {T F B : ℝ} (hT : 0 < T)
    (hF : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ Real.exp F)
    (hB : ∀ z, ‖z‖ = Real.exp T → ‖f z‖ ≤ Real.exp B)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp T) :
    ‖f z‖ ≤ Real.exp (F + (B - F) / T * max 0 (Real.log ‖z‖)) := by
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left (Real.log_nonpos (norm_nonneg _) h), mul_zero, add_zero]
    exact norm_le_on_disk hd zero_lt_one hF h
  have hpos : 0 < ‖z‖ := zero_lt_one.trans (lt_of_not_ge h)
  have hl : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (lt_of_not_ge h).le
  have hi := norm_le_interp_of_mem_verticalClosedStrip' (f := f ∘ Complex.exp) hT
    (z := z.log) (by rw [verticalClosedStrip, mem_preimage, Complex.log_re]
                     exact ⟨hl, (Real.log_le_iff_le_exp hpos).mpr hz⟩)
    (hd.comp Complex.differentiable_exp).diffContOnCl ⟨Real.exp B, by
      rintro _ ⟨w, hw, rfl⟩
      exact norm_le_on_disk hd (Real.exp_pos T) hB (by rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr hw.2)⟩
    (fun w (hw : w.re = 0) => hF _ (by rw [Complex.norm_exp, hw, Real.exp_zero]))
    (fun w (hw : w.re = T) => hB _ (by rw [Complex.norm_exp, hw]))
  rw [Function.comp_apply, Complex.exp_log (norm_pos_iff.mp hpos), Complex.log_re, sub_zero, sub_zero,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add] at hi
  rw [max_eq_right hl]
  convert hi using 2
  ring

noncomputable def evalAux (Q : ℤ[X]) (z : ℂ) : ℂ := (Q.map (algebraMap ℤ ℂ)).eval z

theorem sum_log_signed_eval_nonneg {P Q : ℤ[X]} (hm : P.Monic) (η : ℤ) (m : ℕ)
    (hne : ∀ a ∈ rts P, evalAux Q ((η : ℂ) * a ^ m) ≠ 0) :
    0 ≤ ((rts P).map (fun a => Real.log ‖evalAux Q ((η : ℂ) * a ^ m)‖)).sum := by
  have e (a : ℂ) : evalAux (Q.comp (Polynomial.C η * X ^ m)) a = evalAux Q ((η : ℂ) * a ^ m) := by
    simp [evalAux, map_comp, eval_comp]
  have h := sum_log_norm_eval_nonneg hm (F := Q.comp (Polynomial.C η * X ^ m)) fun a ha => by
    change evalAux _ a ≠ 0; rw [e]; exact hne a ha
  change 0 ≤ ((rts P).map fun a => Real.log ‖evalAux (Q.comp _) a‖).sum at h
  simpa only [e] using h

end AnalyticTools.Trace
