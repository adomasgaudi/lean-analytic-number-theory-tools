-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives

open Set Metric Complex

namespace LeanEval.HoloLog

theorem exists_log_on_ball {c : ℂ} {r : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball c r)) (hgne : ∀ z ∈ ball c r, g z ≠ 0) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball c r) ∧ ∀ z ∈ ball c r, g z = Complex.exp (h z) := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, differentiableOn_const 0, fun z hz => ?_⟩
    rw [ball_eq_empty.mpr hr] at hz
    exact absurd hz (notMem_empty z)

  have hderiv : DifferentiableOn ℂ (deriv g) (ball c r) :=
    ((hg.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have hquot : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c r) :=
    hderiv.div hg hgne
  obtain ⟨H, hH⟩ := hquot.isExactOn_ball

  set u : ℂ → ℂ := fun z => g z * Complex.exp (-H z) with hu
  have hud : ∀ z ∈ ball c r, HasDerivAt u 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hHz : HasDerivAt H (deriv g z / g z) z := hH z hz
    have hexp : HasDerivAt (fun w => Complex.exp (-H w))
        (Complex.exp (-H z) * -(deriv g z / g z)) z := (hHz.neg).cexp
    have hprod := hgz.mul hexp
    have hgz0 : g z ≠ 0 := hgne z hz
    have hzero : deriv g z * Complex.exp (-H z)
        + g z * (Complex.exp (-H z) * -(deriv g z / g z)) = 0 := by
      field_simp
      try ring
    rw [hzero] at hprod
    exact hprod

  have hconst : ∀ z ∈ ball c r, u z = u c := by
    intro z hz
    have hdiff : DifferentiableOn ℂ u (ball c r) := fun w hw =>
      (hud w hw).differentiableAt.differentiableWithinAt
    have hfd : ∀ w ∈ ball c r, fderivWithin ℂ u (ball c r) w = 0 := by
      intro w hw
      rw [(hud w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffOn w hw)]
      ext v
      simp
    exact (convex_ball c r).is_const_of_fderivWithin_eq_zero hdiff hfd hz (mem_ball_self hr)
  have hune : u c ≠ 0 := mul_ne_zero (hgne c (mem_ball_self hr)) (Complex.exp_ne_zero _)
  refine ⟨fun z => H z + Complex.log (u c), ?_, fun z hz => ?_⟩
  · exact DifferentiableOn.add (fun w hw => (hH w hw).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _)
  · have h1 : g z * Complex.exp (-H z) = u c := hconst z hz
    rw [Complex.exp_add, Complex.exp_log hune, ← h1,
      show Complex.exp (H z) * (g z * Complex.exp (-H z))
        = g z * (Complex.exp (H z) * Complex.exp (-H z)) from by ring, ← Complex.exp_add]
    simp

end LeanEval.HoloLog
