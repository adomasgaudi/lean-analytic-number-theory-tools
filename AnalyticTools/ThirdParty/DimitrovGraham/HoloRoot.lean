-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.BranchLogRoot
import AnalyticTools.ThirdParty.DimitrovGraham.HoloLog

open Set Metric Complex
open scoped Topology

namespace LeanEval.HoloRoot

theorem eq_of_sq_eq_one {u : ℂ → ℂ} {B : Set ℂ} (hBo : IsOpen B) (hBc : IsPreconnected B)
    (hu : ContinuousOn u B) (hsq : ∀ z ∈ B, u z ^ 2 = 1) {z₀ z₁ : ℂ} (h0 : z₀ ∈ B) (h1 : z₁ ∈ B) :
    u z₁ = u z₀ := by
  have hvals : ∀ z ∈ B, u z = 1 ∨ u z = -1 := by
    intro z hz
    have h := hsq z hz
    have hfac : (u z - 1) * (u z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with hx | hx
    · exact Or.inl (by linear_combination hx)
    · exact Or.inr (by linear_combination hx)
  have key : ∀ a b : ℂ, a ∈ B → b ∈ B → u a = 1 → u b = -1 → False := by
    intro a b ha hb hua hub
    set V₁ : Set ℂ := B ∩ u ⁻¹' (ball (1 : ℂ) 1) with hV₁
    set V₂ : Set ℂ := B ∩ u ⁻¹' (ball (-1 : ℂ) 1) with hV₂
    have hV₁o : IsOpen V₁ := hu.isOpen_inter_preimage hBo isOpen_ball
    have hV₂o : IsOpen V₂ := hu.isOpen_inter_preimage hBo isOpen_ball
    have hcov : B ⊆ V₁ ∪ V₂ := by
      intro z hz
      rcases hvals z hz with h | h
      · exact Or.inl ⟨hz, by simp [mem_preimage, h]⟩
      · exact Or.inr ⟨hz, by simp [mem_preimage, h]⟩
    have hne₁ : (B ∩ V₁).Nonempty := ⟨a, ha, ha, by simp [mem_preimage, hua]⟩
    have hne₂ : (B ∩ V₂).Nonempty := ⟨b, hb, hb, by simp [mem_preimage, hub]⟩
    obtain ⟨z, -, hz₁, hz₂⟩ := hBc V₁ V₂ hV₁o hV₂o hcov hne₁ hne₂
    have hd₁ : ‖u z - 1‖ < 1 := by
      have := hz₁.2
      simpa [mem_preimage, mem_ball, Complex.dist_eq] using this
    have hd₂ : ‖u z + 1‖ < 1 := by
      have := hz₂.2
      simpa [mem_preimage, mem_ball, Complex.dist_eq, sub_neg_eq_add] using this
    have : (2 : ℝ) < 2 := by
      calc (2 : ℝ) = ‖(u z + 1) - (u z - 1)‖ := by
            rw [show (u z + 1) - (u z - 1) = 2 by ring]
            simp
        _ ≤ ‖u z + 1‖ + ‖u z - 1‖ := norm_sub_le _ _
        _ < 1 + 1 := by linarith
        _ = 2 := by norm_num
    linarith
  rcases hvals z₀ h0 with a | a <;> rcases hvals z₁ h1 with b | b
  · rw [a, b]
  · exact absurd (key z₀ z₁ h0 h1 a b) not_false
  · exact absurd (key z₁ z₀ h1 h0 b a) not_false
  · rw [a, b]

theorem exists_holo_sqrt {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s U ∧ ∀ z ∈ U, s z ^ 2 = f z := by
  obtain ⟨s, hsc, hspow⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hf.continuousOn
    (by
      rintro ⟨z, hz, hz0⟩
      exact hne z hz hz0) (n := 2) two_ne_zero
  refine ⟨s, fun z₀ hz₀ => ?_, fun z hz => hspow z⟩

  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  have hfB : DifferentiableOn ℂ f (ball z₀ ε) := hf.mono hball
  have hneB : ∀ z ∈ ball z₀ ε, f z ≠ 0 := fun z hz => hne z (hball hz)
  obtain ⟨h, hhd, hhf⟩ := LeanEval.HoloLog.exists_log_on_ball hfB hneB
  set r : ℂ → ℂ := fun z => Complex.exp (h z / 2) with hr
  have hrd : DifferentiableOn ℂ r (ball z₀ ε) := fun z hz =>
    ((hhd z hz).div_const 2).cexp
  have hrsq : ∀ z ∈ ball z₀ ε, r z ^ 2 = f z := by
    intro z hz
    rw [hr, ← Complex.exp_nat_mul, hhf z hz]
    congr 1
    push_cast
    ring
  have hrne : ∀ z ∈ ball z₀ ε, r z ≠ 0 := fun z _ => Complex.exp_ne_zero _

  set u : ℂ → ℂ := fun z => s z / r z with hu
  have huc : ContinuousOn u (ball z₀ ε) :=
    (hsc.mono hball).div (hrd.continuousOn) hrne
  have husq : ∀ z ∈ ball z₀ ε, u z ^ 2 = 1 := by
    intro z hz
    rw [hu, div_pow, hspow z, ← hrsq z hz]
    exact div_self (pow_ne_zero 2 (hrne z hz))
  have hconst : ∀ z ∈ ball z₀ ε, u z = u z₀ := fun z hz =>
    eq_of_sq_eq_one isOpen_ball (convex_ball z₀ ε).isPreconnected huc husq
      (mem_ball_self hε) hz

  have hseq : ∀ z ∈ ball z₀ ε, s z = u z₀ * r z := by
    intro z hz
    have hcz := hconst z hz
    have hrz : r z ≠ 0 := hrne z hz
    rw [← hcz]
    show s z = s z / r z * r z
    field_simp
  have hsd : DifferentiableOn ℂ s (ball z₀ ε) := by
    refine DifferentiableOn.congr (f := fun z => u z₀ * r z) ?_ hseq
    exact (differentiableOn_const _).mul hrd
  exact ((hsd z₀ (mem_ball_self hε)).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hε))).differentiableWithinAt

end LeanEval.HoloRoot
