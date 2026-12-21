-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

open Set Filter Metric Complex
open scoped Topology

namespace LeanEval.HoloInverse

variable {U V : Set ℂ} {f : ℂ → ℂ}

theorem not_eventually_const (hUo : IsOpen U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ¬ (∀ᶠ z in 𝓝 z₀, f z = f z₀) := by
  intro hconst
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hconst.and (hUo.mem_nhds hz₀))
  set z₁ : ℂ := z₀ + (ε / 2 : ℝ) with hz₁
  have hmem : z₁ ∈ ball z₀ ε := by
    simp only [hz₁, mem_ball, dist_eq, add_sub_cancel_left]
    simpa using by simpa [abs_of_pos, hε] using (half_lt_self hε)
  obtain ⟨heq, hmemU⟩ := hball hmem
  have : z₁ = z₀ := hinj hmemU hz₀ heq
  simp only [hz₁, add_eq_left, Complex.ofReal_eq_zero] at this
  linarith

theorem isOpen_image (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {W : Set ℂ} (hWo : IsOpen W) (hWU : W ⊆ U) : IsOpen (f '' W) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzW, rfl⟩
  have hanz : AnalyticAt ℂ f z := (hf.analyticOnNhd hUo) z (hWU hzW)
  rcases hanz.eventually_constant_or_nhds_le_map_nhds with hconst | hmap
  · exact absurd hconst (not_eventually_const hUo hinj (hWU hzW))
  · exact hmap (image_mem_map (hWo.mem_nhds hzW))

theorem continuousOn_invFunOn (hUo : IsOpen U) (hVo : IsOpen V) (hf : DifferentiableOn ℂ f U)
    (hbij : BijOn f U V) : ContinuousOn (Function.invFunOn f U) V := by
  set g := Function.invFunOn f U with hg
  have hleft : ∀ z ∈ U, g (f z) = z := hbij.injOn.leftInvOn_invFunOn
  have hright : ∀ w ∈ V, f (g w) = w := hbij.surjOn.rightInvOn_invFunOn
  have hmaps : ∀ w ∈ V, g w ∈ U := fun w hw => hbij.surjOn.mapsTo_invFunOn hw
  rw [continuousOn_open_iff hVo]
  intro t hto
  have hset : V ∩ g ⁻¹' t = f '' (U ∩ t) := by
    ext w
    constructor
    · rintro ⟨hwV, hwt⟩
      exact ⟨g w, ⟨hmaps w hwV, hwt⟩, hright w hwV⟩
    · rintro ⟨z, ⟨hzU, hzt⟩, rfl⟩
      exact ⟨hbij.mapsTo hzU, by simp only [mem_preimage, hleft z hzU]; exact hzt⟩
  rw [hset]
  exact isOpen_image hUo hf hbij.injOn (hUo.inter hto) inter_subset_left

theorem differentiableOn_invFunOn (hUo : IsOpen U) (hUc : IsPreconnected U) (hVo : IsOpen V)
    (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V)
    {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hd₀ : deriv f x₀ ≠ 0) :
    DifferentiableOn ℂ (Function.invFunOn f U) V := by
  set g := Function.invFunOn f U with hg
  have hright : ∀ w ∈ V, f (g w) = w := hbij.surjOn.rightInvOn_invFunOn
  have hmaps : ∀ w ∈ V, g w ∈ U := fun w hw => hbij.surjOn.mapsTo_invFunOn hw
  have hcont : ContinuousOn g V := continuousOn_invFunOn hUo hVo hf hbij
  have hcontAt : ∀ w ∈ V, ContinuousAt g w := fun w hw =>
    hcont.continuousAt (hVo.mem_nhds hw)
  have hderivAn : AnalyticOnNhd ℂ (deriv f) U := (hf.deriv hUo).analyticOnNhd hUo

  have hstep : ∀ w ∈ V, deriv f (g w) ≠ 0 → DifferentiableAt ℂ g w := by
    intro w hw hne
    have hfd : HasDerivAt f (deriv f (g w)) (g w) :=
      ((hf.differentiableAt (hUo.mem_nhds (hmaps w hw)))).hasDerivAt
    have hfg : ∀ᶠ y in 𝓝 w, f (g y) = y := by
      filter_upwards [hVo.mem_nhds hw] with y hy using hright y hy
    exact (HasDerivAt.of_local_left_inverse (hcontAt w hw) hfd hne hfg).differentiableAt

  intro w₀ hw₀
  by_cases hne : deriv f (g w₀) ≠ 0
  · exact (hstep w₀ hw₀ hne).differentiableWithinAt
  push_neg at hne
  have hpunct : ∀ᶠ z in 𝓝[≠] (g w₀), deriv f z ≠ 0 := by
    rcases (hderivAn (g w₀) (hmaps w₀ hw₀)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := hderivAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hmaps w₀ hw₀) h
      exact hd₀ (this hx₀)
    · exact h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpunct
  set B : Set ℂ := V ∩ g ⁻¹' (ball (g w₀) ε) with hB
  have hBo : IsOpen B := by
    have := (continuousOn_open_iff hVo).mp hcont (ball (g w₀) ε) isOpen_ball
    exact this
  have hw₀B : w₀ ∈ B := ⟨hw₀, by simp [hε]⟩
  have hBdiff : DifferentiableOn ℂ g (B \ {w₀}) := by
    intro w hw
    refine (hstep w hw.1.1 ?_).differentiableWithinAt
    have hginj : g w ≠ g w₀ := by
      intro hEq
      apply hw.2
      have : f (g w) = f (g w₀) := by rw [hEq]
      rw [hright w hw.1.1, hright w₀ hw₀] at this
      simp [this]
    exact hball ⟨hw.1.2, hginj⟩
  have := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hBo.mem_nhds hw₀B)).mp ⟨hBdiff, hcontAt w₀ hw₀⟩
  exact ((this.differentiableAt (hBo.mem_nhds hw₀B))).differentiableWithinAt

end LeanEval.HoloInverse
