-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Std.Tactic.BVDecide.Normalize.Prop

open Set Metric Complex
open scoped Topology

namespace LeanEval.TaylorRemainder

theorem step {U : Set ℂ} (hU : U ∈ 𝓝 (0 : ℂ)) {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H U) :
    DifferentiableOn ℂ (dslope H 0) U ∧ ∀ ω, H ω = H 0 + ω * dslope H 0 ω := by
  refine ⟨(Complex.differentiableOn_dslope hU).mpr hH, fun ω => ?_⟩
  have h := sub_smul_dslope H 0 ω
  rw [sub_zero, smul_eq_mul] at h
  linear_combination -h

noncomputable def rem (H : ℂ → ℂ) : ℕ → (ℂ → ℂ)
  | 0 => H
  | (n + 1) => dslope (rem H n) 0

noncomputable def coeff (H : ℂ → ℂ) (n : ℕ) : ℂ := rem H n 0

theorem rem_succ (H : ℂ → ℂ) (m : ℕ) : rem H (m + 1) = rem (dslope H 0) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show rem H (m + 1 + 1) = dslope (rem H (m + 1)) 0 from rfl, ih]; rfl

theorem coeff_succ (H : ℂ → ℂ) (m : ℕ) : coeff H (m + 1) = coeff (dslope H 0) m := by
  rw [coeff, coeff, rem_succ]

theorem eq_at_zero_of_eventuallyEq {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (heq : ∀ᶠ ω in 𝓝[≠] (0 : ℂ), f ω = g ω) : f 0 = g 0 := by
  have h1 : Filter.Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (f 0)) := hf.continuousWithinAt.tendsto
  have h2 : Filter.Tendsto g (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) := hg.continuousWithinAt.tendsto
  exact tendsto_nhds_unique (h1.congr' heq) h2

theorem coeff_of_repr {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H U) {a : ℕ → ℂ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R U) {k : ℕ}
    (hrepr : ∀ ω ∈ U, H ω = (∑ m ∈ Finset.range (k + 1), a m * ω ^ m) + ω ^ (k + 1) * R ω) :
    ∀ m ≤ k, coeff H m = a m := by
  have hUnhds : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds h0
  induction k generalizing H R a with
  | zero =>
      intro m hm
      interval_cases m
      have h := hrepr 0 h0
      rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one] at h
      show H 0 = a 0
      simpa using h
  | succ k ih =>
      have hH0 : H 0 = a 0 := by
        have h := hrepr 0 h0
        rw [Finset.sum_eq_single 0 (fun m _ hm => by rw [zero_pow hm, mul_zero])
          (fun hm => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hm)] at h
        simpa using h

      set S : ℂ → ℂ := fun ω => (∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ m)
        + ω ^ (k + 1) * R ω with hS
      have hds : ∀ ω ∈ U, ω ≠ 0 → dslope H 0 ω = S ω := by
        intro ω hω hne
        have h := hrepr ω hω
        have hsum : (∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ (m + 1))
            = ω * ∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by rw [pow_succ]; ring
        have hsplit : H ω - H 0 = ω * S ω := by
          rw [h, hH0, Finset.sum_range_succ']
          simp only [pow_zero, mul_one]
          rw [hsum, hS]
          ring
        rw [dslope_of_ne _ hne, slope_def_field, sub_zero, hsplit]
        field_simp

      have hHd : DifferentiableOn ℂ (dslope H 0) U :=
        (Complex.differentiableOn_dslope hUnhds).mpr hH
      have hSd : DifferentiableOn ℂ S U := by
        rw [hS]
        refine DifferentiableOn.add ?_ ?_
        · exact DifferentiableOn.fun_sum fun m _ =>
            (differentiableOn_const _).mul ((differentiableOn_id).pow _)
        · exact ((differentiableOn_id).pow _).mul hR
      have hzero : dslope H 0 0 = S 0 := by
        refine eq_at_zero_of_eventuallyEq
          (((hHd 0 h0).differentiableAt hUnhds).continuousAt)
          (((hSd 0 h0).differentiableAt hUnhds).continuousAt) ?_
        filter_upwards [self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ),
          mem_nhdsWithin_of_mem_nhds hUnhds] with ω hω hωU
        exact hds ω hωU hω
      have hall : ∀ ω ∈ U, dslope H 0 ω
          = (∑ m ∈ Finset.range (k + 1), a (m + 1) * ω ^ m) + ω ^ (k + 1) * R ω := by
        intro ω hω
        rcases eq_or_ne ω 0 with rfl | hne
        · exact hzero
        · exact hds ω hω hne
      have hcoeff := ih hHd hR hall
      intro m hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · show H 0 = a 0
        exact hH0
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [coeff_succ]
        exact hcoeff m' (by omega)

end LeanEval.TaylorRemainder
