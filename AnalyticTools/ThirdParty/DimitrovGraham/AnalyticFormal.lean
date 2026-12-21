-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial
import AnalyticTools.ThirdParty.DimitrovGraham.TaylorRemainder

open Polynomial PowerSeries Set Metric
open scoped Topology

namespace LeanEval.AnalyticFormal

theorem X_pow_dvd_sub_sq {Q : ℂ[X]} {t : PowerSeries ℂ} (htQ : t ^ 2 = (Q : PowerSeries ℂ))
    (k : ℕ) : (Polynomial.X : ℂ[X]) ^ (k + 1) ∣ (Q - (PowerSeries.trunc (k + 1) t) ^ 2) := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, sub_eq_zero]
  have hQ : Q.coeff m = PowerSeries.coeff m (t ^ 2) := by
    rw [htQ, Polynomial.coeff_coe]
  rw [hQ, sq, sq, PowerSeries.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hmem := List.Nat.mem_antidiagonal.mp hij
  have h1 : ij.1 < k + 1 := by omega
  have h2 : ij.2 < k + 1 := by omega
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos h1, if_pos h2]

set_option maxHeartbeats 1600000 in

theorem coeff_eq_of_sq {U : Set ℂ} (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) {S : ℂ → ℂ}
    (hS : DifferentiableOn ℂ S U) (hS0 : S 0 = 1) {Q : ℂ[X]}
    (hSQ : ∀ ω ∈ U, S ω ^ 2 = Q.eval ω) {t : PowerSeries ℂ}
    (ht0 : PowerSeries.constantCoeff t = 1) (htQ : t ^ 2 = (Q : PowerSeries ℂ)) (k : ℕ) :
    LeanEval.TaylorRemainder.coeff S k = PowerSeries.coeff k t := by
  classical
  set G : ℂ[X] := PowerSeries.trunc (k + 1) t with hG
  obtain ⟨P, hP⟩ := X_pow_dvd_sub_sq htQ k

  have hG0 : G.eval 0 = 1 := by
    rw [hG, ← Polynomial.coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, if_pos (by omega)]
    simpa using ht0
  have hcont : ContinuousOn (fun ω => S ω + G.eval ω) U :=
    hS.continuousOn.add (Polynomial.continuous_aeval G).continuousOn
  have hne0 : S 0 + G.eval 0 = 2 := by rw [hS0, hG0]; norm_num
  have hopen : ∃ ε > 0, ball (0 : ℂ) ε ⊆ U ∧ ∀ ω ∈ ball (0 : ℂ) ε, S ω + G.eval ω ≠ 0 := by
    have hcontAt : ContinuousAt (fun ω => S ω + G.eval ω) 0 :=
      ((hS 0 h0).differentiableAt (hUo.mem_nhds h0)).continuousAt.add
        (Polynomial.continuous_aeval G).continuousAt
    have hev : ∀ᶠ ω in 𝓝 (0 : ℂ), S ω + G.eval ω ≠ 0 := by
      have := hcontAt.eventually_ne (by rw [hne0]; norm_num : (S 0 + G.eval 0) ≠ 0)
      exact this
    obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hev.and (hUo.mem_nhds h0))
    exact ⟨ε₁, hε₁, fun ω hω => (hball₁ hω).2, fun ω hω => (hball₁ hω).1⟩
  obtain ⟨ε, hε, hsub, hnz⟩ := hopen
  set B : Set ℂ := ball (0 : ℂ) ε with hB

  set R : ℂ → ℂ := fun ω => P.eval ω / (S ω + G.eval ω) with hR
  have hrepr : ∀ ω ∈ B, S ω
      = (∑ m ∈ Finset.range (k + 1), (PowerSeries.coeff m t) * ω ^ m) + ω ^ (k + 1) * R ω := by
    intro ω hω
    have hQω : S ω ^ 2 = Q.eval ω := hSQ ω (hsub hω)
    have hPω : Q.eval ω - (G.eval ω) ^ 2 = ω ^ (k + 1) * P.eval ω := by
      have := congrArg (fun q => Polynomial.eval ω q) hP
      simpa using this
    have hfac : (S ω - G.eval ω) * (S ω + G.eval ω) = ω ^ (k + 1) * P.eval ω := by
      have : S ω ^ 2 - (G.eval ω) ^ 2 = ω ^ (k + 1) * P.eval ω := by
        rw [hQω]; exact hPω
      linear_combination this
    have hsum : G.eval ω = ∑ m ∈ Finset.range (k + 1), (PowerSeries.coeff m t) * ω ^ m := by
      rw [hG, Polynomial.eval_eq_sum_range' (n := k + 1) ?_]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [PowerSeries.coeff_trunc, if_pos (Finset.mem_range.mp hm)]
      · exact PowerSeries.natDegree_trunc_lt t k
    have hne : S ω + G.eval ω ≠ 0 := hnz ω hω
    have key : ω ^ (k + 1) * (P.eval ω / (S ω + G.eval ω)) = S ω - G.eval ω := by
      rw [mul_div_assoc', ← hfac]
      field_simp
    rw [← hsum, hR, key]
    ring

  have hSd : DifferentiableOn ℂ S B := hS.mono hsub
  have hRd : DifferentiableOn ℂ R B := by
    refine DifferentiableOn.div ?_ ?_ (fun ω hω => hnz ω hω)
    · exact (Polynomial.differentiable_aeval P).differentiableOn
    · exact hSd.add (Polynomial.differentiable_aeval G).differentiableOn
  exact LeanEval.TaylorRemainder.coeff_of_repr isOpen_ball (mem_ball_self hε) hSd hRd hrepr k
    (le_refl k)

end LeanEval.AnalyticFormal
