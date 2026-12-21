import AnalyticTools.MahlerMeasure.Scaled
import AnalyticTools.MahlerMeasure.ScaledEnergy

/-! The scaled Schur quotient on the closed range of radii, by continuity of its coefficients. -/

namespace AnalyticTools

open Finset PowerSeries
open scoped Polynomial Topology

noncomputable section

private def logJet (P : ℤ[X]) (r : ℝ) (i : ℕ) : ℝ :=
  r ^ i * skewTrace P i - (r ^ i - (r ^ i)⁻¹) * ((rts P).map (fun a => a ^ i)).sum.re

private def jetCoeff (P : ℤ[X]) (r : ℝ) (n : ℕ) : ℝ :=
  if _hn : n = 0 then (r ^ P.natDegree)⁻¹
  else (∑ i ∈ range n, logJet P r (i + 1) * jetCoeff P r (n - 1 - i)) / (n : ℝ)
termination_by n
decreasing_by omega

private theorem continuousAt_jetCoeff (P : ℤ[X]) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ContinuousAt (fun s => jetCoeff P s n) r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [show (fun s => jetCoeff P s n) = fun s => if _hn : n = 0 then (s ^ P.natDegree)⁻¹ else
      (∑ i ∈ range n, logJet P s (i + 1) * jetCoeff P s (n - 1 - i)) / (n : ℝ) by
        funext s; rw [jetCoeff]]
    split_ifs with hn
    · fun_prop (disch := positivity)
    · exact (tendsto_finsetSum _ fun i _ => (by unfold logJet; fun_prop (disch := positivity) :
        ContinuousAt (fun s => logJet P s (i + 1)) r).mul (ih _ (by omega))).div_const _

theorem scaled_closed {P : ℤ[X]} (hP : NonReciprocalUnit P) {r : ℝ} (hr : 1 < r)
    (hroot : ∀ a ∈ rts P, ‖a‖ ≤ r) :
    ∃ g : ℝ⟦X⟧, IsSchur g ∧ coeff 0 g = (r ^ P.natDegree)⁻¹ ∧
      ∀ n : ℕ, 1 ≤ n → logDerivCoeff g n = r ^ n * skewTrace P n -
        (r ^ n - (r ^ n)⁻¹) * ((rts P).map (fun a => a ^ n)).sum.re := by
  let g (s : ℝ) : ℝ⟦X⟧ := PowerSeries.mk (jetCoeff P s)
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hc (s : ℝ) : coeff 0 (g s) = (s ^ P.natDegree)⁻¹ := by simp [g, jetCoeff]
  have hQ (s : ℝ) : eulerDeriv (g s) =
      PowerSeries.mk (fun n => if n = 0 then 0 else logJet P s n) * g s := by
    ext (_ | n)
    · simp [coeff_eulerDeriv]
    rw [coeff_eulerDeriv, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ']
    simp only [g, coeff_mk, ite_true, zero_mul, add_zero, Nat.add_one_ne_zero, ite_false,
      Nat.succ_sub_succ_eq_sub]
    rw [jetCoeff, dite_eq_right (Nat.succ_ne_zero _)]
    field_simp
    simp only [Nat.add_sub_cancel]
  have hlog (s : ℝ) (hs : 0 < s) (n : ℕ) (hn : 1 ≤ n) : logDerivCoeff (g s) n = logJet P s n := by
    rw [logDerivCoeff, hQ, mul_assoc, PowerSeries.mul_inv_cancel _ (by
      rw [← coeff_zero_eq_constantCoeff_apply, hc]; positivity), mul_one]
    simp [show n ≠ 0 by omega]
  refine ⟨g r, fun N p => ?_, hc r, hlog r hr0⟩
  have hcont : ContinuousAt (fun s => ∑ j ∈ range N, coeff j (g s * p) ^ 2) r :=
    tendsto_finsetSum _ fun j _ => (show ContinuousAt (fun s => coeff j (g s * p)) r by
      simp only [coeff_mul, g, coeff_mk]
      exact tendsto_finsetSum _ fun i _ => (continuousAt_jetCoeff P hr0 i.1).mul continuousAt_const).pow 2
  refine le_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi r)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : r < s)
  obtain ⟨f, hf, h0, hl⟩ := AnalyticTools.LargeDegree.scaled hP (hr.trans hs) fun z hz => (hroot z hz).trans_lt hs
  have hs0 := hr0.trans hs
  have hgf : g s = f := eq_of_logDerivCoeff_eq
    (by rw [← coeff_zero_eq_constantCoeff_apply, hc]; positivity)
    (by rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hc, h0])
    fun n hn => by rw [hlog s hs0 n hn, hl n hn]; rfl
  exact hgf ▸ hf N p

end

end AnalyticTools
