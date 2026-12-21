import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace AnalyticTools

open PowerSeries Finset

noncomputable section

def eulerDeriv {R : Type*} [CommRing R] (φ : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => (n : R) * coeff n φ

theorem coeff_eulerDeriv {R : Type*} [CommRing R] (φ : R⟦X⟧) (n : ℕ) :
    coeff n (eulerDeriv φ) = (n : R) * coeff n φ := coeff_mk _ _

theorem constantCoeff_eulerDeriv {R : Type*} [CommRing R] (φ : R⟦X⟧) :
    constantCoeff (eulerDeriv φ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerDeriv, Nat.cast_zero, zero_mul]

theorem eulerDeriv_mul {R : Type*} [CommRing R] (φ ψ : R⟦X⟧) :
    eulerDeriv (φ * ψ) = eulerDeriv φ * ψ + φ * eulerDeriv ψ := by
  ext n
  simp only [coeff_eulerDeriv, map_add, coeff_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by rw [← mem_antidiagonal.mp hp]; push_cast; ring

theorem eulerDeriv_C {R : Type*} [CommRing R] (c : R) : eulerDeriv (C c) = 0 := by
  ext n; rw [coeff_eulerDeriv, coeff_C]; split_ifs with h <;> simp [h]

def logDerivCoeff (g : ℝ⟦X⟧) (n : ℕ) : ℝ := coeff n (eulerDeriv g * g⁻¹)

theorem logDerivCoeff_zero (g : ℝ⟦X⟧) : logDerivCoeff g 0 = 0 := by
  rw [logDerivCoeff, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_eulerDeriv, zero_mul]

theorem logDerivCoeff_mul {g h : ℝ⟦X⟧} (hg : constantCoeff g ≠ 0) (hh : constantCoeff h ≠ 0)
    (n : ℕ) : logDerivCoeff (g * h) n = logDerivCoeff g n + logDerivCoeff h n := by
  unfold logDerivCoeff
  rw [← map_add, eulerDeriv_mul, PowerSeries.mul_inv_rev]
  congr 1
  linear_combination (eulerDeriv g * g⁻¹) * PowerSeries.mul_inv_cancel _ hh +
    (eulerDeriv h * h⁻¹) * PowerSeries.mul_inv_cancel _ hg

theorem logDerivCoeff_C_mul {c : ℝ} (hc : c ≠ 0) {g : ℝ⟦X⟧} (hg : constantCoeff g ≠ 0) (n : ℕ) :
    logDerivCoeff (C c * g) n = logDerivCoeff g n := by
  rw [logDerivCoeff_mul (by simpa using hc) hg, logDerivCoeff, eulerDeriv_C, zero_mul, map_zero,
    zero_add]

theorem coeff_succ_eq_sum_logDerivCoeff {g : ℝ⟦X⟧} (hg : constantCoeff g ≠ 0) (n : ℕ) :
    ((n : ℝ) + 1) * coeff (n + 1) g =
      ∑ i ∈ range (n + 1), logDerivCoeff g (i + 1) * coeff (n - i) g := by
  have e := congrArg (coeff (n + 1)) (show eulerDeriv g = (eulerDeriv g * g⁻¹) * g by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hg, mul_one])
  have hL0 : coeff 0 (eulerDeriv g * g⁻¹) = 0 := logDerivCoeff_zero g
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', hL0, zero_mul,
    add_zero, coeff_eulerDeriv] at e
  push_cast at e
  rw [e]
  exact sum_congr rfl fun i _ => rfl

theorem eq_of_logDerivCoeff_eq {g h : ℝ⟦X⟧} (hg : constantCoeff g ≠ 0)
    (h0 : constantCoeff g = constantCoeff h)
    (hl : ∀ n, 1 ≤ n → logDerivCoeff g n = logDerivCoeff h n) : g = h := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | k
    · simpa using h0
    refine mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0) ?_
    rw [coeff_succ_eq_sum_logDerivCoeff hg, coeff_succ_eq_sum_logDerivCoeff (h0 ▸ hg)]
    exact sum_congr rfl fun i _ => by rw [hl (i + 1) (by omega), ih (k - i) (by omega)]

end

end AnalyticTools
