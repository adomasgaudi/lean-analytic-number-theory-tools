import AnalyticTools.SchurFunctions.Contraction
import AnalyticTools.SchurFunctions.LogDerivCoeff

namespace AnalyticTools
open PowerSeries Finset

theorem head_cost {g : ℝ⟦X⟧} (hg : IsSchur g) {j : ℕ} (hj : 1 ≤ j) :
    |coeff j g| + (∑ i ∈ range j, (coeff i g)^2) / 2 ≤ 1 - (coeff 0 g)^2 / 2 := by
  have H (t : ℝ) : (∑ i ∈ range j, (coeff i g)^2) + (coeff j g + t * coeff 0 g)^2 ≤
      1 + t^2 := by
    let p : ℝ⟦X⟧ := 1 + C t * X ^ j
    have hp (i : ℕ) : coeff i p = (if i = 0 then 1 else 0) + (if i = j then t else 0) := by
      rw [show p = 1 + C t * X ^ j from rfl, map_add, coeff_one, coeff_C_mul_X_pow]
    have hgp (i : ℕ) : coeff i (g * p) =
        coeff i g + t * (if j ≤ i then coeff (i - j) g else 0) := by
      dsimp [p]
      rw [mul_add, mul_one, map_add, show g * (C t * X ^ j) = C t * (g * X ^ j) by ring,
        coeff_C_mul, coeff_mul_X_pow']
    have h := hg (j+1) p
    have e : ∑ i ∈ range j, (coeff i (g*p))^2 = ∑ i ∈ range j, (coeff i g)^2 := by
      apply sum_congr rfl
      intro i hi
      simp [hgp, not_le.mpr (mem_range.mp hi)]
    have f : ∑ i ∈ range j, (coeff i p)^2 = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hj)]
      · simp [hp, show 0 ≠ j by omega]
      · intro i hi hi0
        simp [hp, hi0, (mem_range.mp hi).ne]
    rw [sum_range_succ, sum_range_succ, e, f, hp, hgp] at h
    simpa [show j ≠ 0 by omega] using h
  rcases le_total 0 (coeff j g) with h | h
  · rw [abs_of_nonneg h]
    nlinarith only [H (coeff 0 g), sq_nonneg (coeff j g + coeff 0 g * coeff 0 g - 1)]
  rw [abs_of_nonpos h]
  nlinarith only [H (-coeff 0 g), sq_nonneg (coeff j g - coeff 0 g * coeff 0 g + 1)]

end AnalyticTools
