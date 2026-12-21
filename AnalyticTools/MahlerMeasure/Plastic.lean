import AnalyticTools.MahlerMeasure.Defs

namespace AnalyticTools

noncomputable section

theorem plastic_cube : plastic ^ 3 = plastic + 1 := exists_plastic.choose_spec

theorem plastic_gt_one : 1 < plastic := by
  have h := plastic_cube
  by_contra! h1
  rcases le_or_gt 0 plastic with h0 | h0
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg h0 h0]
  · nlinarith [mul_pos_of_neg_of_neg h0 h0, sq_nonneg (plastic + 1)]

theorem plastic_pos : 0 < plastic := one_pos.trans plastic_gt_one

theorem plastic_lt : plastic < 1.3248 := by
  nlinarith [plastic_cube, plastic_gt_one, sq_nonneg (plastic - 1.3248)]

theorem plastic_le_of_cubic {M : ℝ} (hM0 : 0 ≤ M) (h : M + 1 ≤ M ^ 3) : plastic ≤ M := by
  have h1 := plastic_gt_one
  by_contra! hlt
  have hM1 : 1 ≤ M := by
    by_contra! h2
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr h2.le),
        mul_nonneg (mul_nonneg hM0 hM0) (sub_nonneg.mpr h2.le)]
  nlinarith [plastic_cube,
      mul_pos (sub_pos.mpr hlt) (show 0 < plastic ^ 2 + plastic * M + M ^ 2 - 1 by nlinarith)]

theorem rpow_three_halves_sq {t : ℝ} (h0 : 0 ≤ t) : (t ^ ((3 : ℝ) / 2)) ^ 2 = t ^ 3 := by
  rw [← Real.rpow_mul_natCast h0, ← Real.rpow_natCast t 3]
  norm_num

theorem log_plastic_lt : Real.log plastic < 0.282 := by
  have h2 := plastic_lt
  rw [Real.log_lt_iff_lt_exp plastic_pos]
  have h := Real.sum_le_exp_of_nonneg (x := 0.282) (by norm_num) 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

end

end AnalyticTools
