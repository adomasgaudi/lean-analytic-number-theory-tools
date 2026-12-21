import AnalyticTools.MahlerMeasure.Roots
import AnalyticTools.MahlerMeasure.Plastic

namespace AnalyticTools

theorem two_le_abs_of_not_isUnit {n : ℤ} (h0 : n ≠ 0) (hu : ¬ IsUnit n) : (2 : ℝ) ≤ |(n : ℝ)| := by
  rw [Int.isUnit_iff] at hu
  exact_mod_cast (show (2 : ℤ) ≤ |n| by rcases abs_cases n with h | h <;> omega)

end AnalyticTools
