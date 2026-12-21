import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AnalyticTools

theorem cubic_le_one_of_quadratic_bound {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy0 : c ^ 2 + c - 1 ≤ y) (hy00 : 0 ≤ c ^ 2 + c - 1)
    (hE : (1 - c ^ 2) * y - 2 * (1 - c ^ 2) ^ 2 + y ^ 2 * (1 + c) + (c - y) ^ 2 * (1 - c) ≤ 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  have : 0 ≤ (y - (c ^ 2 + c - 1)) * ((1 - c) ^ 2 + 2 * (y + (c ^ 2 + c - 1))) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (1 - c)])
  nlinarith

theorem cubic_le_one_of_four_point_family {c x : ℝ} (hc : 3 / 4 ≤ c) (hc2 : c ≤ 2 * (1 - c ^ 2))
    (hx : |x| ≤ 1 - c ^ 2)
    (H : ∀ γ β : ℝ, 5 / 4 * c ^ 2 + (x + c * γ) ^ 2 + ((c - x + c * γ) / 2 + c * β) ^ 2 ≤
      2 + γ ^ 2 + β ^ 2) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  by_contra! hcon
  have h40 : 40 / 53 < c := by
    by_contra! h; nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ c) h 2]
  have hs : 0 < 1 - c ^ 2 := by nlinarith
  have hxs := abs_le.mp hx
  set Q := 4 * (1 - c ^ 2) ^ 2 - c ^ 2
  set L := 8 * (1 - c ^ 2) * c * x + 2 * c * (c - x)
  set K := 4 * (1 - c ^ 2) * (5 / 4 * c ^ 2 + x ^ 2 - 2) + (c - x) ^ 2
  have hQ (γ : ℝ) : -Q * γ ^ 2 + L * γ + K ≤ 0 := by
    have h := H γ (c * (c - x + c * γ) / (2 * (1 - c ^ 2)))
    have e : 4 * (1 - c ^ 2) * (5 / 4 * c ^ 2 + (x + c * γ) ^ 2 +
        ((c - x + c * γ) / 2 + c * (c * (c - x + c * γ) / (2 * (1 - c ^ 2)))) ^ 2 - 2 - γ ^ 2 -
        (c * (c - x + c * γ) / (2 * (1 - c ^ 2))) ^ 2) = -Q * γ ^ 2 + L * γ + K := by
      have := hs.ne'
      simp only [Q, L, K]; field_simp; ring
    rw [← e]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hQ0 : 0 ≤ Q := by nlinarith
  have hL : 0 < L := by
    have : (4 * (1 - c ^ 2) - 1) * (1 - c ^ 2) ≤ 3 / 4 * (7 / 16) := by nlinarith
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 4 * (1 - c ^ 2) - 1) (by linarith : 0 ≤ 1 - c ^ 2 + x)]
  rcases hQ0.eq_or_lt with hQz | hQp
  · have := hQ ((1 - K) / L)
    rw [← hQz, mul_div_cancel₀ _ hL.ne'] at this
    linarith
  have hD : 0 < L ^ 2 + 4 * Q * K := by
    have hA : 0 < 16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1) := by nlinarith
    have hP : 40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40 < 0 := by nlinarith
    have hid : 4 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * (L ^ 2 + 4 * Q * K) =
        (2 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * x - 32 * c * (2 * c ^ 2 - 1) * (c ^ 2 - 1)) ^ 2 +
        (-256) * (c ^ 2 - 1) ^ 2 * (40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40) * Q := by
      simp only [Q, L, K]; ring
    have : 0 < (-256) * (c ^ 2 - 1) ^ 2 * (40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40) * Q :=
      mul_pos (by nlinarith [pow_pos hs 2]) hQp
    refine pos_of_mul_pos_right (?_ : 0 < 4 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * _) (by linarith)
    rw [hid]; nlinarith [sq_nonneg (2 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * x -
      32 * c * (2 * c ^ 2 - 1) * (c ^ 2 - 1))]
  have := hQ (L / (2 * Q))
  have e : -Q * (L / (2 * Q)) ^ 2 + L * (L / (2 * Q)) + K = (L ^ 2 + 4 * Q * K) / (4 * Q) := by
    field_simp; ring
  rw [e] at this
  linarith [div_pos hD (by positivity : (0 : ℝ) < 4 * Q)]

end AnalyticTools
