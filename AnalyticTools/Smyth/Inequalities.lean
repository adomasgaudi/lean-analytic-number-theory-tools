import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AnalyticTools

open Finset

noncomputable section

theorem cubic_le_one_of_quadratic_bound {c y : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hy0 : c ^ 2 + c - 1 ≤ y) (hy00 : 0 ≤ c ^ 2 + c - 1)
    (hE : (1 - c ^ 2) * y - 2 * (1 - c ^ 2) ^ 2 + y ^ 2 * (1 + c) + (c - y) ^ 2 * (1 - c) ≤ 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  set y0 := c ^ 2 + c - 1
  have hid : (1 - c ^ 2) * y - 2 * (1 - c ^ 2) ^ 2 + y ^ 2 * (1 + c) + (c - y) ^ 2 * (1 - c) =
      (1 + c) * (c ^ 3 + c ^ 2 - 1) + (y - y0) * ((1 - c) ^ 2 + 2 * (y + y0)) := by
    simp only [y0]; ring
  have hpos : 0 ≤ (y - y0) * ((1 - c) ^ 2 + 2 * (y + y0)) := by
    apply mul_nonneg (by linarith); nlinarith [sq_nonneg (1 - c)]
  have : (1 + c) * (c ^ 3 + c ^ 2 - 1) ≤ 0 := by linarith
  have h1c : 0 < 1 + c := by linarith
  nlinarith

theorem exists_pos_of_discriminant_pos {q L K : ℝ} (hq : 0 ≤ q) (hD : 0 < L ^ 2 + 4 * q * K) :
    ∃ γ : ℝ, 0 < -q * γ ^ 2 + L * γ + K := by
  rcases lt_or_eq_of_le hq with hq | hq
  · refine ⟨L / (2 * q), ?_⟩
    have : -q * (L / (2 * q)) ^ 2 + L * (L / (2 * q)) + K = (L ^ 2 + 4 * q * K) / (4 * q) := by
      field_simp; ring
    rw [this]; positivity
  · subst hq
    have hL : L ≠ 0 := by intro h; subst h; simp at hD
    refine ⟨(1 - K) / L, ?_⟩
    have : -0 * ((1 - K) / L) ^ 2 + L * ((1 - K) / L) + K = 1 := by field_simp; ring
    rw [this]; norm_num

theorem forty_div_fiftythree_lt {c : ℝ} (hc : 0 ≤ c) (h : 1 < c ^ 3 + c ^ 2) : 40 / 53 < c := by
  by_contra h'
  push Not at h'
  have h2 : c ^ 2 ≤ (40 / 53) ^ 2 := pow_le_pow_left₀ hc h' 2
  have h3 : c ^ 3 ≤ (40 / 53) ^ 3 := pow_le_pow_left₀ hc h' 3
  norm_num at h2 h3
  linarith

theorem four_point_family_identity (c x γ : ℝ) (hs : 1 - c ^ 2 ≠ 0) :
    4 * (1 - c ^ 2) * (5 / 4 * c ^ 2 + (x + c * γ) ^ 2 +
      ((c - x + c * γ) / 2 + c * (c * (c - x + c * γ) / (2 * (1 - c ^ 2)))) ^ 2 - 2 - γ ^ 2 -
      (c * (c - x + c * γ) / (2 * (1 - c ^ 2))) ^ 2) =
    -(4 * (1 - c ^ 2) ^ 2 - c ^ 2) * γ ^ 2 + (8 * (1 - c ^ 2) * c * x + 2 * c * (c - x)) * γ +
      (4 * (1 - c ^ 2) * (5 / 4 * c ^ 2 + x ^ 2 - 2) + (c - x) ^ 2) := by
  field_simp
  ring

theorem four_point_discriminant_identity (c x : ℝ) :
    4 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) *
      ((8 * (1 - c ^ 2) * c * x + 2 * c * (c - x)) ^ 2 +
        4 * (4 * (1 - c ^ 2) ^ 2 - c ^ 2) * (4 * (1 - c ^ 2) * (5 / 4 * c ^ 2 + x ^ 2 - 2) +
            (c - x) ^ 2)) =
    (2 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * x + (-32 * c * (2 * c ^ 2 - 1) * (c ^ 2 - 1))) ^ 2 +
      (-256) * (c ^ 2 - 1) ^ 2 * (40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40) * (4 *
          (1 - c ^ 2) ^ 2 - c ^ 2) := by
  ring

theorem cubic_le_one_of_four_point_family {c x : ℝ} (hc : 3 / 4 ≤ c) (hc2 : c ≤ 2 * (1 - c ^ 2))
    (hx : |x| ≤ 1 - c ^ 2)
    (H : ∀ γ β : ℝ, 5 / 4 * c ^ 2 + (x + c * γ) ^ 2 + ((c - x + c * γ) / 2 + c * β) ^ 2 ≤
      2 + γ ^ 2 + β ^ 2) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have hc0 : 0 < c := by linarith
  have h4053 := forty_div_fiftythree_lt hc0.le hcon
  have hcc : 9 / 16 ≤ c ^ 2 := by nlinarith
  have hcc2 : c ^ 2 < 5 / 8 - 1 / 1000 := by nlinarith
  have hs : 0 < 1 - c ^ 2 := by linarith
  have hc1 : c < 1 := by nlinarith
  have hxs := abs_le.mp hx
  set Q4 := 4 * (1 - c ^ 2) ^ 2 - c ^ 2 with hQ4
  set L4 := 8 * (1 - c ^ 2) * c * x + 2 * c * (c - x) with hL4
  set K4 := 4 * (1 - c ^ 2) * (5 / 4 * c ^ 2 + x ^ 2 - 2) + (c - x) ^ 2 with hK4
  have hQ : ∀ γ : ℝ, -Q4 * γ ^ 2 + L4 * γ + K4 ≤ 0 := by
    intro γ
    have h := H γ (c * (c - x + c * γ) / (2 * (1 - c ^ 2)))
    have key := four_point_family_identity c x γ hs.ne'
    rw [← key]
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
    linarith
  have hQ0 : 0 ≤ Q4 := by
    have : Q4 = (2 * (1 - c ^ 2) - c) * (2 * (1 - c ^ 2) + c) := by simp only [hQ4]; ring
    rw [this]; apply mul_nonneg <;> linarith
  have hL : 0 < L4 := by
    have hL' : L4 = 2 * c * ((4 * (1 - c ^ 2) - 1) * x + c) := by simp only [hL4]; ring
    have h41 : 0 ≤ 4 * (1 - c ^ 2) - 1 := by linarith
    have h1 : 0 ≤ (4 * (1 - c ^ 2) - 1) * ((1 - c ^ 2) + x) := mul_nonneg h41 (by linarith)
    have h2 : (4 * (1 - c ^ 2) - 1) * (1 - c ^ 2) ≤ 3 / 4 * (7 / 16) := by
      apply mul_le_mul <;> linarith
    rw [hL']
    apply mul_pos (by linarith)
    nlinarith
  have hD : 0 < L4 ^ 2 + 4 * Q4 * K4 := by
    rcases lt_or_eq_of_le hQ0 with hQp | hQz
    · have hid := four_point_discriminant_identity c x
      rw [← hQ4, ← hL4, ← hK4] at hid
      have hA : 0 < 16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1) := by
        have h1 : 8 * c ^ 2 - 5 < 0 := by linarith
        have h2 : c ^ 2 - 1 < 0 := by linarith
        have := mul_pos_of_neg_of_neg h1 h2
        linarith
      have h40 : 40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40 < 0 := by
        have hf : 40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40 =
            (40 * c - 40) * (c ^ 3 + c ^ 2 - 1) + c * (40 - 53 * c) := by ring
        rw [hf]
        have : (40 * c - 40) * (c ^ 3 + c ^ 2 - 1) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) (by linarith)
        have : c * (40 - 53 * c) < 0 := mul_neg_of_pos_of_neg hc0 (by linarith)
        linarith
      have hC1 : 0 < (c ^ 2 - 1) ^ 2 := by
        have h2 : c ^ 2 - 1 < 0 := by linarith
        nlinarith [mul_pos_of_neg_of_neg h2 h2]
      have hDpos : 0 < (-256) * (c ^ 2 - 1) ^ 2 * (40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40) * Q4 := by
        have h3 : 0 < (c ^ 2 - 1) ^ 2 * (-(40 * (c ^ 2) ^ 2 - 93 * c ^ 2 + 40)) :=
          mul_pos hC1 (by linarith)
        have h4 := mul_pos h3 hQp
        nlinarith
      have hprod : 0 < 4 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * (L4 ^ 2 + 4 * Q4 * K4) := by
        rw [hid]
        have := sq_nonneg (2 * (16 * (8 * c ^ 2 - 5) * (c ^ 2 - 1)) * x +
          (-32 * c * (2 * c ^ 2 - 1) * (c ^ 2 - 1)))
        linarith
      exact pos_of_mul_pos_right hprod (by linarith)
    · rw [← hQz]; simp; positivity
  obtain ⟨γ, hγ⟩ := exists_pos_of_discriminant_pos hQ0 hD
  linarith [hQ γ]

end

end AnalyticTools
