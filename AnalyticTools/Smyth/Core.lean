import AnalyticTools.MahlerMeasure.SchurTriple
import AnalyticTools.SchurFunctions.CoeffBounds
import AnalyticTools.Smyth.Inequalities
import Mathlib.Tactic.LinearCombination

namespace AnalyticTools

open PowerSeries Finset

noncomputable section

variable {A : ℤ⟦X⟧} {g h : ℝ⟦X⟧} {c : ℝ}

theorem SchurTriple.le_two_mul_one_sub_sq (t : SchurTriple A g h c) {k : ℕ} (hk : 1 ≤ k)
    (hAk : coeff k A = 1) (hgap : ∀ i, 0 < i → i < k → coeff i A = 0) : c ≤ 2 * (1 - c ^ 2) := by
  have e := t.coeff_of_gap (by omega) hgap
  rw [hAk, Int.cast_one, one_mul] at e
  have := (abs_le.mp (t.abs_coeff_sub_le hk)).2
  linarith

theorem smyth_regular (t : SchurTriple A g h c) (hc34 : 3 / 4 ≤ c) {k : ℕ} (hk : 1 ≤ k)
    (hAk : coeff k A = 1) (hgap : ∀ i, 0 < i → i < 2 * k → i ≠ k → coeff i A = 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  have hlow : ∀ i, 0 < i → i < k → coeff i A = 0 := fun i h1 h2 => hgap i h1 (by omega) (by omega)
  have hc2 := t.le_two_mul_one_sub_sq hk hAk hlow
  have hc1 : c < 1 := by nlinarith
  have hy00 : 0 ≤ c ^ 2 + c - 1 := by nlinarith
  have hs2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have rk := t.coeff_of_gap (by omega) hlow
  have r2 := t.coeff_of_one_gap (by omega) (by omega) hgap
  rw [hAk, Int.cast_one, one_mul] at rk r2
  rw [show 2 * k - k = k by omega] at r2
  have ag := abs_le.mp (t.coeff_zero_g ▸ t.isSchur_g.abs_coeff_le_one_sub_sq hk)
  have ah := abs_le.mp (t.coeff_zero_h ▸ t.isSchur_h.abs_coeff_le_one_sub_sq hk)
  have sg := IsSchur.second_order t.isSchur_g hk t.coeff_zero_g hc1 (by linarith)
  have sh := IsSchur.second_order t.isSchur_h hk t.coeff_zero_h hc1 (by linarith)
  rcases le_or_gt 1 (coeff (2 * k) A) with hb | hb
  · have hbr : (1 : ℝ) ≤ ((coeff (2 * k) A : ℤ) : ℝ) := by exact_mod_cast hb
    have hdiff : coeff k h ≤ coeff (2 * k) h - coeff (2 * k) g := by rw [r2, rk]; nlinarith
    apply cubic_le_one_of_quadratic_bound (y := coeff k h) (by linarith) hc1 (by linarith) hy00
    have e := mul_le_mul_of_nonneg_left hdiff hs2
    have e2 := mul_le_mul_of_nonneg_left sh.1 (by linarith : (0 : ℝ) ≤ 1 + c)
    have e3 := mul_le_mul_of_nonneg_left sg.2 (by linarith : (0 : ℝ) ≤ 1 - c)
    rw [rk] at e e2 ⊢
    linear_combination e + e2 + e3
  · have hbr : ((coeff (2 * k) A : ℤ) : ℝ) ≤ 0 := by
      exact_mod_cast (show coeff (2 * k) A ≤ 0 by omega)
    have hdiff : -coeff k g ≤ coeff (2 * k) g - coeff (2 * k) h := by rw [r2]; nlinarith
    apply cubic_le_one_of_quadratic_bound (y := -coeff k g) (by linarith) hc1 (by linarith) hy00
    have e := mul_le_mul_of_nonneg_left hdiff hs2
    have e2 := mul_le_mul_of_nonneg_left sg.1 (by linarith : (0 : ℝ) ≤ 1 + c)
    have e3 := mul_le_mul_of_nonneg_left sh.2 (by linarith : (0 : ℝ) ≤ 1 - c)
    rw [rk] at e3
    linear_combination e + e2 + e3

theorem smyth_irregular (t : SchurTriple A g h c) (hc34 : 3 / 4 ≤ c) {k l : ℕ} (hk : 1 ≤ k)
    (hkl : k < l) (hl : l < 2 * k) (hAk : coeff k A = 1) (hAl : coeff l A ≠ 0)
    (hgap : ∀ i, 0 < i → i < l → i ≠ k → coeff i A = 0) : c ^ 3 + c ^ 2 ≤ 1 := by
  have hlow : ∀ i, 0 < i → i < k → coeff i A = 0 := fun i h1 h2 => hgap i h1 (by omega) (by omega)
  have hc2 := t.le_two_mul_one_sub_sq hk hAk hlow
  obtain ⟨m, rfl⟩ : ∃ m, l = m + k := ⟨l - k, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmk : m < k := by omega
  have same : ∀ j, 0 < j → j < k → coeff j h = coeff j g := fun j h1 h2 => by
    rw [t.coeff_of_gap h1 (fun i h3 h4 => hlow i h3 (by omega)), hlow j h1 h2]; simp
  have rk := t.coeff_of_gap (by omega) hlow
  have rl := t.coeff_of_one_gap (by omega) hkl hgap
  rw [hAk, Int.cast_one, one_mul] at rk rl
  rw [show m + k - k = m by omega] at rl
  have hx : |coeff m g| ≤ 1 - c ^ 2 := t.coeff_zero_g ▸ t.isSchur_g.abs_coeff_le_one_sub_sq hm1
  rcases le_or_gt 2 |coeff (m + k) A| with hσ2 | hσ2
  · exfalso
    have hσr : (2 : ℝ) ≤ |((coeff (m + k) A : ℤ) : ℝ)| := by exact_mod_cast hσ2
    have a1 := abs_le.mp (t.abs_coeff_sub_le (n := m + k) (by omega))
    have a3 := abs_le.mp hx
    have : |((coeff (m + k) A : ℤ) : ℝ) * c| ≤ 3 * (1 - c ^ 2) := by
      rw [show ((coeff (m + k) A : ℤ) : ℝ) * c = coeff (m + k) h - coeff (m + k) g - coeff m g by
        rw [rl]; ring, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos (show 0 < c by linarith)] at this
    nlinarith
  have F : ∀ γ β : ℝ, 5 / 4 * c ^ 2 + (coeff m g + c * γ) ^ 2 +
      ((((coeff (m + k) A : ℤ) : ℝ) * c - coeff m g + c * γ) / 2 + c * β) ^ 2 ≤
        2 + γ ^ 2 + β ^ 2 := by
    intro γ β
    have Hh := IsSchur.four_point t.isSchur_h hm1 hmk 1 γ (-1) β
    have Hg := IsSchur.four_point t.isSchur_g hm1 hmk 1 γ 1 (-β)
    rw [t.coeff_zero_h, same m (by omega) hmk, same (k - m) (by omega) (by omega), rk, rl] at Hh
    rw [t.coeff_zero_g] at Hg
    nlinarith [sq_nonneg ((coeff k g + c) * 1 + coeff (k - m) g * γ + c * (-1) +
        (coeff k g * 1 + coeff (k - m) g * γ + c * 1)),
      sq_nonneg ((coeff (m + k) g + coeff m g + ((coeff (m + k) A : ℤ) : ℝ) * c) * 1 +
        (coeff k g + c) * γ + coeff m g * (-1) + c * β +
        (coeff (m + k) g * 1 + coeff k g * γ + coeff m g * 1 + c * (-β)))]
  rcases (show coeff (m + k) A = 1 ∨ coeff (m + k) A = -1 by
      rcases abs_lt.mp hσ2 with ⟨h1, h2⟩; omega) with h1 | h1
  · apply cubic_le_one_of_four_point_family hc34 hc2 hx
    intro γ β
    have := F γ β
    rw [h1, Int.cast_one] at this
    linarith
  · apply cubic_le_one_of_four_point_family hc34 hc2 (x := -coeff m g) (by rwa [abs_neg])
    intro γ β
    have := F (-γ) (-β)
    rw [h1, Int.cast_neg, Int.cast_one] at this
    nlinarith

theorem smyth_of_first_coeff_one (t : SchurTriple A g h c) (hc34 : 3 / 4 ≤ c) {k : ℕ}
    (hk : 1 ≤ k) (hAk : coeff k A = 1) (hlow : ∀ i, 0 < i → i < k → coeff i A = 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  classical
  by_cases hex : ∃ l, k < l ∧ l < 2 * k ∧ coeff l A ≠ 0
  · obtain ⟨⟨hkl, hl2k, hAl⟩, hmin⟩ := (Nat.find_eq_iff hex).mp rfl
    refine smyth_irregular t hc34 hk hkl hl2k hAk hAl fun i h1 h2 h3 => ?_
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact hlow i h1 h4
    · by_contra h5
      exact hmin i h2 ⟨h4, by omega, h5⟩
  · push Not at hex
    refine smyth_regular t hc34 hk hAk fun i h1 h2 h3 => ?_
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact hlow i h1 h4
    · exact hex i h4 h2

theorem smyth_core (t : SchurTriple A g h c) (hc0 : 0 < c) (hnt : ∃ n, 1 ≤ n ∧ coeff n A ≠ 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  by_cases hc34 : c < 3 / 4
  · nlinarith
  push Not at hc34
  classical
  set k := Nat.find hnt
  obtain ⟨hk1, hAk⟩ : 1 ≤ k ∧ coeff k A ≠ 0 := Nat.find_spec hnt
  have hlow : ∀ i, 0 < i → i < k → coeff i A = 0 := fun i h1 h2 => by
    by_contra h3
    exact Nat.find_min hnt h2 ⟨h1, h3⟩
  rcases le_or_gt 2 |coeff k A| with h2 | h2
  · exfalso
    have e := t.coeff_of_gap (by omega) hlow
    have hr : (2 : ℝ) ≤ |((coeff k A : ℤ) : ℝ)| := by exact_mod_cast h2
    have : |((coeff k A : ℤ) : ℝ) * c| ≤ 2 * (1 - c ^ 2) := by
      rw [show ((coeff k A : ℤ) : ℝ) * c = coeff _ h - coeff _ g by rw [e]; ring]
      exact t.abs_coeff_sub_le hk1
    rw [abs_mul, abs_of_pos hc0] at this
    nlinarith
  rcases (show coeff k A = 1 ∨ coeff k A = -1 by
      rcases abs_lt.mp h2 with ⟨h3, h4⟩; omega) with h1 | h1
  · exact smyth_of_first_coeff_one t hc34 hk1 h1 hlow
  · have hB : ∀ i, 0 < i → i ≤ k → coeff i (invOfUnit A 1) = -coeff i A :=
      fun i h3 h4 => coeff_invOfUnit_of_gap t.coeff_zero_A h3 fun j h5 h6 => hlow j h5 (by omega)
    refine smyth_of_first_coeff_one t.swap hc34 hk1 (by rw [hB _ (by omega) le_rfl, h1]; rfl)
      fun i h3 h4 => ?_
    rw [hB i h3 h4.le, hlow i h3 h4, neg_zero]

end

end AnalyticTools
