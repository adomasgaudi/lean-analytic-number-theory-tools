import Mathlib.Algebra.Order.Star.Real
import AnalyticTools.MahlerMeasure.UnitCircle
import AnalyticTools.MahlerMeasure.SchurTriple
import AnalyticTools.MahlerMeasure.NonUnit
import AnalyticTools.Smyth.Cubic

open PowerSeries Finset

namespace AnalyticTools

variable {A : ℤ⟦X⟧} {g h : ℝ⟦X⟧} {c : ℝ}

private theorem _root_.AnalyticTools.IsSchur.four_point (hg : IsSchur g) {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (x0 x1 x2 x3 : ℝ) :
    (coeff 0 g * x0) ^ 2 + (coeff m g * x0 + coeff 0 g * x1) ^ 2 +
      (coeff k g * x0 + coeff (k - m) g * x1 + coeff 0 g * x2) ^ 2 +
      (coeff (m + k) g * x0 + coeff k g * x1 + coeff m g * x2 + coeff 0 g * x3) ^ 2 ≤
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  set p : ℝ⟦X⟧ := C x0 * X ^ 0 + C x1 * X ^ m + C x2 * X ^ k + C x3 * X ^ (m + k)
  set S : Finset ℕ := {0, m, k, m + k}
  have hS : S ⊆ range (m + k + 1) := by intro j; simp [S]; omega
  have hp (j : ℕ) (hj : j ∉ S) : coeff j p = 0 := by
    simp only [S, mem_insert, mem_singleton, not_or] at hj
    simp [p, coeff_C, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  have h := (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans (hg (m + k + 1) p)
  rw [← sum_subset hS fun j _ hj => by rw [hp j hj, sq, zero_mul]] at h
  have d : (0 ∉ ({m, k, m + k} : Finset ℕ)) ∧ m ∉ ({k, m + k} : Finset ℕ) ∧
      k ∉ ({m + k} : Finset ℕ) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_insert, mem_singleton] <;> omega
  have hc (j e : ℕ) (a : ℝ) : coeff j (g * (C a * X ^ e)) = if e ≤ j then a * coeff (j - e) g else 0 := by
    rw [show g * (C a * X ^ e) = C a * (g * X ^ e) by ring, coeff_C_mul, coeff_mul_X_pow']
    split_ifs <;> simp
  simp only [S, sum_insert d.1, sum_insert d.2.1, sum_insert d.2.2, sum_singleton, p, mul_add,
    map_add, hc, coeff_C_mul_X_pow] at h
  simp (disch := omega) only [ite_eq_left, ite_eq_right, le_refl, Nat.sub_self, Nat.sub_zero, zero_le,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left, add_zero, zero_add, ite_true] at h
  nlinarith [h]

private theorem _root_.AnalyticTools.IsSchur.second_order (hg : IsSchur g) {n : ℕ} (hn : 1 ≤ n) (hc : coeff 0 g = c)
    (hc1 : c < 1) (hcm : -1 < c) :
    (coeff n g) ^ 2 ≤ (1 - c) * (1 - c ^ 2 - coeff (2 * n) g) ∧
      (coeff n g) ^ 2 ≤ (1 + c) * (1 - c ^ 2 + coeff (2 * n) g) := by
  set b := coeff n g
  set e := coeff (2 * n) g
  have hJ (x0 x1 x2 : ℝ) : |x2 * (c * x0) + x1 * (b * x0 + c * x1) + x0 * (e * x0 + b * x1 + c * x2)| ≤
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
    have := hg.four_point hn (by omega : n < 2 * n) x0 x1 x2 0
    rw [show 2 * n - n = n by omega, hc] at this
    have := sq_nonneg (coeff (n + 2 * n) g * x0 + e * x1 + b * x2 + c * 0)
    rw [abs_le]; constructor
    · nlinarith [sq_nonneg (x2 + c * x0), sq_nonneg (x1 + (b * x0 + c * x1)),
        sq_nonneg (x0 + (e * x0 + b * x1 + c * x2))]
    · nlinarith [sq_nonneg (x2 - c * x0), sq_nonneg (x1 - (b * x0 + c * x1)),
        sq_nonneg (x0 - (e * x0 + b * x1 + c * x2))]
  have h1 := (abs_le.mp (hJ (1 - c) b (c * (1 - c)))).2
  have h2 := (abs_le.mp (hJ (1 + c) (-b) (-(c * (1 + c))))).1
  constructor
  · exact le_of_mul_le_mul_left (by nlinarith) (by linarith : 0 < 1 - c)
  · exact le_of_mul_le_mul_left (by nlinarith) (by linarith : 0 < 1 + c)

theorem SchurTriple.le_two_mul_one_sub_sq (t : SchurTriple A g h c) {k : ℕ} (hk : 1 ≤ k)
    (hAk : coeff k A = 1) (hgap : ∀ i, 0 < i → i < k → coeff i A = 0) : c ≤ 2 * (1 - c ^ 2) := by
  have e := t.coeff_of_gap (by omega) hgap
  rw [hAk, Int.cast_one, one_mul] at e
  linarith [(abs_le.mp (t.abs_coeff_sub_le hk)).2]

private theorem smyth_regular (t : SchurTriple A g h c) (hc34 : 3 / 4 ≤ c) {k : ℕ} (hk : 1 ≤ k)
    (hAk : coeff k A = 1) (hgap : ∀ i, 0 < i → i < 2 * k → i ≠ k → coeff i A = 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  have hlow : ∀ i, 0 < i → i < k → coeff i A = 0 := fun i h1 h2 => hgap i h1 (by omega) (by omega)
  have hc2 := t.le_two_mul_one_sub_sq hk hAk hlow
  have hc1 : c < 1 := by nlinarith
  have rk := t.coeff_of_gap (by omega) hlow
  have r2 := t.coeff_of_one_gap (by omega) (by omega) hgap
  rw [hAk, Int.cast_one, one_mul] at rk r2
  rw [show 2 * k - k = k by omega] at r2
  have sg := IsSchur.second_order t.isSchur_g hk t.coeff_zero_g hc1 (by linarith)
  have sh := IsSchur.second_order t.isSchur_h hk t.coeff_zero_h hc1 (by linarith)
  have hs2 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hy00 : 0 ≤ c ^ 2 + c - 1 := by nlinarith
  rcases le_or_gt 1 (coeff (2 * k) A) with hb | hb
  · have hbr : (1 : ℝ) ≤ ((coeff (2 * k) A : ℤ) : ℝ) := by exact_mod_cast hb
    apply cubic_le_one_of_quadratic_bound (y := coeff k h) (by linarith) hc1 (by rw [rk]; nlinarith) hy00
    have e := mul_le_mul_of_nonneg_left (show coeff k h ≤ coeff (2 * k) h - coeff (2 * k) g by
      rw [r2, rk]; nlinarith) hs2
    have e2 := mul_le_mul_of_nonneg_left sh.1 (by linarith : (0 : ℝ) ≤ 1 + c)
    rw [rk] at e e2 ⊢
    linear_combination e + e2 + mul_le_mul_of_nonneg_left sg.2 (by linarith : (0 : ℝ) ≤ 1 - c)
  · have hbr : ((coeff (2 * k) A : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (show coeff (2 * k) A ≤ 0 by omega)
    apply cubic_le_one_of_quadratic_bound (y := -coeff k g) (by linarith) hc1 (by
      linarith [(abs_le.mp (t.coeff_zero_g ▸ t.isSchur_g.abs_coeff_le_one_sub_sq hk)).1,
        (abs_le.mp (t.coeff_zero_h ▸ t.isSchur_h.abs_coeff_le_one_sub_sq hk)).2]) hy00
    have e := mul_le_mul_of_nonneg_left (show -coeff k g ≤ coeff (2 * k) g - coeff (2 * k) h by
      rw [r2]; nlinarith) hs2
    have e3 := mul_le_mul_of_nonneg_left sh.2 (by linarith : (0 : ℝ) ≤ 1 - c)
    rw [rk] at e3
    linear_combination e + mul_le_mul_of_nonneg_left sg.1 (by linarith : (0 : ℝ) ≤ 1 + c) + e3

private theorem smyth_irregular (t : SchurTriple A g h c) (hc34 : 3 / 4 ≤ c) {k l : ℕ} (hk : 1 ≤ k)
    (hkl : k < l) (hl : l < 2 * k) (hAk : coeff k A = 1) (hAl : coeff l A ≠ 0)
    (hgap : ∀ i, 0 < i → i < l → i ≠ k → coeff i A = 0) : c ^ 3 + c ^ 2 ≤ 1 := by
  have hlow : ∀ i, 0 < i → i < k → coeff i A = 0 := fun i h1 h2 => hgap i h1 (by omega) (by omega)
  have hc2 := t.le_two_mul_one_sub_sq hk hAk hlow
  obtain ⟨m, rfl⟩ : ∃ m, l = m + k := ⟨l - k, by omega⟩
  have same : ∀ j, 0 < j → j < k → coeff j h = coeff j g := fun j h1 h2 => by
    rw [t.coeff_of_gap h1 fun i h3 h4 => hlow i h3 (by omega), hlow j h1 h2]; simp
  have rk := t.coeff_of_gap (by omega) hlow
  have rl := t.coeff_of_one_gap (by omega) hkl hgap
  rw [hAk, Int.cast_one, one_mul] at rk rl
  rw [show m + k - k = m by omega] at rl
  have hx : |coeff m g| ≤ 1 - c ^ 2 := t.coeff_zero_g ▸ t.isSchur_g.abs_coeff_le_one_sub_sq (by omega)
  rcases le_or_gt 2 |coeff (m + k) A| with hσ2 | hσ2
  · have hσr : (2 : ℝ) ≤ |((coeff (m + k) A : ℤ) : ℝ)| := by exact_mod_cast hσ2
    have a1 := abs_le.mp (t.abs_coeff_sub_le (n := m + k) (by omega))
    have : |((coeff (m + k) A : ℤ) : ℝ) * c| ≤ 3 * (1 - c ^ 2) := by
      rw [show ((coeff (m + k) A : ℤ) : ℝ) * c = coeff (m + k) h - coeff (m + k) g - coeff m g by
        rw [rl]; ring, abs_le]
      constructor <;> linarith [abs_le.mp hx]
    rw [abs_mul, abs_of_pos (by linarith : 0 < c)] at this
    nlinarith
  have F : ∀ γ β : ℝ, 5 / 4 * c ^ 2 + (coeff m g + c * γ) ^ 2 +
      ((((coeff (m + k) A : ℤ) : ℝ) * c - coeff m g + c * γ) / 2 + c * β) ^ 2 ≤
        2 + γ ^ 2 + β ^ 2 := fun γ β => by

    have Hh := IsSchur.four_point t.isSchur_h (by omega : 1 ≤ m) (by omega : m < k) 1 γ (-1) β
    have Hg := IsSchur.four_point t.isSchur_g (by omega : 1 ≤ m) (by omega : m < k) 1 γ 1 (-β)
    rw [t.coeff_zero_h, same m (by omega) (by omega), same (k - m) (by omega) (by omega), rk, rl] at Hh
    rw [t.coeff_zero_g] at Hg
    nlinarith [sq_nonneg ((coeff k g + c) * 1 + coeff (k - m) g * γ + c * (-1) +
        (coeff k g * 1 + coeff (k - m) g * γ + c * 1)),
      sq_nonneg ((coeff (m + k) g + coeff m g + ((coeff (m + k) A : ℤ) : ℝ) * c) * 1 +
        (coeff k g + c) * γ + coeff m g * (-1) + c * β +
        (coeff (m + k) g * 1 + coeff k g * γ + coeff m g * 1 + c * (-β)))]
  rcases (show coeff (m + k) A = 1 ∨ coeff (m + k) A = -1 by
      rcases abs_lt.mp hσ2 with ⟨h1, h2⟩; omega) with h1 | h1
  · exact cubic_le_one_of_four_point_family hc34 hc2 hx fun γ β => by
      simpa [h1] using F γ β
  · refine cubic_le_one_of_four_point_family hc34 hc2 (x := -coeff m g) (by rwa [abs_neg])
      fun γ β => ?_
    have := F (-γ) (-β)
    rw [h1, Int.cast_neg, Int.cast_one] at this
    nlinarith

private theorem smyth_of_first_coeff_one (t : SchurTriple A g h c) (hc34 : 3 / 4 ≤ c) {k : ℕ}
    (hk : 1 ≤ k) (hAk : coeff k A = 1) (hlow : ∀ i, 0 < i → i < k → coeff i A = 0) :
    c ^ 3 + c ^ 2 ≤ 1 := by
  classical
  by_cases hex : ∃ l, k < l ∧ l < 2 * k ∧ coeff l A ≠ 0
  · obtain ⟨⟨hkl, hl2k, hAl⟩, hmin⟩ := (Nat.find_eq_iff hex).mp rfl
    refine smyth_irregular t hc34 hk hkl hl2k hAk hAl fun i h1 h2 h3 => ?_
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · exact hlow i h1 h4
    · by_contra h5; exact hmin i h2 ⟨h4, by omega, h5⟩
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
    by_contra h3; exact Nat.find_min hnt h2 ⟨h1, h3⟩
  rcases le_or_gt 2 |coeff (k) A| with h2 | h2
  · have e := t.coeff_of_gap (by omega) hlow
    have hr : (2 : ℝ) ≤ |((coeff (k) A : ℤ) : ℝ)| := by exact_mod_cast h2
    have : |((coeff (k) A : ℤ) : ℝ) * c| ≤ 2 * (1 - c ^ 2) := by
      rw [show ((coeff (k) A : ℤ) : ℝ) * c = coeff _ h - coeff _ g by rw [e]; ring]
      exact t.abs_coeff_sub_le hk1
    rw [abs_mul, abs_of_pos hc0] at this
    nlinarith
  rcases (show coeff (k) A = 1 ∨ coeff (k) A = -1 by
      rcases abs_lt.mp h2 with ⟨h3, h4⟩; omega) with h1 | h1
  · exact smyth_of_first_coeff_one t hc34 hk1 h1 hlow
  · have hB : ∀ i, 0 < i → i ≤ k → coeff i (invOfUnit A 1) = -coeff i A :=
      fun i h3 h4 => coeff_invOfUnit_of_gap t.coeff_zero_A h3 fun j h5 h6 => hlow j h5 (by omega)
    refine smyth_of_first_coeff_one t.swap hc34 hk1 (by rw [hB _ (by omega) le_rfl, h1]; rfl)
      fun i h3 h4 => ?_
    rw [hB i h3 h4.le, hlow i h3 h4, neg_zero]

end AnalyticTools

namespace AnalyticTools.Smyth

open AnalyticTools Polynomial

theorem inverse_mahler_cubic {P : ℤ[X]} (hP : CircleFreeUnit P) (hn : ¬ Reciprocal P) :
    (Real.exp (logMahler P))⁻¹ ^ 3 + (Real.exp (logMahler P))⁻¹ ^ 2 ≤ 1 := by
  simpa only [Real.exp_neg] using smyth_core (schurTriple_of_unit hP) (Real.exp_pos _)
    ⟨firstIndex P, one_le_firstIndex hP.monic hP.unit hn, firstCoeff_ne_zero hP.monic hP.unit hn⟩

theorem abs_coeff_zero_le_mahler {P : ℤ[X]} (hm : P.Monic) :
    |(P.coeff 0 : ℝ)| ≤ Real.exp (logMahler P) := by
  rw [abs_coeff_zero_eq_prod hm, ← inv_inv (Real.exp _), ← Real.exp_neg, exp_neg_logMahler,
    Multiset.prod_map_inv, inv_inv, ← Multiset.filter_add_not (fun β : ℂ => 1 < ‖β‖) (rts P),
    Multiset.map_add, Multiset.prod_add]
  have hinside : (((rts P).filter fun β => ¬1 < ‖β‖).map fun β => ‖β‖).prod ≤ 1 :=
    (Multiset.prod_map_le_prod_map₀ _ (fun _ => 1) (fun _ _ => norm_nonneg _)
      fun b hb => not_lt.1 (Multiset.mem_filter.1 hb).2).trans_eq (by simp)
  exact mul_le_of_le_one_right (Multiset.prod_nonneg fun _ h => by
    obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 h; exact norm_nonneg _) hinside

theorem smythMahler {P : ℤ[X]} (hP : Admissible P) (hn : ¬ Reciprocal P) :
    plastic ≤ Real.exp (logMahler P) := by
  by_cases hu : IsUnit (P.coeff 0)
  · have hc := inverse_mahler_cubic ⟨hP.monic, hu, noCircleRoot_of_not_reciprocal hP hn⟩ hn
    set M := Real.exp (logMahler P)
    have hM : 0 < M := Real.exp_pos _
    have hcube : (M⁻¹ ^ 3 + M⁻¹ ^ 2) * M ^ 3 = 1 + M := by field_simp
    exact plastic_le_of_cubic hM.le (by nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hM.le 3)])
  · calc plastic ≤ 2 := by linarith [plastic_lt]
      _ ≤ |(P.coeff 0 : ℝ)| := two_le_abs_of_not_isUnit hP.coeff0 hu
      _ ≤ _ := abs_coeff_zero_le_mahler hP.monic

end AnalyticTools.Smyth
