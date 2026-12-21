import AnalyticTools.SchurFunctions.LogDerivCoeff
import AnalyticTools.SchurFunctions.Contraction
import Mathlib.Algebra.BigOperators.Module

namespace AnalyticTools.Weighted

open Finset PowerSeries

noncomputable section

def x (m j : ℕ) : ℝ := (j : ℝ) / m

theorem x_mem {m j : ℕ} (hj : j ∈ Ico 1 m) : 0 < x m j ∧ x m j ≤ 1 := by
  obtain ⟨h1, h2⟩ := mem_Ico.mp hj
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact ⟨div_pos (by exact_mod_cast h1) hm, (div_le_one hm).2 (by exact_mod_cast h2.le)⟩

theorem reflect_mem {m i : ℕ} (hi : i ∈ Ico 1 m) : m - i ∈ Ico 1 m := by
  have := mem_Ico.mp hi
  exact mem_Ico.mpr ⟨by omega, by omega⟩

theorem x_reflect {m i : ℕ} (hi : i ∈ Ico 1 m) : x m (m - i) = 1 - x m i := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := mem_Ico.mp hi; omega)
  rw [x, x, Nat.cast_sub (mem_Ico.mp hi).2.le, sub_div, div_self hm]

theorem sum_reflect (m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Ico 1 m, f (m - i)) = ∑ i ∈ Ico 1 m, f i := by
  rw [sum_Ico_reflect f 1 (by omega : m ≤ m + 1)]
  simp

private def errorSeries (h : ℕ → ℝ) : ℝ⟦X⟧ := PowerSeries.mk (fun j => if j = 0 then 0 else h j)

private theorem sum_Ico_of_zero {f : ℕ → ℝ} (hf : f 0 = 0) {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ range n, f j) = ∑ j ∈ Ico 1 n, f j := by
  rw [sum_range_eq_add_Ico _ hn, hf, zero_add]

theorem prefix_contraction_of_logDeriv {m : ℕ} {g : ℝ⟦X⟧} {h : ℕ → ℝ}
    (hg : AnalyticTools.IsSchur g) (hg0 : constantCoeff g ≠ 0)
    (hlog : ∀ j ∈ Ico 1 m, AnalyticTools.logDerivCoeff g j = -(m : ℝ) * h j) :
    ∀ N ≤ m, (∑ j ∈ Ico 1 N, x m j ^ 2 * coeff j g ^ 2) ≤ ∑ j ∈ Ico 1 N, h j ^ 2 := by
  have hrec (n : ℕ) (hn : n ∈ Ico 1 m) : coeff n (g * errorSeries h) = -(x m n * coeff n g) := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := mem_Ico.mp hn; omega)
    have hD : coeff n ((AnalyticTools.eulerDeriv g * g⁻¹) * g) =
        -(m : ℝ) * coeff n (errorSeries h * g) := by
      rw [coeff_mul, coeff_mul, Finset.mul_sum]
      refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
      change AnalyticTools.logDerivCoeff g i * coeff j g = _
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [AnalyticTools.logDerivCoeff_zero, errorSeries]
      · have := (mem_antidiagonal.mp hij)
        rw [hlog i (mem_Ico.mpr ⟨hi, by have := (mem_Ico.mp hn).2; omega⟩), errorSeries,
          coeff_mk, ite_eq_right hi.ne']
        ring
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hg0, mul_one, AnalyticTools.coeff_eulerDeriv,
      mul_comm (errorSeries h)] at hD
    unfold x
    field_simp
    linarith only [hD]
  intro N hN
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp
  have hnorm := hg N (errorSeries h)
  rw [sum_Ico_of_zero (by simp [coeff_zero_eq_constantCoeff_apply, errorSeries]) hN0,
    sum_Ico_of_zero (by simp [errorSeries]) hN0] at hnorm
  calc _ = ∑ j ∈ Ico 1 N, coeff j (g * errorSeries h) ^ 2 := sum_congr rfl fun j hj => by
          rw [hrec j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le hN⟩)]; ring
    _ ≤ _ := hnorm
    _ = _ := sum_congr rfl fun j hj => by
          simp [errorSeries, show j ≠ 0 by have := (mem_Ico.mp hj).1; omega]

theorem weighted_prefix_le {m : ℕ} {a b w : ℕ → ℝ}
    (hprefix : ∀ N ≤ m, (∑ j ∈ Ico 1 N, a j) ≤ ∑ j ∈ Ico 1 N, b j)
    (hpos : ∀ j ∈ Ico 1 m, 0 ≤ w j) (hanti : AntitoneOn w (Set.Ico 1 m)) :
    (∑ j ∈ Ico 1 m, w j * a j) ≤ ∑ j ∈ Ico 1 m, w j * b j := by
  rcases le_or_gt m 1 with hm | hm
  · simp [Ico_eq_empty_of_le hm]
  let d (j : ℕ) : ℝ := if j = 0 then 0 else b j - a j
  have hd (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ m) : 0 ≤ ∑ j ∈ range N, d j := by
    rw [sum_Ico_of_zero (by simp [d]) h1, sum_congr rfl fun j hj => ite_eq_right (by
      have := (mem_Ico.mp hj).1; omega), sum_sub_distrib]
    exact sub_nonneg.mpr (hprefix N h2)
  have hparts := sum_Ico_by_parts (m := 1) (n := m) w d hm
  simp only [smul_eq_mul, sum_range_one, show d 0 = 0 by simp [d], mul_zero, sub_zero] at hparts
  have hw : 0 ≤ ∑ j ∈ Ico 1 m, w j * d j := by
    rw [hparts]
    refine sub_nonneg.mpr ((sum_nonpos fun j hj => ?_).trans
      (mul_nonneg (hpos _ (mem_Ico.mpr ⟨by omega, by omega⟩)) (hd m hm.le le_rfl)))
    have := mem_Ico.mp hj
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti ⟨this.1, by omega⟩
      ⟨by omega, by omega⟩ (by omega))) (hd _ (by omega) (by omega))
  rw [sum_congr rfl fun j hj => show w j * d j = w j * b j - w j * a j by
    simp [d, show j ≠ 0 by have := (mem_Ico.mp hj).1; omega, mul_sub], sum_sub_distrib] at hw
  linarith

theorem weighted_contraction {m : ℕ} {b h : ℕ → ℝ} {t : ℝ → ℝ}
    (hprefix : ∀ N ≤ m, (∑ j ∈ Ico 1 N, x m j ^ 2 * b j ^ 2) ≤ ∑ j ∈ Ico 1 N, h j ^ 2)
    (htpos : ∀ z, 0 < z → 0 ≤ t z / z ^ 3)
    (htanti : AntitoneOn (fun z => t z / z ^ 3) (Set.Ioc 0 1)) :
    (∑ j ∈ Ico 1 m, t (x m j) / x m j * b j ^ 2) ≤
      ∑ j ∈ Ico 1 m, t (x m j) / x m j ^ 3 * h j ^ 2 := by
  refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_) (weighted_prefix_le hprefix
    (fun j hj => htpos _ (x_mem hj).1) fun i hi j hj hij => htanti
      (x_mem (mem_Ico.mpr hi)) (x_mem (mem_Ico.mpr hj))
      (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg m)))
  field_simp [(x_mem hj).1.ne']

end

end AnalyticTools.Weighted
