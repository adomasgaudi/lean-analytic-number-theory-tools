import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace AnalyticTools

open PowerSeries Finset

def IsSchur (g : ℝ⟦X⟧) : Prop :=
  ∀ (N : ℕ) (p : ℝ⟦X⟧), ∑ j ∈ range N, (coeff j (g * p)) ^ 2 ≤ ∑ j ∈ range N, (coeff j p) ^ 2

theorem isSchur_C {κ : ℝ} (hκ : |κ| ≤ 1) : IsSchur (C κ) := fun N p => sum_le_sum fun j _ => by
  rw [coeff_C_mul, mul_pow]
  nlinarith [sq_nonneg (coeff j p), (sq_le_one_iff_abs_le_one κ).mpr hκ]

theorem IsSchur.neg {g : ℝ⟦X⟧} (hg : IsSchur g) : IsSchur (-g) := fun N p => by
  simpa [neg_mul, neg_sq] using hg N p

theorem IsSchur.X_mul {g : ℝ⟦X⟧} (hg : IsSchur g) : IsSchur (X * g) := by
  rintro (_ | M) p
  · simp
  · rw [sum_range_succ', mul_assoc, coeff_zero_X_mul]
    simp only [coeff_succ_X_mul]
    nlinarith [hg M p, sum_range_succ (fun j => (coeff j p) ^ 2) M, sq_nonneg (coeff M p)]

theorem IsSchur.restrict {g : ℝ⟦X⟧} (hg : IsSchur g) (S : Finset ℕ) (N : ℕ)
    (hS : S ⊆ range N) (p : ℝ⟦X⟧) (hp : ∀ j ∈ range N, j ∉ S → coeff j p = 0) :
    ∑ j ∈ S, (coeff j (g * p)) ^ 2 ≤ ∑ j ∈ S, (coeff j p) ^ 2 := by
  refine (sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => sq_nonneg _).trans ((hg N p).trans_eq ?_)
  exact (sum_subset hS fun j hj hjS => by simp [hp j hj hjS]).symm

theorem IsSchur.coeff_bounds {g : ℝ⟦X⟧} (hg : IsSchur g) {n : ℕ} (hn : 1 ≤ n) :
    (coeff 0 g) ^ 2 ≤ 1 ∧ |coeff n g| ≤ 1 - (coeff 0 g) ^ 2 := by
  have h0 : n ≠ 0 := by omega
  have H (x y : ℝ) : (coeff 0 g * x) ^ 2 + (coeff n g * x + coeff 0 g * y) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    have h := hg.restrict {0, n} (n + 1) (by intro j; simp; omega) (C x + C y * X ^ n) (by
      intro j _ hj; simp only [mem_insert, mem_singleton, not_or] at hj; simp [coeff_C,
          coeff_X_pow, hj.1, hj.2])
    rw [sum_pair h0.symm, sum_pair h0.symm] at h
    simp [mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_C, h0] at h ⊢
    linarith
  have hc : coeff 0 g ^ 2 ≤ 1 := by nlinarith [H 1 0]
  refine ⟨hc, abs_le.mpr (abs_le_of_sq_le_sq' ?_ (by linarith))⟩
  rcases hc.lt_or_eq with hlt | heq
  · have := H (1 - coeff 0 g ^ 2) (coeff 0 g * coeff n g)
    have : coeff n g ^ 2 * (1 - coeff 0 g ^ 2) ≤ (1 - coeff 0 g ^ 2) ^ 3 := by nlinarith
    nlinarith
  · nlinarith [H 1 (coeff 0 g * coeff n g), sq_nonneg (coeff n g)]

theorem IsSchur.abs_coeff_le_one_sub_sq {g : ℝ⟦X⟧} (hg : IsSchur g) {n : ℕ} (hn : 1 ≤ n) :
    |coeff n g| ≤ 1 - (coeff 0 g) ^ 2 :=
  (hg.coeff_bounds hn).2

end AnalyticTools
