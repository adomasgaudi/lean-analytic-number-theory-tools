import AnalyticTools.SchurFunctions.Contraction

namespace AnalyticTools

open PowerSeries Finset

noncomputable section

theorem IsSchur.sum_sq_le_on {g : ℝ⟦X⟧} (hg : IsSchur g) (S : Finset ℕ) (N : ℕ) (hS : S ⊆ range N)
    (p : ℝ⟦X⟧) (hp : ∀ j ∈ range N, j ∉ S → coeff j p = 0) :
    ∑ j ∈ S, (coeff j (g * p)) ^ 2 ≤ ∑ j ∈ S, (coeff j p) ^ 2 := by
  calc ∑ j ∈ S, (coeff j (g * p)) ^ 2 ≤ ∑ j ∈ range N, (coeff j (g * p)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ j ∈ range N, (coeff j p) ^ 2 := hg N p
    _ = ∑ j ∈ S, (coeff j p) ^ 2 := by
        symm
        apply sum_subset hS
        intro j hj hjS
        rw [hp j hj hjS]
        ring

theorem coeff_mul_CXpow (g : ℝ⟦X⟧) (a : ℝ) (e j : ℕ) :
    coeff j (g * (C a * X ^ e)) = if e ≤ j then a * coeff (j - e) g else 0 := by
  rw [show g * (C a * X ^ e) = C a * (g * X ^ e) by ring, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

theorem IsSchur.four_point {g : ℝ⟦X⟧} (hg : IsSchur g) {m k : ℕ} (hm : 1 ≤ m) (hmk : m < k)
    (x0 x1 x2 x3 : ℝ) :
    (coeff 0 g * x0) ^ 2 + (coeff m g * x0 + coeff 0 g * x1) ^ 2 +
      (coeff k g * x0 + coeff (k - m) g * x1 + coeff 0 g * x2) ^ 2 +
      (coeff (m + k) g * x0 + coeff k g * x1 + coeff m g * x2 + coeff 0 g * x3) ^ 2 ≤
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 := by
  set p : ℝ⟦X⟧ := C x0 * X ^ 0 + C x1 * X ^ m + C x2 * X ^ k + C x3 * X ^ (m + k) with hp
  have a1 : (0 : ℕ) ≠ m := by omega
  have a2 : (0 : ℕ) ≠ k := by omega
  have a3 : (0 : ℕ) ≠ m + k := by omega
  have a4 : m ≠ k := by omega
  have a5 : m ≠ m + k := by omega
  have a6 : k ≠ m + k := by omega
  have h := hg.sum_sq_le_on {0, m, k, m + k} (m + k + 1)
    (by intro j hj; simp only [mem_insert, mem_singleton] at hj; simp only [mem_range]; omega) p
    (by
      intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      simp only [hp, map_add, coeff_C_mul_X_pow, if_neg hj.1, if_neg hj.2.1, if_neg hj.2.2.1,
        if_neg hj.2.2.2, add_zero])
  have m1 : (0 : ℕ) ∉ ({m, k, m + k} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨a1, a2, a3⟩
  have m2 : m ∉ ({k, m + k} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨a4, a5⟩
  have m3 : k ∉ ({m + k} : Finset ℕ) := by simp only [mem_singleton]; exact a6
  rw [sum_insert m1, sum_insert m2, sum_insert m3, sum_singleton, sum_insert m1, sum_insert m2,
    sum_insert m3, sum_singleton] at h
  simp only [hp, mul_add, map_add, coeff_mul_CXpow, coeff_C_mul_X_pow] at h
  have e1 : ¬ m ≤ 0 := by omega
  have e2 : ¬ k ≤ 0 := by omega
  have e3 : ¬ m + k ≤ 0 := by omega
  have e4 : ¬ k ≤ m := by omega
  have e5 : ¬ m + k ≤ m := by omega
  have e6 : ¬ m + k ≤ k := by omega
  have e7 : m ≤ k := by omega
  have e8 : m ≤ m + k := by omega
  have e9 : k ≤ m + k := by omega
  have f1 : m + k - m = k := by omega
  have f2 : m + k - k = m := by omega
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, e9, f1, f2, le_refl, Nat.sub_self, Nat.sub_zero,
    if_true, if_false, zero_le, a1, a2, a3, a4, a5, a6, a1.symm, a2.symm, a3.symm, a4.symm,
    a5.symm, a6.symm, add_zero, zero_add] at h
  nlinarith [h]

theorem IsSchur.three_point {g : ℝ⟦X⟧} (hg : IsSchur g) {n : ℕ} (hn : 1 ≤ n) (x0 x1 x2 : ℝ) :
    (coeff 0 g * x0) ^ 2 + (coeff n g * x0 + coeff 0 g * x1) ^ 2 +
      (coeff (2 * n) g * x0 + coeff n g * x1 + coeff 0 g * x2) ^ 2 ≤ x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  have h := hg.four_point hn (by omega : n < 2 * n) x0 x1 x2 0
  rw [show 2 * n - n = n by omega] at h
  nlinarith [sq_nonneg (coeff (n + 2 * n) g * x0 + coeff (2 * n) g * x1 + coeff n g * x2 +
    coeff 0 g * 0)]

theorem IsSchur.second_order {g : ℝ⟦X⟧} (hg : IsSchur g) {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : coeff 0 g = c) (hc1 : c < 1) (hcm : -1 < c) :
    (coeff n g) ^ 2 ≤ (1 - c) * (1 - c ^ 2 - coeff (2 * n) g) ∧
      (coeff n g) ^ 2 ≤ (1 + c) * (1 - c ^ 2 + coeff (2 * n) g) := by
  set b := coeff n g
  set e := coeff (2 * n) g
  have H : ∀ x0 x1 x2 : ℝ, (c * x0) ^ 2 + (b * x0 + c * x1) ^ 2 + (e * x0 + b * x1 + c * x2) ^ 2 ≤
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
    intro x0 x1 x2; have := IsSchur.three_point hg hn x0 x1 x2; rw [hc] at this; exact this

  have hJ : ∀ x0 x1 x2 : ℝ,
      |x2 * (c * x0) + x1 * (b * x0 + c * x1) + x0 * (e * x0 + b * x1 + c * x2)| ≤
        x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
    intro x0 x1 x2
    have := H x0 x1 x2
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x2 + c * x0), sq_nonneg (x1 + (b * x0 + c * x1)),
        sq_nonneg (x0 + (e * x0 + b * x1 + c * x2))]
    · nlinarith [sq_nonneg (x2 - c * x0), sq_nonneg (x1 - (b * x0 + c * x1)),
        sq_nonneg (x0 - (e * x0 + b * x1 + c * x2))]
  constructor
  · have h := (abs_le.mp (hJ (1 - c) b (c * (1 - c)))).2
    have h1 : 0 < 1 - c := by linarith
    have : (1 - c) * (b ^ 2) ≤ (1 - c) * ((1 - c) * (1 - c ^ 2 - e)) := by nlinarith
    exact le_of_mul_le_mul_left this h1
  · have h := (abs_le.mp (hJ (1 + c) (-b) (-(c * (1 + c))))).1
    have h1 : 0 < 1 + c := by linarith
    have : (1 + c) * (b ^ 2) ≤ (1 + c) * ((1 + c) * (1 - c ^ 2 + e)) := by nlinarith
    exact le_of_mul_le_mul_left this h1

end

end AnalyticTools
