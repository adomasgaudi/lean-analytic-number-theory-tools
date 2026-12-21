import Mathlib.Analysis.RCLike.Basic
import AnalyticTools.SchurFunctions.Contraction

namespace AnalyticTools

open Finset PowerSeries RCLike
open scoped ComplexConjugate

noncomputable section

private def Contracts {𝕜 : Type*} [RCLike 𝕜] (g : 𝕜⟦X⟧) : Prop :=
  ∀ (N : ℕ) (p : 𝕜⟦X⟧),
    ∑ j ∈ range N, ‖coeff j (g * p)‖ ^ 2 ≤ ∑ j ∈ range N, ‖coeff j p‖ ^ 2

private theorem reversed_contraction {𝕜 : Type*} [RCLike 𝕜]
    {g : 𝕜⟦X⟧} (hg : Contracts g) (m : ℕ) (p : 𝕜⟦X⟧) :
    ‖coeff m (g * p * p)‖ ≤ ∑ j ∈ range (m + 1), ‖coeff j p‖ ^ 2 := by
  have h := sum_le_sum (s := range (m + 1)) fun j _ =>
    show 2 * (‖coeff j (g * p)‖ * ‖coeff (m - j) p‖) ≤
        ‖coeff j (g * p)‖ ^ 2 + ‖coeff (m - j) p‖ ^ 2 by
      nlinarith only [sq_nonneg (‖coeff j (g * p)‖ - ‖coeff (m - j) p‖)]
  have hreflect :
      (∑ j ∈ range (m + 1), ‖coeff (m - j) p‖ ^ 2) =
        ∑ j ∈ range (m + 1), ‖coeff j p‖ ^ 2 := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (fun j => ‖coeff j p‖ ^ 2) (m + 1)
  rw [← mul_sum, sum_add_distrib, hreflect] at h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  nlinarith only [h, hg (m + 1) p]

private theorem carlson_upper {𝕜 : Type*} [RCLike 𝕜]
    {g : 𝕜⟦X⟧} (hg : Contracts g) {k r : ℕ} (hr : 0 < r) (hkr : k ≤ r) :
    re (coeff (k + r) g) ≤ 1 - (∑ j ∈ range k, ‖coeff j g‖ ^ 2) -
      ‖coeff k g‖ ^ 2 / (if k = r then 1 + ‖coeff 0 g‖ else 1) := by
  let D : ℝ := if k = r then 1 + ‖coeff 0 g‖ else 1
  have hD : 0 < D := by dsimp [D]; split <;> positivity
  let Q : 𝕜⟦X⟧ := mk fun j =>
    if j = 0 then ((D⁻¹ : ℝ) : 𝕜) * conj (coeff k g) else conj (coeff (k - j) g)
  let p : 𝕜⟦X⟧ := 1 + Q * X ^ r
  let S : ℝ := ∑ j ∈ range k, ‖coeff j g‖ ^ 2
  have hp (j : ℕ) :
      coeff j p = (if j = 0 then 1 else 0) +
        (if r ≤ j then coeff (j - r) Q else 0) := by
    simp only [p, map_add, coeff_one, coeff_mul_X_pow']
  have htail : (∑ j ∈ range k, ‖coeff (j + 1) Q‖ ^ 2) = S := by
    simp only [Q, coeff_mk, Nat.add_one_ne_zero, ite_false, norm_conj, S]
    rw [← sum_range_reflect (fun j => ‖coeff j g‖ ^ 2) k]
    apply sum_congr rfl
    intro j _
    rw [show k - (j + 1) = k - 1 - j by omega]
  have hnorm :
      (∑ j ∈ range (k + r + 1), ‖coeff j p‖ ^ 2) = 1 + ‖coeff 0 Q‖ ^ 2 + S := by
    rw [show k + r + 1 = r + (k + 1) by omega, sum_range_add]
    have hfirst : (∑ j ∈ range r, ‖coeff j p‖ ^ 2) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hr)]
      · simp [hp, hr.not_ge]
      · intro j hj hj0
        simp [hp, hj0, (mem_range.mp hj).not_ge]
    have hrest : (∑ j ∈ range (k + 1), ‖coeff (r + j) p‖ ^ 2) =
        ∑ j ∈ range (k + 1), ‖coeff j Q‖ ^ 2 := by
      apply sum_congr rfl
      intro j _
      simp [hp, hr.ne']
    rw [hfirst, hrest, sum_range_succ', htail]
    ring
  have hq : coeff 0 Q = ((D⁻¹ : ℝ) : 𝕜) * conj (coeff k g) := by simp [Q, coeff_mk]
  have hqnorm : D * ‖coeff 0 Q‖ ^ 2 = ‖coeff k g‖ ^ 2 / D := by
    rw [hq, norm_mul, norm_conj, norm_ofReal, abs_of_pos (inv_pos.mpr hD)]
    field_simp [hD.ne']
  have hcross : re (coeff k (Q * g)) = ‖coeff k g‖ ^ 2 / D + S := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ']
    simp only [Nat.sub_zero, map_add, map_sum]
    rw [hq, mul_assoc, RCLike.conj_mul, re_ofReal_mul, ← ofReal_pow, ofReal_re,
      mul_comm D⁻¹, ← div_eq_mul_inv]
    rw [add_comm _ (‖coeff k g‖ ^ 2 / D)]
    congr 1
    rw [← htail]
    apply sum_congr rfl
    intro j _
    rw [show coeff (j + 1) Q = conj (coeff (k - (j + 1)) g) by simp [Q, coeff_mk],
      RCLike.conj_mul, ← ofReal_pow, ofReal_re, norm_conj]
  have hdiag : coeff (k + r) (g * Q * Q * X ^ (r + r)) =
      if k = r then coeff 0 g * coeff 0 Q ^ 2 else 0 := by
    rw [coeff_mul_X_pow']
    by_cases h : k = r
    · subst k
      simp only [le_rfl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul]
      ring
    · simp [h, show ¬ r + r ≤ k + r by omega]
  have hpoly : g * p * p = g + 2 • (Q * g * X ^ r) + g * Q * Q * X ^ (r + r) := by
    simp only [p, pow_add, two_nsmul]
    ring
  have h := (re_le_norm (coeff (k + r) (g * p * p))).trans
    (reversed_contraction hg (k + r) p)
  rw [hnorm, hpoly] at h
  simp only [map_add, coeff_mul_X_pow', ite_eq_left (show r ≤ k + r by omega),
    show k + r - r = k by omega, hdiag, hcross, two_nsmul] at h
  have hlo : -(D - 1) * ‖coeff 0 Q‖ ^ 2 ≤
      re (if k = r then coeff 0 g * coeff 0 Q ^ 2 else 0) := by
    by_cases he : k = r
    · simp only [D, he, ↓reduceIte, add_sub_cancel_left]
      have h := neg_abs_le (re (coeff 0 g * coeff 0 Q ^ 2))
      have hh := abs_re_le_norm (coeff 0 g * coeff 0 Q ^ 2)
      rw [norm_mul, norm_pow] at hh
      linarith only [h, hh]
    · simp [D, he]
  change re (coeff (k + r) g) ≤ 1 - S - ‖coeff k g‖ ^ 2 / D
  nlinarith only [h, hlo, hqnorm]

private theorem carlson_cut {𝕜 : Type*} [RCLike 𝕜]
    {g : 𝕜⟦X⟧} (hg : Contracts g) {k r : ℕ} (hr : 0 < r) (hkr : k ≤ r) :
    ‖coeff (k + r) g‖ ≤ 1 - (∑ j ∈ range k, ‖coeff j g‖ ^ 2) -
      ‖coeff k g‖ ^ 2 / (if k = r then 1 + ‖coeff 0 g‖ else 1) := by
  let b := coeff (k + r) g
  let z : 𝕜 := if b = 0 then 1 else ((‖b‖⁻¹ : ℝ) : 𝕜) * conj b
  have hz : ‖z‖ = 1 := by
    by_cases hb : b = 0
    · simp [z, hb]
    · simp [z, hb, norm_mul]
  have hre : re (z * b) = ‖b‖ := by
    by_cases hb : b = 0
    · simp [hb]
    · rw [show z = ((‖b‖⁻¹ : ℝ) : 𝕜) * conj b by simp [z, hb], mul_assoc,
        RCLike.conj_mul, re_ofReal_mul, ← ofReal_pow, ofReal_re]
      field_simp [norm_ne_zero_iff.mpr hb]
  have hnew : Contracts (C z * g) := by
    intro N p
    simpa only [mul_assoc, coeff_C_mul, norm_mul, hz, one_mul] using hg N p
  have h := carlson_upper hnew hr hkr
  change re (z * coeff (k + r) g) = ‖coeff (k + r) g‖ at hre
  simpa only [coeff_C_mul, norm_mul, hz, one_mul, hre] using h

private theorem odd {𝕜 : Type*} [RCLike 𝕜] {g : 𝕜⟦X⟧} (hg : Contracts g) (k : ℕ) :
    ‖coeff (2 * k + 1) g‖ ≤ 1 - ∑ j ∈ range (k + 1), ‖coeff j g‖ ^ 2 := by
  have h := carlson_cut hg (r := k + 1) (k := k) (by omega) (by omega)
  rw [show k + (k + 1) = 2 * k + 1 by omega, ite_eq_right (by omega), div_one] at h
  rw [sum_range_succ]
  linarith only [h]

private theorem even {𝕜 : Type*} [RCLike 𝕜] {g : 𝕜⟦X⟧} (hg : Contracts g) {k : ℕ}
    (hk : 0 < k) :
    ‖coeff (2 * k) g‖ ≤ 1 - (∑ j ∈ range k, ‖coeff j g‖ ^ 2) -
      ‖coeff k g‖ ^ 2 / (1 + ‖coeff 0 g‖) := by
  simpa [two_mul] using carlson_cut hg hk (le_refl k)

private theorem contracts_real {g : ℝ⟦X⟧} (hg : IsSchur g) : Contracts g := by
  intro N p
  simpa only [Real.norm_eq_abs, sq_abs] using hg N p

theorem carlson_odd_real {g : ℝ⟦X⟧} (hg : IsSchur g) (k : ℕ) :
    |coeff (2 * k + 1) g| ≤ 1 - ∑ j ∈ range (k + 1), coeff j g ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using odd (contracts_real hg) k

theorem carlson_even_real {g : ℝ⟦X⟧} (hg : IsSchur g) {k : ℕ} (hk : 0 < k) :
    |coeff (2 * k) g| ≤ 1 - (∑ j ∈ range k, coeff j g ^ 2) -
      coeff k g ^ 2 / (1 + |coeff 0 g|) := by
  simpa only [Real.norm_eq_abs, sq_abs] using even (contracts_real hg) hk

end

end AnalyticTools
