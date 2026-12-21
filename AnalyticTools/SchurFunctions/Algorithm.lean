import AnalyticTools.SchurFunctions.Contraction
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.LinearCombination

namespace AnalyticTools

open PowerSeries Finset

noncomputable section

def shift (g : ℝ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.mk fun j => coeff (j + 1) g

theorem X_mul_shift {g : ℝ⟦X⟧} (h0 : coeff 0 g = 0) : X * shift g = g := by
  ext (_ | j) <;> simp [shift, h0, coeff_succ_X_mul]

theorem IsSchur.shift_of_coeff_zero {g : ℝ⟦X⟧} (hg : IsSchur g) (h0 : coeff 0 g = 0) :
    IsSchur (shift g) := by
  intro N p
  let q : ℝ⟦X⟧ := (trunc N p : Polynomial ℝ)
  have hq (j) (hj : j < N) : coeff j q = coeff j p := by simp [q, coeff_trunc, hj]
  have h := hg (N + 1) q
  rw [sum_range_succ', sum_range_succ, show coeff N q = 0 by simp [q, coeff_trunc]] at h
  have e (j) (hj : j ∈ range N) : coeff j (shift g * p) ^ 2 = coeff (j + 1) (g * q) ^ 2 := by
    conv_rhs => rw [← X_mul_shift h0, mul_assoc, coeff_succ_X_mul]
    rw [coeff_mul, coeff_mul]
    exact congrArg (· ^ 2) (sum_congr rfl fun x hx => by
      rw [hq _ (by have := mem_antidiagonal.mp hx; have := mem_range.mp hj; omega)])
  rw [sum_congr rfl e, ← sum_congr rfl fun j hj => congrArg (· ^ 2) (hq j (mem_range.mp hj))]
  nlinarith [sq_nonneg (coeff 0 (g * q))]

def mobius (γ : ℝ) (g : ℝ⟦X⟧) : ℝ⟦X⟧ := (g - C γ) * (1 - C γ * g)⁻¹

theorem constantCoeff_mobius_den (γ : ℝ) (g : ℝ⟦X⟧) :
    constantCoeff (1 - C γ * g) = 1 - γ * coeff 0 g := by simp

theorem mobius_den_ne_zero {γ : ℝ} {g : ℝ⟦X⟧} (h : γ * coeff 0 g ≠ 1) :
    constantCoeff (1 - C γ * g) ≠ 0 := by
  rw [constantCoeff_mobius_den]; exact sub_ne_zero.mpr h.symm

theorem mobius_mul_den {γ : ℝ} {g : ℝ⟦X⟧} (h : γ * coeff 0 g ≠ 1) :
    mobius γ g * (1 - C γ * g) = g - C γ := by
  rw [mobius, mul_assoc, PowerSeries.inv_mul_cancel _ (mobius_den_ne_zero h), mul_one]

theorem coeff_zero_mobius_self (g : ℝ⟦X⟧) : coeff 0 (mobius (coeff 0 g) g) = 0 := by
  simp [mobius]

theorem IsSchur.mobius_image {g : ℝ⟦X⟧} (hg : IsSchur g) {γ : ℝ} (hγ : γ ^ 2 ≤ 1)
    (h0 : γ * coeff 0 g ≠ 1) : IsSchur (mobius γ g) := by
  intro N p
  set D : ℝ⟦X⟧ := 1 - C γ * g with hD
  obtain ⟨w, hw⟩ : ∃ w, w = D⁻¹ * p := ⟨_, rfl⟩
  have hDw : D * w = p := by rw [hw, ← mul_assoc,
      PowerSeries.mul_inv_cancel _ (mobius_den_ne_zero h0), one_mul]
  have key (j : ℕ) : (coeff j p) ^ 2 - (coeff j (mobius γ g * p)) ^ 2 =
      (1 - γ ^ 2) * ((coeff j w) ^ 2 - (coeff j (g * w)) ^ 2) := by
    rw [← hDw, ← mul_assoc, mobius_mul_den h0]
    simp only [hD, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul]
    ring
  have h := mul_nonneg (sub_nonneg.mpr hγ) (sub_nonneg.mpr (hg N w))
  rw [← sum_sub_distrib, mul_sum] at h
  rw [← sub_nonneg, ← sum_sub_distrib]
  exact h.trans_eq (sum_congr rfl fun j _ => (key j).symm)

def schurStep (g : ℝ⟦X⟧) : ℝ⟦X⟧ := shift (mobius (coeff 0 g) g)

def schurSeq (g : ℝ⟦X⟧) : ℕ → ℝ⟦X⟧
  | 0 => g
  | k + 1 => schurStep (schurSeq g k)

def schurParam (g : ℝ⟦X⟧) (j : ℕ) : ℝ := coeff 0 (schurSeq g j)

theorem schurParam_schurStep (g : ℝ⟦X⟧) (j : ℕ) :
    schurParam (schurStep g) j = schurParam g (j + 1) := by
  have h (j : ℕ) : schurSeq (schurStep g) j = schurSeq g (j + 1) := by
    induction j <;> simp [schurSeq, *]
  simp [schurParam, h]

theorem X_mul_schurStep (g : ℝ⟦X⟧) : X * schurStep g = mobius (coeff 0 g) g :=
  X_mul_shift (coeff_zero_mobius_self g)

theorem schurStep_eq_zero_of_sq_eq_one {g : ℝ⟦X⟧} (h : (coeff 0 g) ^ 2 = 1) : schurStep g = 0 := by
  rw [schurStep, mobius, PowerSeries.inv_eq_zero.mpr (by rw [constantCoeff_mobius_den, ← sq, h,
      sub_self]),
    mul_zero]
  ext; simp [shift]

theorem schurStep_eq_of_mul_den {g f : ℝ⟦X⟧} (h : (coeff 0 g) ^ 2 ≠ 1)
    (hrel : g * (1 + C (coeff 0 g) * X * f) = C (coeff 0 g) + X * f) : schurStep g = f := by
  have hXf : X * f = mobius (coeff 0 g) g := by
    have e : X * f * (1 - C (coeff 0 g) * g) = g - C (coeff 0 g) := by linear_combination -hrel
    rw [mobius, ← e, mul_assoc, PowerSeries.mul_inv_cancel _ (mobius_den_ne_zero (by rwa [← sq])),
      mul_one]
  rw [schurStep, ← hXf]
  ext; simp [shift, coeff_succ_X_mul]

theorem mobius_X_mul_schurStep {g : ℝ⟦X⟧} (h : (coeff 0 g) ^ 2 ≠ 1) :
    mobius (-coeff 0 g) (X * schurStep g) = g := by
  have hm := mobius_mul_den (g := g) (by rwa [← sq])
  rw [X_mul_schurStep, mobius, show mobius (coeff 0 g) g - C (-coeff 0 g) =
      g * (1 - C (-coeff 0 g) * mobius (coeff 0 g) g) by rw [map_neg]; linear_combination hm,
    mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
  rw [constantCoeff_mobius_den, coeff_zero_mobius_self]
  norm_num

theorem IsSchur.step {g : ℝ⟦X⟧} (hg : IsSchur g) : IsSchur (schurStep g) := by
  rcases (hg.coeff_bounds le_rfl).1.lt_or_eq with h | h
  · exact (hg.mobius_image h.le (by nlinarith)).shift_of_coeff_zero (coeff_zero_mobius_self g)
  · rw [schurStep_eq_zero_of_sq_eq_one h]
    simpa using isSchur_C (κ := 0) (by simp)

theorem IsSchur.of_step {g : ℝ⟦X⟧} (hg : IsSchur (schurStep g)) (h : (coeff 0 g) ^ 2 < 1) :
    IsSchur g := by
  rw [← mobius_X_mul_schurStep h.ne]
  exact hg.X_mul.mobius_image (by nlinarith) (by rw [coeff_zero_X_mul]; simp)

theorem schurParam_neg (g : ℝ⟦X⟧) (j : ℕ) : schurParam (-g) j = -schurParam g j := by
  have hs (g : ℝ⟦X⟧) : schurStep (-g) = -schurStep g := by
    have : mobius (-coeff 0 g) (-g) = -mobius (coeff 0 g) g := by
      rw [mobius, mobius, map_neg]; ring_nf
    ext; simp only [schurStep, shift, coeff_mk, map_neg, this]
  have h (j : ℕ) : schurSeq (-g) j = -schurSeq g j := by induction j <;> simp [schurSeq, *]
  simp [schurParam, h]

theorem schurStep_sub_dvd {g g' : ℝ⟦X⟧} {N : ℕ} (hd : X ^ (N + 1) ∣ g - g') :
    X ^ N ∣ schurStep g - schurStep g' := by
  have hg : coeff 0 g = coeff 0 g' := by
    simpa [sub_eq_zero] using X_dvd_iff.mp ((dvd_pow_self _ N.succ_ne_zero).trans hd)
  by_cases h2 : (coeff 0 g) ^ 2 = 1
  · simp [schurStep_eq_zero_of_sq_eq_one h2, schurStep_eq_zero_of_sq_eq_one (hg ▸ h2)]
  set γ := coeff 0 g
  have hγ : γ * γ ≠ 1 := by rwa [← sq]

  have key : X * (schurStep g - schurStep g') * (1 - C γ * g') * (1 - C γ * g) =
      C (1 - γ ^ 2) * (g - g') := by
    have m1 := mobius_mul_den (γ := γ) (g := g) hγ
    have m2 := mobius_mul_den (γ := γ) (g := g') (by rwa [← hg])
    rw [map_sub, map_one, map_pow, mul_sub X, X_mul_schurStep, X_mul_schurStep, ← hg]
    linear_combination (1 - C γ * g') * m1 - (1 - C γ * g) * m2
  have hu : IsUnit ((1 - C γ * g') * (1 - C γ * g)) := by
    rw [isUnit_iff_constantCoeff, map_mul, constantCoeff_mobius_den, constantCoeff_mobius_den, ← hg]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hγ.symm) (sub_ne_zero.mpr hγ.symm))
  rw [← mul_dvd_mul_iff_left (X_ne_zero (R := ℝ)), ← pow_succ', ← hu.dvd_mul_right, ← mul_assoc,
      key]
  exact hd.mul_left _

theorem schurParam_eq_of_coeff_eq {g g' : ℝ⟦X⟧} {N : ℕ} (h : ∀ n < N, coeff n g = coeff n g')
    {j : ℕ} (hj : j < N) : schurParam g j = schurParam g' j := by

  have hd (i) (hi : i ≤ N) : X ^ (N - i) ∣ schurSeq g i - schurSeq g' i := by
    induction i with
    | zero => exact X_pow_dvd_iff.mpr fun n hn => by rw [schurSeq, schurSeq, map_sub, h n hn,
        sub_self]
    | succ i ih =>
      exact schurStep_sub_dvd (by rw [show N - (i + 1) + 1 = N - i by omega]; exact ih (by omega))
  simpa [schurParam, sub_eq_zero] using
    X_dvd_iff.mp ((dvd_pow_self _ (by omega : N - j ≠ 0)).trans (hd j hj.le))

theorem IsSchur.eq_C_of_sq_coeff_zero_eq_one {g : ℝ⟦X⟧} (hg : IsSchur g) (h : (coeff 0 g) ^ 2 = 1) :
    g = C (coeff 0 g) := by
  ext (_ | n)
  · simp
  · have := hg.abs_coeff_le_one_sub_sq (n := n + 1) (by omega)
    rw [h, sub_self, abs_nonpos_iff] at this
    simpa [coeff_C] using this

theorem IsSchur.eq_of_schurParam_eq_of_le {g g' : ℝ⟦X⟧} (hg : IsSchur g)
    (hg' : IsSchur g') {n : ℕ} (hunimod : (schurParam g n) ^ 2 = 1)
    (h : ∀ j ≤ n, schurParam g j = schurParam g' j) : g = g' := by
  have h0 : coeff 0 g = coeff 0 g' := h 0 (Nat.zero_le _)
  induction n generalizing g g' with
  | zero =>
    rw [hg.eq_C_of_sq_coeff_zero_eq_one hunimod, hg'.eq_C_of_sq_coeff_zero_eq_one (h0 ▸ hunimod),
        h0]
  | succ n ih =>
    by_cases heq : (coeff 0 g) ^ 2 = 1
    · rw [hg.eq_C_of_sq_coeff_zero_eq_one heq, hg'.eq_C_of_sq_coeff_zero_eq_one (h0 ▸ heq), h0]
    have hs : schurStep g = schurStep g' := ih hg.step hg'.step
      (by rwa [schurParam_schurStep]) (fun j hj => by
        rw [schurParam_schurStep, schurParam_schurStep]; exact h (j + 1) (by omega))
      (h 1 (by omega))
    rw [← mobius_X_mul_schurStep heq, ← mobius_X_mul_schurStep (g := g') (h0 ▸ heq), hs, h0]

end

end AnalyticTools
