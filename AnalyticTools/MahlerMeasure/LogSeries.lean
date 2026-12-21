import AnalyticTools.MahlerMeasure.Defs
import AnalyticTools.SchurFunctions.LogDerivCoeff
import Mathlib.RingTheory.PowerSeries.Order

namespace AnalyticTools

open scoped Polynomial
open PowerSeries

noncomputable section

def recipRatio (P : ℤ[X]) : ℤ⟦X⟧ :=
  PowerSeries.C (P.coeff 0) * (P : ℤ⟦X⟧) * invOfUnit (P.reverse : ℤ⟦X⟧) 1

abbrev recipRatioReal (P : ℤ[X]) : ℝ⟦X⟧ := PowerSeries.map (algebraMap ℤ ℝ) (recipRatio P)

def skewTrace (P : ℤ[X]) (n : ℕ) : ℝ := logDerivCoeff (recipRatioReal P) n

def firstIndex (P : ℤ[X]) : ℕ := (recipRatio P - 1).order.toNat

def firstCoeff (P : ℤ[X]) : ℤ := coeff (firstIndex P) (recipRatio P)

theorem recipRatio_eq_one_add {P : ℤ[X]} :
    recipRatio P = 1 + X ^ firstIndex P * divXPowOrder (recipRatio P - 1) := by
  rw [firstIndex, X_pow_order_mul_divXPowOrder]
  ring

theorem constantCoeff_reverse_of_monic {P : ℤ[X]} (hm : P.Monic) :
    PowerSeries.constantCoeff (P.reverse : ℤ⟦X⟧) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse, hm.leadingCoeff]

theorem recipRatio_mul_reverse {P : ℤ[X]} (hm : P.Monic) :
    recipRatio P * (P.reverse : ℤ⟦X⟧) = PowerSeries.C (P.coeff 0) * (P : ℤ⟦X⟧) := by
  rw [recipRatio, mul_assoc, invOfUnit_mul _ _ (by rw [constantCoeff_reverse_of_monic hm,
      Units.val_one]),
    mul_one]

theorem constantCoeff_recipRatio {P : ℤ[X]} (hu : IsUnit (P.coeff 0)) :
    PowerSeries.constantCoeff (recipRatio P) = 1 := by
  rw [recipRatio, map_mul, map_mul, constantCoeff_invOfUnit, PowerSeries.constantCoeff_C,
    Polynomial.constantCoeff_coe]
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]

theorem recipRatio_eq_one_iff {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0)) :
    recipRatio P = 1 ↔ Reciprocal P := by
  have hl : P.reverse.coeff 0 = 1 := constantCoeff_reverse_of_monic hm
  have key : recipRatio P = 1 ↔ P.reverse = Polynomial.C (P.coeff 0) * P := by
    rw [← Polynomial.coe_inj, Polynomial.coe_mul, Polynomial.coe_C, ← recipRatio_mul_reverse hm]
    refine ⟨fun h => by rw [h, one_mul], fun h => (mul_left_eq_self₀.mp h.symm).resolve_right
      fun h0 => by simpa [h0] using constantCoeff_reverse_of_monic hm⟩
  rw [key, Reciprocal]
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> rw [h1] <;>
    simp only [map_one, map_neg, one_mul, neg_one_mul]
  · exact ⟨Or.inl, fun h => h.resolve_right fun h' => by
      simpa [h1, hl] using congrArg (fun p => p.coeff 0) h'⟩
  · exact ⟨Or.inr, fun h => h.resolve_left fun h' => by
      simpa [h1, hl] using congrArg (fun p => p.coeff 0) h'⟩

theorem recipRatio_sub_one_ne_zero {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0))
    (hr : ¬ Reciprocal P) : recipRatio P - 1 ≠ 0 :=
  fun h => hr ((recipRatio_eq_one_iff hm hu).mp (sub_eq_zero.mp h))

theorem one_le_firstIndex {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0))
    (hr : ¬ Reciprocal P) :
    1 ≤ firstIndex P := by
  by_contra h
  have := coeff_order (recipRatio_sub_one_ne_zero hm hu hr)
  rw [← firstIndex, show firstIndex P = 0 by omega, map_sub, coeff_zero_one,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_recipRatio hu, sub_self] at this
  exact this rfl

theorem firstCoeff_ne_zero {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0))
    (hr : ¬ Reciprocal P) : firstCoeff P ≠ 0 := by
  intro h0
  have h := coeff_order (recipRatio_sub_one_ne_zero hm hu hr)
  rw [map_sub, coeff_one, ← firstIndex, ← firstCoeff, h0,
      if_neg (by have := one_le_firstIndex hm hu hr; omega)] at h
  exact h (sub_zero 0)

theorem NonReciprocalUnit.one_le_firstIndex {P : ℤ[X]} (hP : NonReciprocalUnit P) :
    1 ≤ firstIndex P :=
  AnalyticTools.one_le_firstIndex hP.admissible.monic hP.unit hP.notReciprocal

theorem skewTrace_eq {P : ℤ[X]} (hm1 : 1 ≤ firstIndex P) {n : ℕ} (hn : n ≤ firstIndex P) :
    skewTrace P n = if n < firstIndex P then 0 else firstIndex P * (firstCoeff P : ℝ) := by
  set m := firstIndex P
  set w := PowerSeries.map (algebraMap ℤ ℝ) (divXPowOrder (recipRatio P - 1))
  have hr : recipRatioReal P = 1 + X ^ m * w := by
    rw [recipRatioReal, recipRatio_eq_one_add, map_add, map_mul, map_pow, map_X, map_one]
  have hw : constantCoeff w = firstCoeff P := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_divXPowOrder, zero_add, firstCoeff,
      ← firstIndex, map_sub]
    simp [coeff_one, show firstIndex P ≠ 0 by omega]
  have hd : eulerDeriv (1 + X ^ m * w) = X ^ m * (C (m : ℝ) * w + eulerDeriv w) := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [coeff_eulerDeriv, coeff_X_pow_mul', show m ≠ 0 by omega]
    by_cases h : m ≤ k
    · simp [coeff_eulerDeriv, coeff_X_pow_mul', coeff_one, hk, h, Nat.cast_sub h]; ring
    · simp [coeff_eulerDeriv, coeff_X_pow_mul', coeff_one, hk, h]
  rw [skewTrace, hr, logDerivCoeff, hd, mul_assoc, coeff_X_pow_mul']
  rcases hn.lt_or_eq with h | rfl
  · simp [h, not_le.mpr h]
  · simp [hw, constantCoeff_eulerDeriv, show m ≠ 0 by omega]

theorem skewTrace_of_lt {P : ℤ[X]} (hm1 : 1 ≤ firstIndex P) {n : ℕ} (hn : n < firstIndex P) :
    skewTrace P n = 0 := by
  rw [skewTrace_eq hm1 hn.le, if_pos hn]

theorem firstIndex_le_abs_skewTrace {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0))
    (hr : ¬ Reciprocal P) :
    (firstIndex P : ℝ) ≤ |skewTrace P (firstIndex P)| := by
  rw [skewTrace_eq (one_le_firstIndex hm hu hr) le_rfl, if_neg (lt_irrefl _), abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _)
    (by exact_mod_cast Int.one_le_abs (firstCoeff_ne_zero hm hu hr))

end

end AnalyticTools
