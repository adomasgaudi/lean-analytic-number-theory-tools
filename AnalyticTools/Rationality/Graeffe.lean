import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.Basic

namespace AnalyticTools

open Polynomial

noncomputable section

def IsGraeffe (P Q : ℤ[X]) : Prop :=
  ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ expand ℤ 2 Q = C e * (P * P.comp (-X))

theorem coeff_zero_comp_neg_X (P : ℤ[X]) : (P.comp (-X)).coeff 0 = P.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem IsGraeffe.coeff_zero {P Q : ℤ[X]} (h : IsGraeffe P Q) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Q.coeff 0 = e * P.coeff 0 ^ 2 := by
  obtain ⟨e, he, hQ⟩ := h
  refine ⟨e, he, ?_⟩
  have h0 := congrArg (fun p => p.coeff 0) hQ
  simp only [coeff_expand two_pos, dvd_zero, ite_true, Nat.zero_div, coeff_C_zero,
    mul_coeff_zero, coeff_zero_comp_neg_X] at h0
  rw [h0, sq]

theorem IsGraeffe.coeff_zero_ne_zero {P Q : ℤ[X]} (h : IsGraeffe P Q) (hP : P.coeff 0 ≠ 0) :
    Q.coeff 0 ≠ 0 := by
  obtain ⟨e, he, h0⟩ := h.coeff_zero
  rw [h0]
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  exact mul_ne_zero he0 (pow_ne_zero 2 hP)

theorem IsGraeffe.aeval_sq {P Q : ℤ[X]} (h : IsGraeffe P Q) (β : ℂ) :
    aeval (β ^ 2) Q = 0 ↔ aeval β P = 0 ∨ aeval (-β) P = 0 := by
  obtain ⟨e, he, hQ⟩ := h
  have he0 : (e : ℂ) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  rw [← expand_aeval, hQ, map_mul, map_mul, aeval_comp, aeval_C, map_neg, aeval_X,
    algebraMap_int_eq, eq_intCast, mul_eq_zero, mul_eq_zero]
  simp [he0]

theorem IsGraeffe.exists_sq_eq {P Q : ℤ[X]} (h : IsGraeffe P Q) {γ : ℂ}
    (hγ : aeval γ Q = 0) : ∃ β : ℂ, aeval β P = 0 ∧ β ^ 2 = γ := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq γ (n := 2) two_pos
  rw [← hβ] at hγ
  rcases (h.aeval_sq β).mp hγ with h1 | h1
  · exact ⟨β, h1, hβ⟩
  · exact ⟨-β, h1, by rw [neg_sq, hβ]⟩

end

end AnalyticTools
