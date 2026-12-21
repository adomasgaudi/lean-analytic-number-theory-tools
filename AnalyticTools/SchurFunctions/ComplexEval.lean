import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace AnalyticTools

open Polynomial

theorem reverse_map_of_injective {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) (p : R[X]) : (p.map f).reverse = p.reverse.map f := by
  ext n
  simp [coeff_reverse, natDegree_map_eq_of_injective hf]

theorem reverse_prod_X_sub_C {K : Type*} [Field K] (s : Multiset K) :
    ((s.map fun a => (X - C a : K[X])).prod).reverse =
      (s.map fun a => (1 - C a * X : K[X])).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using reverse_C (1 : K)
  | cons a s ih =>
    have hX : (X : K[X]).reverse = 1 := by rw [← one_mul X, reverse_mul_X, ← C_1, reverse_C]
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons, show (X - C a : K[X]).reverse = 1 - C a * X by
        rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg]; ring]

theorem natDegree_reverse_of_coeff_zero_ne_zero {R : Type*} [Semiring R] {P : R[X]}
    (h0 : P.coeff 0 ≠ 0) : P.reverse.natDegree = P.natDegree := by
  rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]

theorem aeval_reverse_eq_pow_mul_aeval_inv {R : Type*} [CommRing R] [Algebra R ℂ] (P : R[X])
    {z : ℂ} (hz : z ≠ 0) : aeval z P.reverse = z ^ P.natDegree * aeval z⁻¹ P := by
  let _ : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have key := eval₂_reverse_mul_pow (algebraMap R ℂ) z⁻¹ P
  rw [invOf_eq_inv, inv_inv] at key
  rw [aeval_def, aeval_def, ← key, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]

theorem aeval_conj {R : Type*} [CommRing R] [Algebra R ℂ] (P : R[X]) (z : ℂ)
    (hreal : ∀ r : R, (starRingEnd ℂ) (algebraMap R ℂ r) = algebraMap R ℂ r := by intro r; simp) :
    aeval ((starRingEnd ℂ) z) P = (starRingEnd ℂ) (aeval z P) := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  ext r
  exact (hreal r).symm

theorem reverse_expand {R : Type*} [CommRing R] {q : ℕ} (hq : 0 < q) (Q : R[X]) :
    (Polynomial.expand R q Q).reverse = Polynomial.expand R q Q.reverse := by
  ext n
  rw [Polynomial.coeff_reverse, Polynomial.natDegree_expand, Polynomial.coeff_expand hq,
    Polynomial.coeff_expand hq, Polynomial.coeff_reverse]
  by_cases hn : n ≤ Q.natDegree * q
  · rw [Polynomial.revAt_le hn]
    by_cases hd : q ∣ n
    · obtain ⟨t, rfl⟩ := hd
      have ht : t ≤ Q.natDegree := by
        by_contra h
        push Not at h
        nlinarith
      have hdv : q ∣ Q.natDegree * q - q * t := ⟨Q.natDegree - t, by rw [Nat.mul_sub,
          mul_comm Q.natDegree q]⟩
      rw [if_pos hdv, if_pos (dvd_mul_right q t),
        Nat.mul_div_cancel_left t hq, Polynomial.revAt_le ht]
      congr 1
      rw [show Q.natDegree * q - q * t = q * (Q.natDegree - t) by rw [Nat.mul_sub, mul_comm],
        Nat.mul_div_cancel_left _ hq]
    · rw [if_neg hd, if_neg]
      intro h
      have h2 := Nat.dvd_sub (dvd_mul_left q Q.natDegree) h
      rw [show Q.natDegree * q - (Q.natDegree * q - n) = n by omega] at h2
      exact hd h2
  · push Not at hn
    have key : Polynomial.revAt (Q.natDegree * q) n = n := by
      rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun, if_neg (by omega)]
    rw [key]
    by_cases hd : q ∣ n
    · obtain ⟨t, rfl⟩ := hd
      have ht : Q.natDegree < t := by
        by_contra h
        push Not at h
        nlinarith
      have key2 : Polynomial.revAt Q.natDegree t = t := by
        rw [← Polynomial.revAtFun_eq, Polynomial.revAtFun, if_neg (by omega)]
      rw [if_pos (dvd_mul_right q t), Nat.mul_div_cancel_left t hq, key2,
        Polynomial.coeff_eq_zero_of_natDegree_lt ht, ite_self]
    · simp [hd]

end AnalyticTools
