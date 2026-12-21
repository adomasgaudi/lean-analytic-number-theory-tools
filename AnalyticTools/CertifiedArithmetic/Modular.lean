import AnalyticTools.CertifiedArithmetic.SchurCohnTest
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace CertCheck

open Polynomial

def degreeSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => let prev := degreeSums ds; prev ++ prev.map (d + ·)

theorem degree_mem_of_product {k : Type*} [Field k] (fs : List k[X])
    (hf : ∀ f ∈ fs, Irreducible f) {c : k} (hc : c ≠ 0) {a b : k[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : a * b = C c * fs.prod) :
    a.natDegree ∈ degreeSums (fs.map natDegree) := by
  induction fs generalizing a b with
  | nil =>
    have := congrArg natDegree he
    simp [natDegree_mul ha hb] at this; simp [degreeSums]; omega
  | cons f fs ih =>
    have hfi := hf f (by simp)
    have hfs := fun q hq => hf q (List.mem_cons_of_mem f hq)
    have hprod : a * b = f * (C c * fs.prod) := by simpa [mul_left_comm] using he
    simp only [List.map_cons, degreeSums, List.mem_append, List.mem_map]
    rcases hfi.prime.dvd_mul.1 ⟨_, hprod⟩ with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · have hg : g ≠ 0 := right_ne_zero_of_mul ha
      rw [mul_assoc] at hprod
      exact .inr ⟨_, ih hfs hg hb (mul_left_cancel₀ hfi.ne_zero hprod),
        by rw [natDegree_mul hfi.ne_zero hg]⟩
    · rw [mul_left_comm] at hprod
      exact .inl (ih hfs ha (right_ne_zero_of_mul hb) (mul_left_cancel₀ hfi.ne_zero hprod))

def ModDegreePattern (p : ℤ[X]) (ds : List ℕ) : Prop :=
  ∀ a b : ℤ[X], p = a * b → a.natDegree ∈ degreeSums ds

theorem modDegreePattern {p : ℤ[X]} {k : Type*} [Field k] (ν : ℤ →+* k)
    (hl : ν p.leadingCoeff ≠ 0) (fs : List k[X]) (hf : ∀ f ∈ fs, Irreducible f)
    {c : k} (hc : c ≠ 0) (he : p.map ν = C c * fs.prod) :
    ModDegreePattern p (fs.map natDegree) := by
  intro a b hab
  have hh : ν a.leadingCoeff * ν b.leadingCoeff ≠ 0 := by simpa [hab, leadingCoeff_mul] using hl
  have ha := left_ne_zero_of_mul hh
  have hb := right_ne_zero_of_mul hh
  have hm (q : ℤ[X]) (h : ν q.leadingCoeff ≠ 0) : q.map ν ≠ 0 :=
    leadingCoeff_ne_zero.mp (by simpa [leadingCoeff_map_of_leadingCoeff_ne_zero ν h] using h)
  simpa only [natDegree_map_of_leadingCoeff_ne_zero ν ha] using
    degree_mem_of_product fs hf hc (hm a ha) (hm b hb) (by simpa [hab] using he)

theorem frobenius_step {k : Type*} [Field k] (p : ℕ) {f A B : k[X]} {n : ℕ}
    (hA : f ∣ X^(p^n) - A) (hB : f ∣ A^p - B) : f ∣ X^(p^(n + 1)) - B := by
  rw [pow_succ p, pow_mul]
  convert dvd_add (hA.trans (sub_dvd_pow_sub_pow (X^(p^n) : k[X]) A p)) hB using 1
  abel

theorem coprime_frobenius {k : Type*} [Field k] {f A : k[X]} {p n : ℕ}
    (hA : f ∣ X^(p^n) - A) (h : IsCoprime f (A - X)) : IsCoprime f (X^(p^n) - X) := by
  obtain ⟨q, hq⟩ := hA
  obtain ⟨a, b, he⟩ := h
  exact ⟨a - b * q, b, by linear_combination he + b * hq⟩

theorem integer_primitive_of_coeffs {p : ℤ[X]} {i j : ℕ} {a b : ℤ}
    (h : a * p.coeff i + b * p.coeff j = 1) : p.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro c hc
  have hh := (C_dvd_iff_dvd_coeff _ _).mp hc
  exact isUnit_iff_dvd_one.mpr (h ▸ dvd_add (dvd_mul_of_dvd_right (hh i) _) (dvd_mul_of_dvd_right (hh j) _))

theorem irreducible_of_no_small_factor {p : ℤ[X]} (hp : p.IsPrimitive) (hd : 0 < p.natDegree)
    (h : ∀ a b : ℤ[X], p = a * b → 0 < a.natDegree → 2 * a.natDegree ≤ p.natDegree → False) :
    Irreducible (p.map (algebraMap ℤ ℚ)) := by
  have deg {f : ℤ[X]} (hf : f ∣ p) (hn : ¬ IsUnit f) : 0 < f.natDegree := by
    by_contra! h0
    have he := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
    exact hn (he ▸ isUnit_C.mpr ((isPrimitive_iff_isUnit_of_C_dvd.mp hp) _ (he ▸ hf)))
  refine hp.irreducible_iff_irreducible_map_fraction_map.mp (irreducible_iff.mpr
    ⟨fun hu => (Nat.ne_of_gt hd) (natDegree_eq_zero_of_isUnit hu), fun a b he => ?_⟩)
  by_contra! hn
  have ha := deg ⟨b, he⟩ hn.1
  have hb := deg ⟨a, he.trans (mul_comm a b)⟩ hn.2
  have := congrArg natDegree he
  rw [natDegree_mul (ne_zero_of_natDegree_gt ha) (ne_zero_of_natDegree_gt hb)] at this
  rcases le_total a.natDegree b.natDegree with hh | hh
  · exact h a b he ha (by omega)
  · exact h b a (he.trans (mul_comm a b)) hb (by omega)

end CertCheck
