import AnalyticTools.CertifiedArithmetic.Modular
import Mathlib.Data.ZMod.Basic

namespace CertCheck

open CertCheck Polynomial

namespace FiniteFactors

noncomputable def poly {R : Type*} [CommRing R] : List R → R[X]
  | [] => 0
  | a :: as => C a + X * poly as

theorem coeff_poly {R : Type*} [CommRing R] (as : List R) (i : ℕ) : (poly as).coeff i = as.getD i 0 := by
  induction as generalizing i with
  | nil => simp [poly]
  | cons a as ih => cases i <;> simp [poly, coeff_X_mul, ih]

theorem degree_poly {R : Type*} [CommRing R] {as : List R} (h : as.getD (as.length - 1) 0 ≠ 0) :
    (poly as).natDegree = as.length - 1 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [coeff_poly, List.getD_eq_default _ _ (by omega)]) (by rwa [coeff_poly])

def add {R : Type*} [Add R] : List R → List R → List R
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: add as bs

def mul {R : Type*} [Add R] [Mul R] [Zero R] : List R → List R → List R
  | [], _ => []
  | a :: as, bs => add (bs.map (a * ·)) (0 :: mul as bs)

def pow {R : Type*} [Semiring R] (as : List R) : ℕ → List R
  | 0 => [1]
  | n + 1 => mul as (pow as n)

theorem poly_add {R : Type*} [CommRing R] (as bs : List R) : poly (add as bs) = poly as + poly bs := by
  induction as generalizing bs with
  | nil => simp [add, poly]
  | cons a as ih => cases bs <;> simp only [add, poly, ih, map_add, mul_add] <;> abel

theorem poly_mul {R : Type*} [CommRing R] (as bs : List R) : poly (mul as bs) = poly as * poly bs := by
  have scale (a : R) (bs : List R) : poly (bs.map (a * ·)) = C a * poly bs := by
    induction bs <;> simp [poly, *, mul_add, mul_left_comm]
  induction as with
  | nil => simp [mul, poly]
  | cons a as ih => simp only [mul, poly_add, scale, poly, ih, map_zero, zero_add]; ring

def equal {R : Type*} [Zero R] [DecidableEq R] (as bs : List R) : Bool :=
  (List.range (max as.length bs.length)).all fun i => as.getD i 0 == bs.getD i 0

theorem equal_sound {R : Type*} [CommRing R] [DecidableEq R] {as bs : List R} (h : equal as bs = true) : poly as = poly bs := by
  ext i
  simp only [coeff_poly]
  by_cases hi : i < max as.length bs.length
  · exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

structure Step (p : ℕ) where
  rem : List (ZMod p)
  quo : List (ZMod p)
  left : List (ZMod p)
  right : List (ZMod p)

def checkSteps (p d i : ℕ) (f a : List (ZMod p)) : List (Step p) → Bool
  | [] => equal a [0, 1]
  | s :: ss =>
    equal (pow a p) (add (mul f s.quo) s.rem) &&
    (if i + 1 ∣ d ∧ i + 1 ≠ d then
      equal (add (mul s.left f) (mul s.right (add s.rem [0, -1]))) [1]
     else true) &&
    checkSteps p d (i + 1) f s.rem ss

private theorem checkSteps_sound {p d i : ℕ} [Fact p.Prime] {f a : List (ZMod p)}
    {ss : List (Step p)} (h : checkSteps p d i f a ss = true)
    (ha : poly f ∣ X ^ (p ^ i) - poly a) :
    (poly f ∣ X ^ (p ^ (i + ss.length)) - X) ∧
      ∀ j, i < j → j ≤ i + ss.length → j ∣ d → j ≠ d → IsCoprime (poly f) (X ^ (p ^ j) - X) := by
  induction ss generalizing i a with
  | nil =>
    have he : poly a = X := by simpa [poly] using equal_sound (show equal a [0, 1] = true from h)
    exact ⟨by simpa [he] using ha, fun j hj hle _ _ => by simp at hle; omega⟩
  | cons s ss ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    obtain ⟨⟨hstep, hbez⟩, hrest⟩ := h
    have hpow (n) : poly (pow a n) = poly a ^ n := by
      induction n <;> simp [pow, poly, poly_mul, pow_succ', *]
    have hpower := equal_sound hstep
    rw [hpow, poly_add, poly_mul] at hpower
    have hnext := frobenius_step p ha ⟨poly s.quo, by rw [hpower, add_sub_cancel_right]⟩
    obtain ⟨hdvd, hcoprime⟩ := ih hrest hnext
    have hend : i + (s :: ss).length = i + 1 + ss.length := by simp; omega
    refine ⟨by simpa only [hend] using hdvd, fun j hj hle hjd hne => ?_⟩
    by_cases hfirst : j = i + 1
    · subst j
      have hgood := equal_sound (by simpa [hjd, hne] using hbez)
      simp only [poly_add, poly_mul, show poly ([0, -1] : List (ZMod p)) = -X by simp [poly],
        ← sub_eq_add_neg] at hgood
      exact coprime_frobenius hnext ⟨poly s.left, poly s.right, by simpa [poly] using hgood⟩
    · exact hcoprime j (by omega) (by rwa [← hend]) hjd hne

theorem irreducible_of_steps {p : ℕ} [Fact p.Prime] (f : List (ZMod p))
    (hl : f.getD (f.length - 1) 0 ≠ 0) (hd : 0 < f.length - 1) (ss : List (Step p))
    (hlen : ss.length = f.length - 1)
    (h : checkSteps p (f.length - 1) 0 f [0, 1] ss = true) : Irreducible (poly f) := by
  have hn := degree_poly hl
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rwa [hn]), hn, Nat.card_zmod]
  obtain ⟨hdvd, hcoprime⟩ := checkSteps_sound h (by simp [poly])
  rw [zero_add, hlen] at hdvd hcoprime
  exact ⟨hdvd, fun j hj hne => hcoprime j (Nat.pos_of_dvd_of_pos hj hd) (Nat.le_of_dvd hd hj) hj hne⟩

theorem irreducible_linear {R : Type*} [Field R] (a : R) : Irreducible (poly [a, 1]) := by
  simpa [poly, add_comm, sub_eq_add_neg] using irreducible_X_sub_C (-a)

def product {R : Type*} [CommRing R] : List (List R) → List R
  | [] => [1]
  | f :: fs => mul f (product fs)

theorem checked_pattern {p : ℕ} [Fact p.Prime] (as : List ℤ) (c : ZMod p)
    (fs : List (List (ZMod p))) (hl : as.getD (as.length - 1) 0 ≠ 0)
    (hlm : (as.getD (as.length - 1) 0 : ZMod p) ≠ 0) (hc : c ≠ 0)
    (hf : ∀ f ∈ fs, f.getD (f.length - 1) 0 ≠ 0 ∧ Irreducible (poly f))
    (he : equal (as.map (Int.castRingHom (ZMod p))) (mul [c] (product fs)) = true) :
    ModDegreePattern (Schur.poly as) (fs.map fun f => f.length - 1) := by
  have hlead : (Schur.poly as).leadingCoeff = as.getD (as.length - 1) 0 := by
    rw [← coeff_natDegree, Schur.degree_poly hl, Schur.coeff_poly]; rfl
  have hmap (as : List ℤ) : poly (as.map (Int.castRingHom (ZMod p))) = (Schur.poly as).map (Int.castRingHom (ZMod p)) := by
    induction as <;> simp_all [poly, Schur.poly]
  have hprod (fs : List (List (ZMod p))) : poly (product fs) = (fs.map poly).prod := by
    induction fs <;> simp [product, poly, poly_mul, *]
  have h := equal_sound he
  rw [hmap, poly_mul, hprod] at h
  simp [poly] at h
  have := modDegreePattern _ (by simpa [hlead] using hlm) (fs.map poly)
    (fun f hf' => by obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'; exact (hf g hg).2) hc h
  rwa [List.map_map, List.map_congr_left (f := natDegree ∘ poly) (fun f hf' => degree_poly (hf f hf').1)] at this

end FiniteFactors
end CertCheck
