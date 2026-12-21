import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

namespace CertCheck.Schur

open Polynomial
open scoped ComplexConjugate

def ClosedDisc (p : ℤ[X]) : Prop :=
  ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ 1

private theorem int_map_injective : Function.Injective (algebraMap ℤ ℂ) :=
  Int.cast_injective

private theorem eval_norm (p : ℤ[X]) (z : ℂ) :
    ‖aeval z p‖ = |(p.leadingCoeff : ℝ)| *
      ((p.map (algebraMap ℤ ℂ)).roots.map fun a => ‖z - a‖).prod := by
  rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots,
    norm_mul, Multiset.norm_prod_map, leadingCoeff_map_of_injective int_map_injective,
    eq_intCast, Complex.norm_intCast]

theorem constant_le {p : ℤ[X]} (hp : p ≠ 0) (h : ClosedDisc p) :
    |p.coeff 0| ≤ |p.leadingCoeff| := by
  have hpC : p.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff int_map_injective).mpr hp
  have he := eval_norm p 0
  rw [aeval_def, eval₂_at_zero, eq_intCast, Complex.norm_intCast] at he
  exact_mod_cast he.le.trans (mul_le_of_le_one_right (abs_nonneg _) ((Multiset.prod_map_le_prod_map₀ _
    (fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) fun a ha => by
      simpa using h a (by rw [← eval_map_algebraMap]; exact (mem_roots hpC).mp ha)).trans_eq (by simp)))

private theorem factor_bound {a z : ℂ} (ha : ‖a‖ ≤ 1) (hz : 1 < ‖z‖) :
    ‖z‖ * ‖z⁻¹ - a‖ ≤ ‖conj z - a‖ := by
  rw [← norm_mul, mul_sub, mul_inv_cancel₀ (by rintro rfl; norm_num at hz)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm]
  have hid : Complex.normSq (conj z - a) - Complex.normSq (1 - z * a) =
      (Complex.normSq z - 1) * (1 - Complex.normSq a) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  nlinarith [mul_nonneg (sub_nonneg.mpr (Complex.one_le_normSq_iff.mpr hz.le))
    (sub_nonneg.mpr (show Complex.normSq a ≤ 1 by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]))]

theorem reflect_bound {p : ℤ[X]}
    (hp : p ≠ 0) (h : ClosedDisc p) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖aeval z p.reverse‖ ≤ ‖aeval z p‖ := by
  let : Invertible z := invertibleOfNonzero (by rintro rfl; norm_num at hz)
  have he := eval₂_reflect_mul_pow (algebraMap ℤ ℂ) z p.natDegree p.reverse
    (by simpa [Polynomial.reverse] using (natDegree_reflect_le (N := p.natDegree) (p := p)))
  simp only [Polynomial.reverse, reflect_reflect, invOf_eq_inv, ← aeval_def] at he
  change aeval z⁻¹ p * z ^ p.natDegree = aeval z p.reverse at he
  rw [← he, norm_mul, norm_pow]
  conv_rhs => rw [← Complex.norm_conj (aeval z p), show conj (aeval z p) = aeval (conj z) p by
    simp only [aeval_def]; rw [hom_eval₂]; congr 1]
  rw [eval_norm, eval_norm]
  let roots := (p.map (algebraMap ℤ ℂ)).roots
  have card : roots.card = p.natDegree := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map_eq_of_injective int_map_injective]
  have hpC : p.map (algebraMap ℤ ℂ) ≠ 0 := (Polynomial.map_ne_zero_iff int_map_injective).mpr hp
  have hmul :
      ((roots.map fun a => ‖z⁻¹ - a‖).prod * ‖z‖ ^ roots.card) ≤
        (roots.map fun a => ‖conj z - a‖).prod := by
    rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (by intro a _; positivity) (fun a ha =>
      (mul_comm _ _).trans_le (factor_bound (h a (by
        rw [← eval_map_algebraMap]
        exact (mem_roots hpC).mp ha)) hz))
  change |(p.leadingCoeff : ℝ)| * (roots.map fun a => ‖z⁻¹ - a‖).prod * ‖z‖ ^ p.natDegree
    ≤ |(p.leadingCoeff : ℝ)| * (roots.map fun a => ‖conj z - a‖).prod
  rw [← card, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)

theorem step {p q : ℤ[X]}
    (hcoeff : |p.coeff 0| < |p.leadingCoeff|)
    (heq : X * q = C p.leadingCoeff * p - C (p.coeff 0) * p.reverse)
    (h : ClosedDisc p) : ClosedDisc q := by
  intro z hz
  by_contra! hzo
  have hp : p ≠ 0 := by rintro rfl; simp at hcoeff
  have he := congrArg (aeval z) heq
  simp only [map_mul, map_sub, aeval_C, hz, mul_zero, aeval_X] at he
  have he' := congrArg (‖·‖) (sub_eq_zero.mp he.symm)
  simp only [norm_mul, eq_intCast, Complex.norm_intCast] at he'
  exact (he'.le.trans (mul_le_mul_of_nonneg_left (reflect_bound hp h hzo) (abs_nonneg _))).not_gt
    (mul_lt_mul_of_pos_right (by exact_mod_cast hcoeff) (norm_pos_iff.mpr fun e => hzo.not_ge (h z e)))

noncomputable def poly : List ℤ → ℤ[X]
  | [] => 0
  | a :: xs => C a + X * poly xs

private def entry (xs : List ℤ) (i : ℕ) : ℤ := xs.getD i 0

@[simp] theorem coeff_poly (xs : List ℤ) (i : ℕ) : (poly xs).coeff i = entry xs i := by
  induction xs generalizing i with
  | nil => simp [poly, entry]
  | cons a xs ih =>
    cases i with
    | zero => simp [poly, entry]
    | succ i =>
      rw [poly, coeff_add, coeff_C, ite_eq_right (Nat.succ_ne_zero i), zero_add, coeff_X_mul, ih]
      rfl

private def lead (xs : List ℤ) : ℤ := entry xs (xs.length - 1)

theorem degree_poly {xs : List ℤ} (h : entry xs (xs.length - 1) ≠ 0) :
    (poly xs).natDegree = xs.length - 1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro i hi
    rw [coeff_poly]
    exact List.getD_eq_default _ _ (by omega)
  · simpa only [coeff_poly] using h

private theorem lead_poly {xs : List ℤ} (h : lead xs ≠ 0) :
    (poly xs).leadingCoeff = lead xs := by
  rw [← coeff_natDegree, degree_poly h, coeff_poly, lead]

theorem monic_poly {xs : List ℤ} (h : xs.getD (xs.length - 1) 0 = 1) :
    (poly xs).Monic := by
  have hl : lead xs = 1 := h
  rw [Monic, lead_poly (hl.trans_ne (by decide)), hl]

private def transform (xs : List ℤ) : List ℤ :=
  List.ofFn fun i : Fin (xs.length - 1) =>
    lead xs * entry xs (i + 1) - entry xs 0 * entry xs (xs.length - 1 - (i + 1))

private theorem transform_spec (xs : List ℤ) (hl : lead xs ≠ 0) :
    X * poly (transform xs) =
      C (poly xs).leadingCoeff * poly xs - C ((poly xs).coeff 0) * (poly xs).reverse := by
  have hd := degree_poly hl
  ext i
  simp only [coeff_sub, coeff_C_mul, Polynomial.reverse, coeff_reflect, lead_poly hl,
    coeff_poly, hd]
  cases i with
  | zero => simp [lead, mul_comm]
  | succ i =>
    rw [coeff_X_mul, coeff_poly]
    by_cases hi : i < xs.length - 1
    · rw [revAt_le (by omega : i + 1 ≤ xs.length - 1)]
      simp [entry, transform, hi]
    · rw [revAt_eq_self_of_lt (by omega : xs.length - 1 < i + 1),
        show entry xs (i + 1) = 0 from List.getD_eq_default _ _ (by omega),
        show entry (transform xs) i = 0 from List.getD_eq_default _ _ (by simpa [transform] using hi)]
      simp

def rejects : ℕ → List ℤ → Bool
  | 0, _ => false
  | fuel + 1, xs =>
      (lead xs != 0) &&
      (decide (|lead xs| < |entry xs 0|) ||
       (decide (|entry xs 0| < |lead xs|) && rejects fuel (transform xs)))

theorem rejects_sound {fuel : ℕ} {xs : List ℤ} (h : rejects fuel xs = true) :
    ¬ ClosedDisc (poly xs) := by
  induction fuel generalizing xs with
  | zero => simp [rejects] at h
  | succ fuel ih =>
    simp only [rejects, Bool.and_eq_true, bne_iff_ne, ne_eq,
      Bool.or_eq_true, decide_eq_true_eq] at h
    intro hc
    obtain ⟨hl, hv | ⟨hs, ht⟩⟩ := h
    · exact (constant_le (leadingCoeff_ne_zero.mp (lead_poly hl ▸ hl)) hc).not_gt
        (by simpa [lead_poly hl] using hv)
    · exact ih ht (step (by simpa [lead_poly hl] using hs) (transform_spec xs hl) hc)

def scale : List ℤ → List ℤ
  | [] => []
  | a :: xs => (a * 1000 ^ xs.length) :: (scale xs).map (1049 * ·)

private theorem eval_scale_coeffs (xs : List ℤ) (c : ℤ) (z : ℂ) :
    aeval z (poly (xs.map (c * ·))) = (c : ℂ) * aeval z (poly xs) := by
  induction xs with
  | nil => simp [poly]
  | cons a xs ih =>
    simp only [List.map_cons, poly, map_add, map_mul, aeval_X, ih,
      eq_intCast, map_intCast]
    ring

private theorem eval_scale (xs : List ℤ) (z : ℂ) :
    aeval z (poly (scale xs)) =
      (1000 : ℂ) ^ (xs.length - 1) * aeval ((1049 / 1000 : ℂ) * z) (poly xs) := by
  induction xs with
  | nil => simp [scale, poly]
  | cons a xs ih =>
    cases xs with
    | nil => simp [scale, poly]
    | cons b ys =>
      change aeval z (C (a * 1000 ^ (b :: ys).length) +
        X * poly ((scale (b :: ys)).map (1049 * ·))) =
        (1000 : ℂ) ^ ((b :: ys).length + 1 - 1) *
          aeval ((1049 / 1000 : ℂ) * z) (C a + X * poly (b :: ys))
      simp only [map_add, map_mul, map_pow, map_ofNat, aeval_X, eval_scale_coeffs, ih,
        eq_intCast, map_intCast, Int.cast_ofNat, List.length_cons,
        Nat.add_sub_cancel]
      rw [pow_succ]
      ring

theorem outside_of_rejects {fuel : ℕ} {xs : List ℤ} (h : rejects fuel (scale xs) = true) :
    ∃ z : ℂ, aeval z (poly xs) = 0 ∧ (1049 / 1000 : ℝ) < ‖z‖ := by
  obtain ⟨z, he, hz⟩ : ∃ z : ℂ, aeval z (poly (scale xs)) = 0 ∧ 1 < ‖z‖ := by
    by_contra! hn; exact rejects_sound h hn
  rw [eval_scale] at he
  refine ⟨(1049 / 1000 : ℂ) * z, (mul_eq_zero.mp he).resolve_left
    (pow_ne_zero _ (by norm_num)), ?_⟩
  rw [norm_mul, norm_div]
  norm_num [Complex.norm_natCast]
  nlinarith

end CertCheck.Schur
