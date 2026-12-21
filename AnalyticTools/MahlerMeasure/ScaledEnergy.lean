import AnalyticTools.MahlerMeasure.UnitCircle
import AnalyticTools.MahlerMeasure.ResultantLog
import AnalyticTools.SchurFunctions.SchurCohn
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace AnalyticTools
open Polynomial
open scoped ComplexConjugate

namespace ScaledEnergy

private theorem reverse_eval {P : ℤ[X]} (hm : P.Monic) (a : ℂ) :
    (P.reverse.map (algebraMap ℤ ℂ)).eval a =
      ((rts P).map (fun b => 1 - a * b)).prod := by
  rw [← reverse_map_of_injective _ (algebraMap ℤ ℂ).injective_int,
    map_complex_eq_prod hm, reverse_prod_X_sub_C, eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_comm]

private theorem pair_bound {S : ℝ} (hS : 1 < S) {a b : ℂ} (hab : ‖a * b‖ < S)
    (hne : 1 - a * b ≠ 0) :
    -Real.log ‖1 - a / (S : ℂ) * (b / S)‖ + Real.log ‖1 - a * b‖ ≤ Real.log S := by
  have hs : 0 < S := by linarith
  have hc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hn := norm_one_sub_conj_mul_le (S : ℂ) (a * b / S)
    (by simpa [abs_of_pos hs] using hS.le)
    (by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        exact (div_lt_one hs).mpr hab |>.le)
  rw [Complex.conj_ofReal, mul_div_cancel₀ _ hc,
    show (S : ℂ) - a * b / S = S * (1 - a / (S : ℂ) * (b / S)) by field_simp,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs] at hn
  have hp := norm_pos_iff.mpr hne
  have hlog := Real.log_le_log hp hn
  rw [Real.log_mul hs.ne' (right_ne_zero_of_mul (hp.trans_le hn).ne')] at hlog
  linarith

private theorem real_trace (P : ℤ[X]) (m : ℕ) :
    ((rts P).map (fun a => a ^ m)).sum.im = 0 := Complex.conj_eq_iff_im.mp <| by
  conv_rhs => rw [← rts_conj (P := P)]
  simp [map_multiset_sum, Multiset.map_map, Function.comp_def]

private theorem kernel_series {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) (hr : ∀ m : ℕ, (∑ i, z i ^ m).im = 0) :
    HasSum (fun m : ℕ => (∑ i, z i ^ m).re ^ 2 / (m : ℝ))
      (∑ i, ∑ k, -Real.log ‖1 - z i * z k‖) := by
  have h : HasSum (fun m : ℕ => ∑ i, ∑ k, ((z i ^ m * z k ^ m) / m).re)
      (∑ i, ∑ k, -Real.log ‖1 - z i * z k‖) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro k _
    have hprod : ‖z i * z k‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz k).le).trans_lt (hz i)
    simpa only [mul_pow, Complex.neg_re, Complex.log_re] using
      Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hprod)
  convert h using 1
  funext m
  have he : (∑ i, z i ^ m).re ^ 2 / (m : ℝ) =
      (((∑ i, z i ^ m) * (∑ i, z i ^ m)) / (m : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re, hr, zero_mul,
      sub_zero, sq]
  rw [he, Finset.sum_mul, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_div, Complex.re_sum]

end ScaledEnergy

open ScaledEnergy

theorem scaled_energy {P : ℤ[X]} (hP : NonReciprocalUnit P) {R : ℝ} (hR : 1 < R)
    (h : ∀ a ∈ rts P, ‖a‖ < R) (j : ℕ) :
    ∑ m ∈ Finset.Icc 1 j, ((((rts P).map (fun a => a ^ m)).sum.re / (R ^ m)^2)^2 / (m : ℝ))
      ≤ 2 * (P.natDegree : ℝ)^2 * Real.log R := by
  let L := (rts P).toList
  let a : Fin L.length → ℂ := fun i => L[i.1]
  have ha (i : Fin L.length) : a i ∈ rts P :=
    Multiset.mem_toList.mp (List.getElem_mem i.isLt)
  have hsum {K : Type} [AddCommMonoid K] (f : ℂ → K) :
      ∑ i, f (a i) = ((rts P).map f).sum := by
    unfold a
    rw [Fin.sum_univ_fun_getElem L f]
    simp [L]
  have heval (b : ℂ) : (P.reverse.map (algebraMap ℤ ℂ)).eval b =
      ∏ i, (1 - b * a i) := by
    unfold a
    rw [reverse_eval hP.monic, Fin.prod_univ_fun_getElem L (fun x => 1 - b * x)]
    simp [L]
  have hne : ∀ b ∈ rts P, (P.reverse.map (algebraMap ℤ ℂ)).eval b ≠ 0 := by
    intro b hb he
    rw [eval_map, ← aeval_def] at he
    exact hP.notReciprocal (reciprocal_of_common_root hP.admissible (mem_aroots.mp hb).2 he)
  have hp (i k : Fin L.length) : 1 - a i * a k ≠ 0 := by
    have H := hne _ (ha i)
    rw [heval] at H
    exact Finset.prod_ne_zero_iff.mp H k (Finset.mem_univ _)
  have hres : 0 ≤ ∑ i, ∑ k, Real.log ‖1 - a i * a k‖ := by
    refine (sum_log_norm_eval_nonneg hP.monic hne).trans_eq ?_
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [heval, norm_prod, Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (hp i k))]
  have hR0 : 0 < R := by linarith
  have hS : 1 < R ^ 2 := one_lt_pow₀ hR two_ne_zero
  let z := fun i => a i / ((R ^ 2 : ℝ) : ℂ)
  have hz (i : Fin L.length) : ‖z i‖ < 1 := by
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < R ^ 2)]
    exact (div_lt_one (by positivity)).mpr ((h _ (ha i)).trans (by nlinarith))
  have hzsum (m : ℕ) : ∑ i, z i ^ m =
      ((rts P).map (fun b => b ^ m)).sum / (((R ^ m)^2 : ℝ) : ℂ) := by
    simp only [z, div_pow, ← Finset.sum_div, ← Complex.ofReal_pow]
    rw [hsum (fun b => b ^ m), ← pow_mul, Nat.mul_comm, pow_mul]
  have hr (m : ℕ) : (∑ i, z i ^ m).im = 0 := by
    rw [hzsum, Complex.div_ofReal_im, real_trace, zero_div]
  have H := sum_le_hasSum (Finset.Icc 1 j) (fun m _ => by positivity) (kernel_series z hz hr)
  simp only [hzsum, Complex.div_ofReal_re] at H
  refine H.trans ((le_add_of_nonneg_right hres).trans ?_)
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin L.length, ∑ _k : Fin L.length, Real.log (R ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      apply pair_bound hS _ (hp i k)
      rw [norm_mul, sq]
      exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (h _ (ha i)) (h _ (ha k)).le (norm_nonneg _) hR0
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, L,
        Multiset.length_toList, card_rts hP.monic, Real.log_pow, Nat.cast_ofNat]
      ring

end AnalyticTools
