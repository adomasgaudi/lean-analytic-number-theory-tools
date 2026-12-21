import AnalyticTools.MahlerMeasure.Splitting
import AnalyticTools.MahlerMeasure.IndexBound

namespace AnalyticTools.LargeDegree
open scoped Polynomial
open PowerSeries

private theorem scale_skew (s : Multiset ℂ) (R : ℝ) (n : ℕ) :
    skewPowerSum (s.map (fun a => a / (R : ℂ))) n =
    (R : ℂ) ^ n * skewPowerSum s n -
      ((R : ℂ) ^ n - ((R : ℂ) ^ n)⁻¹) * (s.map fun a => a ^ n).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [skewPowerSum]
  | @cons a s ih =>
    unfold skewPowerSum at *
    simp only [Multiset.map_cons, Multiset.sum_cons, inv_div, div_pow, inv_pow]
    simp only [inv_pow] at ih
    rw [ih]
    simp only [div_eq_mul_inv]
    ring

theorem scaled {P : ℤ[X]} (hP : NonReciprocalUnit P) {R : ℝ} (hR : 1 < R)
    (h : ∀ a ∈ rts P, ‖a‖ < R) :
    ∃ g : ℝ⟦X⟧, IsSchur g ∧ coeff 0 g = (R ^ P.natDegree)⁻¹ ∧
      ∀ n : ℕ, 1 ≤ n → logDerivCoeff g n = R ^ n * skewTrace P n -
        (R ^ n - (R ^ n)⁻¹) * ((rts P).map (fun a => a ^ n)).sum.re := by
  have hr : 0 < R := by linarith
  let s := (rts P).map (fun a => a / (R : ℂ))
  have hs : s.map (starRingEnd ℂ) = s := by
    unfold s
    conv_rhs => rw [← rts_conj (P := P)]
    simp [Multiset.map_map]
  have h0 : ∀ a ∈ s, a ≠ 0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact div_ne_zero (root_ne_zero hP.unit.ne_zero hb) (by exact_mod_cast hr.ne')
  have hd : RootsInDisc (realRootPoly s) := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp (aeval_realRootPoly_eq_zero hs ha)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_lt_one hr]
    exact h b hb
  let b := blaschke (realRootPoly s)
  have hb : IsSchur b := (blaschke_spec hd).1
  have he : |coeff 0 b| = (R ^ P.natDegree)⁻¹ := by
    rw [coeff_zero_blaschke, schurCohnParam,
      (realRootPoly_monic hs).leadingCoeff, div_one, abs_coeff_zero_realRootPoly hs]
    unfold s
    simp only [Multiset.map_map, Function.comp_def, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    simp only [div_eq_mul_inv]
    rw [Multiset.prod_map_mul, ← abs_coeff_zero_eq_prod hP.admissible.monic,
      abs_coeff_zero_eq_one hP.unit, one_mul]
    simp [card_rts hP.admissible.monic, ← inv_pow]
  have hlog : ∀ n : ℕ, 1 ≤ n → logDerivCoeff b n = R ^ n * skewTrace P n -
        (R ^ n - (R ^ n)⁻¹) * ((rts P).map (fun a => a ^ n)).sum.re := by
    intro n hn
    have e := logDerivCoeff_blaschke (map_realRootPoly hs) h0 hn
    rw [scale_skew, ← skewTrace_eq_skewPowerSum hP.admissible.monic hP.unit hn,
      ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_sub] at e
    simpa only [b, Complex.ofReal_re, Complex.sub_re,
        Complex.re_ofReal_mul] using congrArg Complex.re e
  rcases le_total 0 (coeff 0 b) with hp | hp
  · rw [abs_of_nonneg hp] at he
    exact ⟨b, hb, he, hlog⟩
  rw [abs_of_nonpos hp] at he
  refine ⟨-b, hb.neg, by rw [map_neg, he], fun n hn => ?_⟩
  have hnz : constantCoeff b ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    intro hz
    rw [hz, neg_zero] at he
    exact (by positivity : 0 < (R ^ P.natDegree)⁻¹).ne he
  rw [show -b = C (-1) * b by simp, logDerivCoeff_C_mul (by norm_num) hnz, hlog n hn]

end AnalyticTools.LargeDegree
