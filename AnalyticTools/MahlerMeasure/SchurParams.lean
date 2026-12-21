import AnalyticTools.MahlerMeasure.RootPolys
import Mathlib.Basic.Real.Sign

namespace AnalyticTools

open scoped Polynomial
open PowerSeries

noncomputable section

def signedBlaschke (u : ℝ[X]) : ℝ⟦X⟧ := C (Real.sign (u.coeff 0)) * blaschke u

theorem sign_mul_self_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r * r = |r| := by
  rcases hr.lt_or_gt with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, neg_one_mul]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

theorem sign_eq_one_or_neg_one {r : ℝ} (hr : r ≠ 0) : Real.sign r = 1 ∨ Real.sign r = -1 :=
  (Real.sign_apply_eq_of_ne_zero r hr).symm

theorem coeff_zero_signedBlaschke {u : ℝ[X]} (hmon : u.Monic) :
    coeff 0 (signedBlaschke u) = |u.coeff 0| := by
  rw [signedBlaschke, coeff_C_mul, coeff_zero_blaschke, schurCohnParam, hmon.leadingCoeff, div_one]
  rcases eq_or_ne (u.coeff 0) 0 with h | h
  · simp [h]
  · exact sign_mul_self_of_ne_zero h

theorem signedBlaschke_spec {u : ℝ[X]} (hu : RootsInDisc u) (h0 : u.coeff 0 ≠ 0) :
    IsSchur (signedBlaschke u) ∧ (∀ j < u.natDegree, |schurParam (signedBlaschke u) j| < 1) ∧
      |schurParam (signedBlaschke u) u.natDegree| = 1 := by
  obtain ⟨h1, h2, h3⟩ := blaschke_spec hu
  rcases sign_eq_one_or_neg_one h0 with h | h <;>
    simp only [signedBlaschke, h, map_one, one_mul, map_neg, neg_one_mul, schurParam_neg, abs_neg]
  exacts [⟨h1, h2, h3⟩, ⟨h1.neg, h2, h3⟩]

def blaschkeIn (P : ℤ[X]) : ℝ⟦X⟧ := signedBlaschke (insidePoly P)

def blaschkeOut (P : ℤ[X]) : ℝ⟦X⟧ := signedBlaschke (reflectedOutsidePoly P)

theorem coeff_zero_blaschkeIn {P : ℤ[X]} (hP : CircleFreeUnit P) :
    coeff 0 (blaschkeIn P) = Real.exp (-logMahler P) := by
  rw [blaschkeIn, coeff_zero_signedBlaschke (insidePoly_monic P), abs_coeff_zero_insidePoly hP]

theorem coeff_zero_blaschkeOut (P : ℤ[X]) : coeff 0 (blaschkeOut P) = Real.exp (-logMahler P) := by
  rw [blaschkeOut, coeff_zero_signedBlaschke (reflectedOutsidePoly_monic P),
    abs_coeff_zero_reflectedOutsidePoly]

theorem blaschkeIn_eq_recipRatio_mul {P : ℤ[X]} (hP : CircleFreeUnit P) :
    blaschkeIn P = recipRatioReal P * blaschkeOut P := by
  have hf0 : constantCoeff (recipRatioReal P) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_recipRatio hP.unit, map_one]
  have hout : constantCoeff (blaschkeOut P) = Real.exp (-logMahler P) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_blaschkeOut]
  have hin : constantCoeff (blaschkeIn P) = Real.exp (-logMahler P) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_blaschkeIn hP]
  refine eq_of_logDerivCoeff_eq (by rw [hin]; positivity) (by rw [hin, map_mul, hf0, hout, one_mul])
    fun n hn => ?_
  rw [logDerivCoeff_mul (by rw [hf0]; exact one_ne_zero) (by rw [hout]; positivity)]
  have hL (s : Multiset ℂ) (hs : s.map (starRingEnd ℂ) = s) (hs0 : ∀ ρ ∈ s, ρ ≠ 0)
      (hc : (realRootPoly s).coeff 0 ≠ 0) :
      logDerivCoeff (signedBlaschke (realRootPoly s)) n = (skewPowerSum s n).re := by
    rw [signedBlaschke, logDerivCoeff_C_mul (Real.sign_eq_zero_iff.not.mpr hc)
      (constantCoeff_blaschke_ne_zero (realRootPoly_monic hs) hc),
      ← Complex.ofReal_re (logDerivCoeff _ n), logDerivCoeff_blaschke (map_realRootPoly hs) hs0 hn]
  have h0 := hP.unit.ne_zero
  have hi : logDerivCoeff (blaschkeIn P) n = (skewPowerSum (insideRoots P) n).re :=
    hL _ (insideRoots_conj P) (fun ρ hρ => root_ne_zero h0 (Multiset.mem_of_mem_filter hρ))
      (coeff_zero_insidePoly_ne_zero hP)
  have ho : logDerivCoeff (blaschkeOut P) n = -(skewPowerSum (outsideRoots P) n).re := by
    rw [← Complex.neg_re,
        show -skewPowerSum (outsideRoots P) n = skewPowerSum (reflectedOutsideRoots P) n by
      simp [skewPowerSum, Multiset.map_map, Function.comp_def, ← Multiset.sum_map_neg]]
    refine hL _ (reflectedOutsideRoots_conj P) (fun ρ hρ => ?_)
        (coeff_zero_reflectedOutsidePoly_ne_zero P)
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hρ
    exact inv_ne_zero (root_ne_zero h0 (Multiset.mem_of_mem_filter hβ))
  have hs : skewTrace P n = (skewPowerSum (rts P) n).re := by
    simpa using congrArg Complex.re (skewTrace_eq_skewPowerSum hP.monic hP.unit hn)
  have hcircle (β : ℂ) (h : ‖β‖ = 1) : (β ^ n - β⁻¹ ^ n).re = 0 := by
    rw [Complex.inv_eq_conj h, ← map_pow, Complex.sub_re, Complex.conj_re, sub_self]
  have hsplit (s : Multiset ℂ) : (skewPowerSum s n).re = (skewPowerSum (s.filter (‖·‖ < 1)) n).re +
      (skewPowerSum (s.filter (1 < ‖·‖)) n).re := by
    induction s using Multiset.induction_on with
    | empty => simp [skewPowerSum]
    | cons a s ih =>
      simp only [skewPowerSum] at ih ⊢
      rcases lt_trichotomy ‖a‖ 1 with h | h | h
      · rw [Multiset.filter_cons_of_pos (p := (‖·‖ < 1)) s h,
          Multiset.filter_cons_of_neg (p := (1 < ‖·‖)) s (lt_asymm h)]
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]; ring
      · rw [Multiset.filter_cons_of_neg (p := (‖·‖ < 1)) s h.not_lt,
          Multiset.filter_cons_of_neg (p := (1 < ‖·‖)) s h.symm.not_lt]
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih, hcircle a h]; ring
      · rw [Multiset.filter_cons_of_neg (p := (‖·‖ < 1)) s (lt_asymm h),
          Multiset.filter_cons_of_pos (p := (1 < ‖·‖)) s h]
        simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]; ring
  change _ = skewTrace P n + _
  rw [hi, ho, hs, hsplit (rts P)]
  ring

def echoSeries (P : ℤ[X]) : ℝ⟦X⟧ :=
  PowerSeries.map (algebraMap ℤ ℝ) (divXPowOrder (recipRatio P - 1)) * blaschkeOut P

theorem blaschkeIn_sub_blaschkeOut {P : ℤ[X]} (hP : CircleFreeUnit P) :
    blaschkeIn P - blaschkeOut P = X ^ firstIndex P * echoSeries P := by
  rw [blaschkeIn_eq_recipRatio_mul hP, recipRatioReal, recipRatio_eq_one_add, echoSeries, map_add,
    map_mul, map_pow, map_X, map_one]
  ring

end

end AnalyticTools
