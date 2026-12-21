import AnalyticTools.SchurFunctions.Algorithm
import AnalyticTools.SchurFunctions.SchurCohn

namespace AnalyticTools

open PowerSeries

noncomputable section

theorem constantCoeff_reverse_coe (u : Polynomial ℝ) :
    constantCoeff ((u.reverse : Polynomial ℝ) : ℝ⟦X⟧) = u.leadingCoeff := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_reverse]

def blaschke (u : Polynomial ℝ) : ℝ⟦X⟧ := (u : ℝ⟦X⟧) * ((u.reverse : Polynomial ℝ) : ℝ⟦X⟧)⁻¹

theorem blaschke_mul_reverse {u : Polynomial ℝ} (hu : u ≠ 0) :
    blaschke u * ((u.reverse : Polynomial ℝ) : ℝ⟦X⟧) = u := by
  rw [blaschke, mul_assoc, PowerSeries.inv_mul_cancel _
    (by rw [constantCoeff_reverse_coe]; exact Polynomial.leadingCoeff_ne_zero.mpr hu), mul_one]

theorem coeff_zero_blaschke (u : Polynomial ℝ) : coeff 0 (blaschke u) = schurCohnParam u := by
  rw [coeff_zero_eq_constantCoeff_apply, blaschke, map_mul, PowerSeries.constantCoeff_inv,
    constantCoeff_reverse_coe, Polynomial.constantCoeff_coe, schurCohnParam, div_eq_mul_inv]

theorem constantCoeff_blaschke_ne_zero {u : Polynomial ℝ} (hmon : u.Monic) (h0 : u.coeff 0 ≠ 0) :
    constantCoeff (blaschke u) ≠ 0 := by
  rwa [← coeff_zero_eq_constantCoeff_apply, coeff_zero_blaschke, schurCohnParam, hmon.leadingCoeff,
    div_one]

theorem schurStep_blaschke {u : Polynomial ℝ} (hu : RootsInDisc u) (hn : 1 ≤ u.natDegree) :
    schurStep (blaschke u) = blaschke (schurCohnStep u) := by
  have hu' := rootsInDisc_schurCohnStep hu hn
  have hB (v : Polynomial ℝ) (hv : v ≠ 0) : ((v.reverse : Polynomial ℝ) : ℝ⟦X⟧) ≠ 0 := fun h => by
    simpa [constantCoeff_reverse_coe, hv] using congrArg constantCoeff h
  apply schurStep_eq_of_mul_den
  · rw [coeff_zero_blaschke]
    exact ((sq_lt_one_iff_abs_lt_one _).mpr (abs_schurCohnParam_lt hu hn)).ne
  rw [coeff_zero_blaschke]
  have hc := blaschke_mul_reverse hu.ne_zero
  have hc' := blaschke_mul_reverse hu'.ne_zero
  have hB' := congrArg (fun q : Polynomial ℝ => (q : ℝ⟦X⟧)) (reverse_schurCohnStep hu hn)
  have hX := congrArg (fun q : Polynomial ℝ => (q : ℝ⟦X⟧)) (X_mul_schurCohnStep u hu.ne_zero)
  simp only [Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_sub, Polynomial.coe_C] at hB' hX
  refine mul_right_cancel₀ (mul_ne_zero (hB u hu.ne_zero) (hB _ hu'.ne_zero)) ?_
  set A : ℝ⟦X⟧ := (u : ℝ⟦X⟧)
  set B : ℝ⟦X⟧ := ((u.reverse : Polynomial ℝ) : ℝ⟦X⟧)
  set A' : ℝ⟦X⟧ := ((schurCohnStep u : Polynomial ℝ) : ℝ⟦X⟧)
  set B' : ℝ⟦X⟧ := (((schurCohnStep u).reverse : Polynomial ℝ) : ℝ⟦X⟧)
  set g := C (schurCohnParam u)
  set b' := blaschke (schurCohnStep u)
  linear_combination (B' + g * X * b' * B') * hc + (g * X * A - X * B) * hc' + (A - g * B) * hB'
    + (g * A - B) * hX

theorem blaschke_spec {u : Polynomial ℝ} (hu : RootsInDisc u) : IsSchur (blaschke u) ∧
    (∀ j < u.natDegree, |schurParam (blaschke u) j| < 1) ∧
    |schurParam (blaschke u) u.natDegree| = 1 := by
  induction h : u.natDegree generalizing u with
  | zero =>
    have hc := hu.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hc ⊢
    have hb : blaschke (Polynomial.C (u.coeff 0)) = 1 := by
      rw [blaschke, Polynomial.reverse_C, PowerSeries.mul_inv_cancel _ (by simpa using hc)]
    simp [hb, schurParam, schurSeq, IsSchur]
  | succ n ih =>
    have h1 : 1 ≤ u.natDegree := by omega
    obtain ⟨hS, hlt, heq⟩ := ih (rootsInDisc_schurCohnStep hu h1)
      (by rw [natDegree_schurCohnStep hu h1, h]; rfl)
    have hc : coeff 0 (blaschke u) ^ 2 < 1 := by
      rw [coeff_zero_blaschke, sq_lt_one_iff_abs_lt_one]; exact abs_schurCohnParam_lt hu h1
    rw [← schurStep_blaschke hu h1] at hS hlt heq
    refine ⟨hS.of_step hc, fun j hj => ?_, by rwa [← schurParam_schurStep]⟩
    rcases j with _ | j
    · exact (sq_lt_one_iff_abs_lt_one _).mp hc
    · rw [← schurParam_schurStep]; exact hlt j (by omega)

end

end AnalyticTools
