import AnalyticTools.MahlerMeasure.LogSeries
import AnalyticTools.SchurFunctions.RootSums
import AnalyticTools.MahlerMeasure.Roots

namespace AnalyticTools

open scoped Polynomial
open PowerSeries

noncomputable section

theorem recipRatioReal_eq_C_mul_blaschke {P : ℤ[X]} (hm : P.Monic) :
    recipRatioReal P = C ((P.coeff 0 : ℤ) : ℝ) * blaschke (P.map (algebraMap ℤ ℝ)) := by
  have hrev : (((P.map (algebraMap ℤ ℝ)).reverse : ℝ[X]) : ℝ⟦X⟧) =
      map (algebraMap ℤ ℝ) (P.reverse : ℤ⟦X⟧) := by
    rw [reverse_map_of_injective _ (RingHom.injective_int (algebraMap ℤ ℝ))]
    exact Polynomial.polynomial_map_coe
  have e := congrArg (map (algebraMap ℤ ℝ)) (recipRatio_mul_reverse hm)
  rw [map_mul, map_mul, map_C, ← hrev, ← Polynomial.polynomial_map_coe, eq_intCast] at e
  rw [blaschke, ← mul_assoc, ← e, mul_assoc, PowerSeries.mul_inv_cancel, mul_one]
  rw [constantCoeff_reverse_coe, (hm.map _).leadingCoeff]
  exact one_ne_zero

theorem skewTrace_eq_skewPowerSum {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0)) {n : ℕ}
    (hn : 1 ≤ n) : (skewTrace P n : ℂ) = skewPowerSum (rts P) n := by
  have h0 : P.coeff 0 ≠ 0 := hu.ne_zero
  rw [skewTrace, recipRatioReal_eq_C_mul_blaschke hm, logDerivCoeff_C_mul (by exact_mod_cast h0)
    (constantCoeff_blaschke_ne_zero (hm.map _) (by simpa using h0))]
  refine logDerivCoeff_blaschke ?_ (fun ρ hρ => root_ne_zero h0 hρ) hn
  rw [Polynomial.map_map, show (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ from
    RingHom.ext_int _ _, map_complex_eq_prod hm]

end

end AnalyticTools
