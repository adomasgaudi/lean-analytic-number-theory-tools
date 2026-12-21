import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace AnalyticTools

noncomputable section

def sinhc (v : ℝ) : ℝ := if v = 0 then 1 else Real.sinh v / v

theorem sinhc_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ sinhc v := by
  unfold sinhc
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (Real.sinh_nonneg_iff.mpr hv) hv

theorem sinhc_mono_of_pos {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) : sinhc v ≤ sinhc w := by
  have hconvex : ConvexOn ℝ (Set.Ici 0) Real.sinh :=
    MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn (by
        rw [Real.deriv_sinh, interior_Ici]
        exact fun a ha b hb hab => Real.cosh_le_cosh.mpr (by
          rwa [abs_of_nonneg (le_of_lt ha), abs_of_nonneg (le_of_lt hb)]))
  have hw := hv.trans_le hvw
  simpa [sinhc, hv.ne', hw.ne', slope_def_field] using
    hconvex.slope_mono (Set.mem_Ici.mpr le_rfl) ⟨hv.le, hv.ne'⟩ ⟨hw.le, hw.ne'⟩ hvw

end

end AnalyticTools
