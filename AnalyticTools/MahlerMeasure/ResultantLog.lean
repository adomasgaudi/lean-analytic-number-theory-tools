import AnalyticTools.MahlerMeasure.Defs
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace AnalyticTools

open Polynomial

theorem sum_log_eq_log_prod (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    (s.map Real.log).sum = Real.log s.prod :=
  (Real.log_multiset_prod fun x hx => (hs x hx).ne').symm

theorem resultant_eq_prod_eval_roots {P F : ℤ[X]} (hm : P.Monic) :
    ((resultant P F P.natDegree F.natDegree : ℤ) : ℂ) =
      ((rts P).map (F.map (algebraMap ℤ ℂ)).eval).prod := by
  have hres := resultant_eq_prod_eval (P.map (algebraMap ℤ ℂ)) (F.map (algebraMap ℤ ℂ))
    F.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [(hm.map _).leadingCoeff, one_pow, one_mul, hm.natDegree_map, resultant_map_map] at hres
  rw [rts, aroots_def, ← hres]
  simp

theorem sum_log_norm_eval_eq_log_abs_resultant {P F : ℤ[X]} (hm : P.Monic)
    (hF : ∀ β ∈ rts P, (F.map (algebraMap ℤ ℂ)).eval β ≠ 0) :
    ((rts P).map (fun β => Real.log ‖(F.map (algebraMap ℤ ℂ)).eval β‖)).sum =
      Real.log |((resultant P F P.natDegree F.natDegree : ℤ) : ℝ)| := by
  rw [← Complex.norm_intCast, resultant_eq_prod_eval_roots hm, Multiset.norm_prod, Multiset.map_map,
    ← sum_log_eq_log_prod _ fun x hx => ?_, Multiset.map_map]
  · rfl
  · obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_pos_iff.mpr (hF β hβ)

theorem sum_log_norm_eval_nonneg {P F : ℤ[X]} (hm : P.Monic)
    (hF : ∀ β ∈ rts P, (F.map (algebraMap ℤ ℂ)).eval β ≠ 0) :
    0 ≤ ((rts P).map (fun β => Real.log ‖(F.map (algebraMap ℤ ℂ)).eval β‖)).sum := by
  rw [sum_log_norm_eval_eq_log_abs_resultant hm hF]
  have h0 : resultant P F P.natDegree F.natDegree ≠ 0 := fun h => by
    have := resultant_eq_prod_eval_roots (F := F) hm
    rw [h, Int.cast_zero, eq_comm, Multiset.prod_eq_zero_iff, Multiset.mem_map] at this
    obtain ⟨β, hβ, h0⟩ := this
    exact hF β hβ h0
  exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h0)

end AnalyticTools
