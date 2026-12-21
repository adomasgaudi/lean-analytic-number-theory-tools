import Mathlib.Algebra.Polynomial.Roots
import AnalyticTools.SchurFunctions.ComplexEval

namespace AnalyticTools

open Polynomial

noncomputable section

def complexRoots (u : ℝ[X]) : Multiset ℂ := (u.map (algebraMap ℝ ℂ)).roots

theorem complexRoots_reverse {u : ℝ[X]} (h0 : u.coeff 0 ≠ 0) :
    complexRoots u.reverse = (complexRoots u).map fun a => a⁻¹ := by
  have hu : u ≠ 0 := fun h => h0 (by rw [h, coeff_zero])
  set U := u.map (algebraMap ℝ ℂ)
  have hU0 : U.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective]
    exact (_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hu)
  have hrev : U.reverse = C U.leadingCoeff * (U.roots.map fun a => (1 - C a * X : ℂ[X])).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := U)
        IsAlgClosed.card_roots_eq_natDegree]
    rw [reverse_mul_of_domain, reverse_C, reverse_prod_X_sub_C]
  rw [complexRoots, ← reverse_map_of_injective _ (algebraMap ℝ ℂ).injective, hrev,
      roots_C_mul _ hU0,
    roots_multiset_prod _ fun h => by
      obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h
      simpa using congrArg (fun p : ℂ[X] => p.coeff 0) ha, Multiset.bind_map]
  refine (Multiset.bind_congr fun a ha => ?_).trans (Multiset.bind_singleton _ _)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [mem_roots', IsRoot.def, eval_map, ← aeval_def, ← coeff_zero_eq_aeval_zero'] at ha
    exact h0 ((algebraMap ℝ ℂ).injective (by rw [ha.2, map_zero]))
  rw [show (1 - C a * X : ℂ[X]) = C (-a) * X - C (-1) by rw [C_neg, C_neg, C_1]; ring,
    roots_C_mul_X_sub_C _ (neg_ne_zero.mpr ha0), inv_neg, neg_mul_neg, mul_one]

end

end AnalyticTools
