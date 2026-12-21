import AnalyticTools.MahlerMeasure.Roots
import AnalyticTools.SchurFunctions.ComplexEval
import Mathlib.RingTheory.Polynomial.GaussLemma

namespace AnalyticTools

open Polynomial

theorem reciprocal_of_common_root {P : ℤ[X]} (hA : Admissible P) {β : ℂ} (hP : aeval β P = 0)
    (hQ : aeval β P.reverse = 0) : Reciprocal P := by
  have hm := hA.monic
  have hirr : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hA.irred
  have hdvd : P ∣ P.reverse := (map_dvd_map _ (algebraMap ℤ ℚ).injective_int hm).mp <| by
    by_contra h
    obtain ⟨a, b, hab⟩ := hirr.coprime_iff_not_dvd.mpr h
    have h := congrArg (aeval β) hab
    rw [map_add, map_mul, map_mul, aeval_map_algebraMap, aeval_map_algebraMap, hP, hQ, map_one] at h
    simp at h
  have hZ := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le hm hdvd
    (natDegree_reverse_of_coeff_zero_ne_zero hA.coeff0).le
  rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hA.coeff0)] at hZ
  have hc := congrArg (fun p => p.coeff 0) hZ
  simp only [coeff_C_mul, coeff_zero_reverse, hm.leadingCoeff] at hc
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hc.symm with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl (by rw [hZ, h1, C_1, one_mul])
  · exact Or.inr (by rw [hZ, h1, C_neg, C_1, neg_one_mul])

theorem noCircleRoot_of_not_reciprocal {P : ℤ[X]} (hP : Admissible P) (hr : ¬ Reciprocal P) :
    NoCircleRoot P := fun β hβ h1 => by
  have hroot := (mem_aroots.mp hβ).2
  refine hr (reciprocal_of_common_root hP hroot ?_)
  rw [aeval_reverse_eq_pow_mul_aeval_inv P (by rintro rfl; simp at h1), Complex.inv_eq_conj h1,
    AnalyticTools.aeval_conj, hroot, map_zero, mul_zero]

theorem NonReciprocalUnit.monic {P : ℤ[X]} (hP : NonReciprocalUnit P) : P.Monic
    := hP.admissible.monic

theorem NonReciprocalUnit.toCircleFreeUnit {P : ℤ[X]} (hP : NonReciprocalUnit P) :
    CircleFreeUnit P :=
  ⟨hP.monic, hP.unit, noCircleRoot_of_not_reciprocal hP.admissible hP.notReciprocal⟩

end AnalyticTools
