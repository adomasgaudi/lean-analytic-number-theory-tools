import AnalyticTools.MahlerMeasure.SchurParams
import AnalyticTools.MahlerMeasure.UnitCircle

namespace AnalyticTools

open scoped Polynomial
open PowerSeries

theorem shared_schurParams_le_depth {g g' : ℝ⟦X⟧} (hg : IsSchur g) (hg' : IsSchur g') {a b m : ℕ}
    (ha : ∀ j < a, |schurParam g j| < 1) (ha' : |schurParam g a| = 1)
    (hb : ∀ j < b, |schurParam g' j| < 1) (hb' : |schurParam g' b| = 1)
    (hshare : ∀ j < m, schurParam g j = schurParam g' j) (hne : g ≠ g') : m ≤ a := by
  by_contra! hma
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact (hb a hab).ne (hshare a hma ▸ ha')
  · exact hne (hg.eq_of_schurParam_eq_of_le hg' (by rw [← sq_abs, ha', one_pow])
      fun j hj => hshare j (by omega))
  · exact (ha b hab).ne (by rw [hshare b (by omega), hb'])

theorem index_bound {P : ℤ[X]} (hP : NonReciprocalUnit P) :
    firstIndex P ≤ kIn P ∧ firstIndex P ≤ P.natDegree - kIn P := by
  have hC := hP.toCircleFreeUnit
  obtain ⟨hi, hi1, hi2⟩ := signedBlaschke_spec (rootsInDisc_insidePoly P)
    (coeff_zero_insidePoly_ne_zero hC)
  obtain ⟨ho, ho1, ho2⟩ := signedBlaschke_spec (rootsInDisc_reflectedOutsidePoly P)
    (coeff_zero_reflectedOutsidePoly_ne_zero P)
  rw [natDegree_insidePoly] at hi1 hi2
  rw [natDegree_reflectedOutsidePoly hC.monic hC.noCircle] at ho1 ho2
  have hshare : ∀ j < firstIndex P, schurParam (blaschkeIn P) j = schurParam (blaschkeOut P) j :=
    fun j hj => schurParam_eq_of_coeff_eq (fun n hn => by
      have h := congrArg (coeff n) (blaschkeIn_sub_blaschkeOut hC)
      rwa [map_sub, coeff_X_pow_mul', if_neg (by omega), sub_eq_zero] at h) hj
  have hne : blaschkeIn P ≠ blaschkeOut P := fun h => hP.notReciprocal <|
    (recipRatio_eq_one_iff hC.monic hC.unit).mp <|
      PowerSeries.map_injective (algebraMap ℤ ℝ) (RingHom.injective_int _) <| by
        rw [map_one]
        refine mul_right_cancel₀ (fun h0 => (Real.exp_pos (-logMahler P)).ne ?_)
          ((blaschkeIn_eq_recipRatio_mul hC).symm.trans (h.trans (one_mul _).symm))
        rw [← coeff_zero_blaschkeOut, h0, map_zero]
  exact ⟨shared_schurParams_le_depth hi ho hi1 hi2 ho1 ho2 hshare hne,
    shared_schurParams_le_depth ho hi ho1 ho2 hi1 hi2 (fun j hj => (hshare j hj).symm) (Ne.symm
        hne)⟩

end AnalyticTools
