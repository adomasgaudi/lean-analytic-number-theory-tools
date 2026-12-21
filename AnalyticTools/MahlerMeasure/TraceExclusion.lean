import AnalyticTools.MahlerMeasure.Roots
import Mathlib.FieldTheory.Extension

open Polynomial

namespace AnalyticTools.Trace

theorem degree_le_mul_of_signed_root {P Q : ℚ[X]} (hp : Irreducible P)
    (hq : Q ≠ 0) {η : ℚ} (hη : η ≠ 0) {m : ℕ} (hm : 0 < m)
    {a : ℂ} (ha : aeval a P = 0)
    (hb : aeval ((algebraMap ℚ ℂ η) * a ^ m) Q = 0) :
    P.natDegree ≤ Q.natDegree * m := by
  have hdvd : P ∣ Q.comp (Polynomial.C η * X ^ m) :=
    (hp.dvd_iff_aeval_eq_zero ha).mp (by simpa [aeval_comp] using hb)
  have hdeg : (Polynomial.C η * X ^ m).natDegree = m := natDegree_C_mul_X_pow m η hη
  refine (natDegree_le_of_dvd hdvd fun h => ?_).trans_eq (by rw [natDegree_comp, hdeg])
  rcases comp_eq_zero_iff.mp h with h | ⟨_, hconst⟩
  · exact hq h
  · exact hm.ne' (by rw [← hdeg, hconst, natDegree_C])

theorem signed_conjugate_lifts {P Q : ℚ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hQi : Irreducible Q) (η : ℚ) (m : ℕ) {a b : ℂ}
    (ha : aeval a P = 0) (hQa : aeval ((algebraMap ℚ ℂ η) * a ^ m) Q = 0)
    (hQb : aeval b Q = 0) :
    ∃ a' : ℂ, aeval a' P = 0 ∧ (algebraMap ℚ ℂ η) * a' ^ m = b := by
  let K := IntermediateField.adjoin ℚ ({a} : Set ℂ)
  have haK : a ∈ K := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)
  let aK : K := ⟨a, haK⟩
  let β := (algebraMap ℚ ℂ η) * a ^ m
  have hβ : β ∈ K := K.mul_mem (K.algebraMap_mem η) (pow_mem haK m)
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval
    (fun x hx => (Set.mem_singleton_iff.mp hx) ▸ ⟨⟨P, hP, ha⟩, IsAlgClosed.splits _⟩) hβ
    (minpoly.eq_of_irreducible_of_monic hQi hQa hQ ▸ hQb)
  refine ⟨σ aK, ?_, ?_⟩
  · rw [aeval_algHom_apply, show aeval aK P = 0 from K.val.injective
      (((aeval_algHom_apply K.val aK P).symm.trans ha).trans (map_zero K.val).symm), map_zero]
  · rwa [show (⟨β, hβ⟩ : K) = (algebraMap ℚ K η) * aK ^ m from rfl, map_mul, map_pow,
      AlgHom.commutes] at hσ

theorem signed_eval_ne_zero_of_factor_cases {P Q : ℤ[X]} (hp : P.Monic)
    (hpi : Irreducible (P.map (algebraMap ℤ ℚ))) (hc : NoCircleRoot P)
    {η : ℤ} (hη : η = 1 ∨ η = -1) {m : ℕ} (hm : 0 < m) {R : ℝ}
    (hr : ∀ a ∈ rts P, ‖a‖ ^ m ≤ R)
    (hcases : ∀ β : ℂ, aeval β Q = 0 →
      ∃ f : ℚ[X], f.Monic ∧ Irreducible f ∧ aeval β f = 0 ∧
        (f.natDegree * m < P.natDegree ∨
          ∃ b : ℂ, aeval b f = 0 ∧ (R < ‖b‖ ∨ ‖b‖ = 1))) :
    ∀ a ∈ rts P, aeval ((η : ℂ) * a ^ m) Q ≠ 0 := by
  intro a ha hQ
  obtain ⟨f, hfm, hfi, hfa, hcase⟩ := hcases _ hQ
  have haP : aeval a (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]
    exact (mem_aroots.mp ha).2
  have hηQ : (η : ℚ) ≠ 0 := by
    rcases hη with rfl | rfl <;> norm_num
  have hfa' : aeval ((algebraMap ℚ ℂ (η : ℚ)) * a ^ m) f = 0 := by
    simpa [map_intCast] using hfa
  rcases hcase with hsmall | ⟨b, hb, hbad⟩
  · have h := degree_le_mul_of_signed_root hpi hfm.ne_zero hηQ hm haP hfa'
    rw [hp.natDegree_map] at h
    exact (not_lt_of_ge h) hsmall
  · obtain ⟨a', ha'P, ha'b⟩ := signed_conjugate_lifts
      (hp.map (algebraMap ℤ ℚ)) hfm hfi (η : ℚ) m haP hfa' hb
    rw [aeval_map_algebraMap] at ha'P
    have ha' : a' ∈ rts P := mem_aroots.mpr ⟨hp.ne_zero, ha'P⟩
    have hb_norm : ‖b‖ = ‖a'‖ ^ m := by
      rw [← ha'b, map_intCast]
      rcases hη with rfl | rfl <;> simp [norm_pow]
    rcases hbad with hlarge | hone
    · rw [hb_norm] at hlarge
      exact (not_lt_of_ge (hr a' ha')) hlarge
    · exact hc a' ha' ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
        (hb_norm.symm.trans hone))

end AnalyticTools.Trace
