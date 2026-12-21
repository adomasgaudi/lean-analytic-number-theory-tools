import AnalyticTools.MahlerMeasure.Splitting
import Mathlib.Algebra.Polynomial.Lifts

namespace AnalyticTools

open Polynomial

noncomputable section

def rootPoly (s : Multiset ℂ) : ℂ[X] := (s.map fun ρ => X - C ρ).prod

open Classical in

def realRootPoly (s : Multiset ℂ) : ℝ[X] :=
  if h : ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) = rootPoly s ∧ q.Monic then h.choose else 0

theorem realRootPoly_spec {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) :
    (realRootPoly s).map (algebraMap ℝ ℂ) = rootPoly s ∧ (realRootPoly s).Monic := by
  have h : ∃ q : ℝ[X], q.map (algebraMap ℝ ℂ) = rootPoly s ∧ q.Monic := by
    refine (lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr fun n => ?_)
      (monic_multiset_prod_of_monic _ _ fun ρ _ => monic_X_sub_C ρ)).imp fun q h => ⟨h.1, h.2.2⟩
    have hc := congrArg (fun p => p.coeff n) (show (rootPoly s).map (starRingEnd ℂ) = rootPoly s by
      conv_rhs => rw [← hs]
      simp [rootPoly, Polynomial.map_multiset_prod, Multiset.map_map])
    obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp (by simpa using hc)
    exact ⟨r, hr.symm⟩
  rw [realRootPoly, dif_pos h]
  exact h.choose_spec

theorem map_realRootPoly {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) :
    (realRootPoly s).map (algebraMap ℝ ℂ) = rootPoly s := (realRootPoly_spec hs).1

theorem realRootPoly_monic {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) :
    (realRootPoly s).Monic := (realRootPoly_spec hs).2

theorem natDegree_realRootPoly {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) :
    (realRootPoly s).natDegree = Multiset.card s := by
  rw [← natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, map_realRootPoly hs, rootPoly,
    natDegree_multiset_prod_X_sub_C_eq_card]

theorem abs_coeff_zero_realRootPoly {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) :
    |(realRootPoly s).coeff 0| = (s.map fun ρ => ‖ρ‖).prod := by
  have h : ‖((realRootPoly s).map (algebraMap ℝ ℂ)).coeff 0‖ = ‖(rootPoly s).coeff 0‖ := by
    rw [map_realRootPoly hs]
  rw [coeff_map, coeff_zero_eq_eval_zero (rootPoly s), rootPoly, eval_multiset_prod,
      Multiset.norm_prod,
    Multiset.map_map, Multiset.map_map] at h
  simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at h
  rw [h]
  exact congrArg _ (Multiset.map_congr rfl fun ρ _ => by simp)

theorem aeval_realRootPoly_eq_zero {s : Multiset ℂ} (hs : s.map (starRingEnd ℂ) = s) {z : ℂ}
    (hz : aeval z (realRootPoly s) = 0) : z ∈ s := by
  rw [aeval_def, ← eval_map, map_realRootPoly hs, rootPoly, eval_multiset_prod] at hz
  obtain ⟨w, hw, hw0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hw
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hw0
  rwa [hw0]

abbrev reflectedOutsideRoots (P : ℤ[X]) : Multiset ℂ := (outsideRoots P).map (·⁻¹)

def insidePoly (P : ℤ[X]) : ℝ[X] := realRootPoly (insideRoots P)

def reflectedOutsidePoly (P : ℤ[X]) : ℝ[X] := realRootPoly (reflectedOutsideRoots P)

theorem insideRoots_conj (P : ℤ[X]) : (insideRoots P).map (starRingEnd ℂ) = insideRoots P :=
  filter_norm_conj P (· < 1)

theorem reflectedOutsideRoots_conj (P : ℤ[X]) :
    (reflectedOutsideRoots P).map (starRingEnd ℂ) = reflectedOutsideRoots P := by
  have h : (outsideRoots P).map (starRingEnd ℂ) = outsideRoots P := filter_norm_conj P (1 < ·)
  show ((outsideRoots P).map (·⁻¹)).map (starRingEnd ℂ) = (outsideRoots P).map (·⁻¹)
  conv_rhs => rw [← h]
  simp [Multiset.map_map, Function.comp_def, map_inv₀]

theorem insidePoly_monic (P : ℤ[X]) : (insidePoly P).Monic := realRootPoly_monic
    (insideRoots_conj P)

theorem reflectedOutsidePoly_monic (P : ℤ[X]) : (reflectedOutsidePoly P).Monic :=
  realRootPoly_monic (reflectedOutsideRoots_conj P)

theorem natDegree_insidePoly (P : ℤ[X]) : (insidePoly P).natDegree = kIn P :=
  natDegree_realRootPoly (insideRoots_conj P)

theorem natDegree_reflectedOutsidePoly {P : ℤ[X]} (hm : P.Monic) (hc : NoCircleRoot P) :
    (reflectedOutsidePoly P).natDegree = P.natDegree - kIn P := by
  rw [reflectedOutsidePoly, natDegree_realRootPoly (reflectedOutsideRoots_conj P),
      Multiset.card_map,
    card_outsideRoots hm hc]

theorem rootsInDisc_insidePoly (P : ℤ[X]) : RootsInDisc (insidePoly P) := fun _ hz =>
  (Multiset.mem_filter.mp (aeval_realRootPoly_eq_zero (insideRoots_conj P) hz)).2

theorem rootsInDisc_reflectedOutsidePoly (P : ℤ[X]) : RootsInDisc (reflectedOutsidePoly P) :=
  fun z hz => by
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp (aeval_realRootPoly_eq_zero
      (reflectedOutsideRoots_conj P) hz)
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (Multiset.mem_filter.mp hβ).2

theorem abs_coeff_zero_insidePoly {P : ℤ[X]} (hP : CircleFreeUnit P) : |(insidePoly P).coeff 0|
    = Real.exp (-logMahler P) := by
  rw [insidePoly, abs_coeff_zero_realRootPoly (insideRoots_conj P),
    prod_norm_insideRoots hP.monic hP.unit hP.noCircle]

theorem abs_coeff_zero_reflectedOutsidePoly (P : ℤ[X]) :
    |(reflectedOutsidePoly P).coeff 0| = Real.exp (-logMahler P) := by
  rw [reflectedOutsidePoly, abs_coeff_zero_realRootPoly (reflectedOutsideRoots_conj P),
    exp_neg_logMahler, Multiset.map_map]
  simp [Function.comp_def, norm_inv]

theorem coeff_zero_insidePoly_ne_zero {P : ℤ[X]} (hP : CircleFreeUnit P) :
    (insidePoly P).coeff 0 ≠ 0 := fun h =>
  (Real.exp_pos _).ne' (by rw [← abs_coeff_zero_insidePoly hP, h, abs_zero])

theorem coeff_zero_reflectedOutsidePoly_ne_zero (P : ℤ[X]) :
    (reflectedOutsidePoly P).coeff 0 ≠ 0 := fun h =>
  (Real.exp_pos _).ne' (by rw [← abs_coeff_zero_reflectedOutsidePoly P, h, abs_zero])

end

end AnalyticTools
