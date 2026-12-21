import AnalyticTools.MahlerMeasure.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace AnalyticTools

open Polynomial

noncomputable section

def NoCircleRoot (P : ℤ[X]) : Prop := ∀ β ∈ rts P, ‖β‖ ≠ 1

structure CircleFreeUnit (P : ℤ[X]) : Prop where
  monic : P.Monic
  unit : IsUnit (P.coeff 0)
  noCircle : NoCircleRoot P

theorem card_rts {P : ℤ[X]} (hm : P.Monic) : Multiset.card (rts P) = P.natDegree := by
  rw [rts, aroots_def, IsAlgClosed.card_roots_eq_natDegree, hm.natDegree_map]

theorem map_complex_eq_prod {P : ℤ[X]} (hm : P.Monic) :
    P.map (algebraMap ℤ ℂ) = ((rts P).map (fun β => X - C β)).prod :=
  (IsAlgClosed.splits _).eq_prod_roots_of_monic (hm.map _)

theorem Admissible.natDegree_pos {P : ℤ[X]} (hP : Admissible P) : 0 < P.natDegree :=
  Nat.pos_of_ne_zero fun h => not_irreducible_one (hP.monic.natDegree_eq_zero.mp h ▸ hP.irred)

theorem root_ne_zero {P : ℤ[X]} (h0 : P.coeff 0 ≠ 0) {β : ℂ} (hβ : β ∈ rts P) : β ≠ 0 := by
  rintro rfl
  have hr := (mem_aroots.mp hβ).2
  rw [aeval_def, eval₂_at_zero] at hr
  exact h0 (by exact_mod_cast (show (P.coeff 0 : ℂ) = 0 by simpa using hr))

theorem abs_coeff_zero_eq_prod {P : ℤ[X]} (hm : P.Monic) :
    |(P.coeff 0 : ℝ)| = ((rts P).map (fun β => ‖β‖)).prod := by
  have h := congrArg norm ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (hm.map
      (algebraMap ℤ ℂ)))
  rw [rts, aroots_def, ← Multiset.norm_prod]
  simpa using h

theorem abs_coeff_zero_eq_one {P : ℤ[X]} (hu : IsUnit (P.coeff 0)) : |(P.coeff 0 : ℝ)| = 1 := by
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]

theorem norm_le_house {P : ℤ[X]} {β : ℂ} (hβ : β ∈ rts P) : ‖β‖ ≤ house P :=
  le_csSup ((Multiset.finite_toSet (rts P)).image _).bddAbove ⟨β, hβ, rfl⟩

theorem house_le {P : ℤ[X]} {r : ℝ} (hr : 0 ≤ r) (h : ∀ β ∈ rts P, ‖β‖ ≤ r) : house P ≤ r :=
  Real.sSup_le (by rintro _ ⟨β, hβ, rfl⟩; exact h β hβ) hr

theorem exists_root_norm_eq_house {P : ℤ[X]} (hP : Admissible P) :
    ∃ β₀ ∈ rts P, ‖β₀‖ = house P := by
  obtain ⟨β₀, hβ₀, hmax⟩ := Multiset.exists_max_image (fun β : ℂ => ‖β‖) (s := rts P)
    (Multiset.card_pos.mp (by rw [card_rts hP.monic]; exact hP.natDegree_pos))
  exact ⟨β₀, hβ₀, le_antisymm (norm_le_house hβ₀) (house_le (norm_nonneg _) hmax)⟩

theorem house_pos {P : ℤ[X]} (hP : Admissible P) : 0 < house P := by
  obtain ⟨β₀, hβ₀, h⟩ := exists_root_norm_eq_house hP
  exact h ▸ norm_pos_iff.mpr (root_ne_zero hP.coeff0 hβ₀)

theorem exists_root_pow_ge_iff {t : ℝ} {P : ℤ[X]} (hP : Admissible P) :
    (∃ β ∈ rts P, t ≤ ‖β‖ ^ P.natDegree) ↔ t ≤ house P ^ P.natDegree := by
  obtain ⟨β₀, hβ₀, heq⟩ := exists_root_norm_eq_house hP
  exact ⟨fun ⟨β, hβ, h⟩ => h.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_house hβ) _),
    fun h => ⟨β₀, hβ₀, heq ▸ h⟩⟩

theorem one_le_house {P : ℤ[X]} (hP : Admissible P) : 1 ≤ house P := by
  refine (one_le_pow_iff_of_nonneg (house_pos hP).le hP.natDegree_pos.ne').mp ?_
  calc (1 : ℝ) ≤ |(P.coeff 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hP.coeff0
    _ = ((rts P).map (fun β => ‖β‖)).prod := abs_coeff_zero_eq_prod hP.monic
    _ ≤ ((rts P).map (fun _ => house P)).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun _ => norm_le_house
    _ = _ := by simp [Multiset.map_const', card_rts hP.monic]

theorem rts_conj {P : ℤ[X]} : (rts P).map (starRingEnd ℂ) = rts P := by
  have h := roots_map_of_injective_of_card_eq_natDegree (f := starRingEnd ℂ) (RingHom.injective _)
    (IsAlgClosed.card_roots_eq_natDegree (p := P.map (algebraMap ℤ ℂ)))
  rwa [Polynomial.map_map, show (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ from
    RingHom.ext_int _ _] at h

theorem filter_norm_conj (P : ℤ[X]) (p : ℝ → Prop) [DecidablePred p] :
    ((rts P).filter (fun β => p ‖β‖)).map (starRingEnd ℂ) = (rts P).filter (fun β => p ‖β‖) := by
  conv_rhs => rw [← rts_conj]
  rw [Multiset.filter_map]
  simp [Function.comp_def]

theorem rts_eq_inside_add_outside {P : ℤ[X]} (hc : NoCircleRoot P) :
    rts P = insideRoots P + outsideRoots P := by
  conv_lhs => rw [← Multiset.filter_add_not (fun β : ℂ => ‖β‖ < 1) (rts P)]
  congr 1
  exact Multiset.filter_congr fun β hβ =>
    ⟨fun h => lt_of_le_of_ne (not_lt.mp h) (hc β hβ).symm, fun h => not_lt.mpr h.le⟩

theorem card_outsideRoots {P : ℤ[X]} (hm : P.Monic) (hc : NoCircleRoot P) :
    Multiset.card (outsideRoots P) = P.natDegree - kIn P := by
  have h := congrArg Multiset.card (rts_eq_inside_add_outside hc)
  rw [Multiset.card_add, card_rts hm] at h
  rw [kIn]
  omega

theorem kIn_le {P : ℤ[X]} (hm : P.Monic) : kIn P ≤ P.natDegree :=
  card_rts hm ▸ Multiset.card_le_card (Multiset.filter_le _ _)

theorem exp_neg_logMahler (P : ℤ[X]) :
    Real.exp (-logMahler P) = ((outsideRoots P).map (fun β => ‖β‖⁻¹)).prod := by
  rw [logMahler, ← Multiset.sum_map_neg, Real.exp_multiset_sum, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun β hβ => by
    simp [Real.exp_neg, Real.exp_log (one_pos.trans (Multiset.mem_filter.mp hβ).2)]

theorem prod_norm_insideRoots {P : ℤ[X]} (hm : P.Monic) (hu : IsUnit (P.coeff 0))
    (hc : NoCircleRoot P) :
    ((insideRoots P).map (fun β => ‖β‖)).prod = Real.exp (-logMahler P) := by
  have h1 := abs_coeff_zero_eq_prod hm
  rw [abs_coeff_zero_eq_one hu, rts_eq_inside_add_outside hc, Multiset.map_add,
    Multiset.prod_add] at h1
  rw [exp_neg_logMahler, Multiset.prod_map_inv]
  exact eq_inv_of_mul_eq_one_left h1.symm

theorem logMahler_le_mul_log_house {P : ℤ[X]} (hP : Admissible P) :
    logMahler P ≤ ((P.natDegree : ℝ) - kIn P) * Real.log (house P) := by
  have h1 : Multiset.card (outsideRoots P) ≤ Multiset.card ((rts P).filter fun β => ¬ ‖β‖ < 1) :=
    Multiset.card_le_card (Multiset.monotone_filter_right _ fun _ h => not_lt.mpr (le_of_lt h))
  have h2 : kIn P + Multiset.card ((rts P).filter fun β => ¬ ‖β‖ < 1) = P.natDegree := by
    rw [kIn, ← Multiset.card_add, Multiset.filter_add_not, card_rts hP.monic]
  have hs := Multiset.sum_le_card_nsmul ((outsideRoots P).map fun β => Real.log ‖β‖)
    (Real.log (house P)) (Multiset.forall_mem_map_iff.mpr fun β hβ => Real.log_le_log
      (one_pos.trans (Multiset.mem_filter.mp hβ).2) (norm_le_house (Multiset.mem_of_mem_filter hβ)))
  rw [Multiset.card_map, nsmul_eq_mul] at hs
  have hc : (Multiset.card (outsideRoots P) : ℝ) ≤ P.natDegree - kIn P := by
    rw [le_sub_iff_add_le]; exact_mod_cast (show _ ≤ P.natDegree by omega)
  exact hs.trans (mul_le_mul_of_nonneg_right hc (Real.log_nonneg (one_le_house hP)))

end

end AnalyticTools
