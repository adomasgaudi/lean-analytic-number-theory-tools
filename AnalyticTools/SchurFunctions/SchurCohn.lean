import AnalyticTools.SchurFunctions.ComplexEval
import Mathlib.LinearAlgebra.Complex.Module

namespace AnalyticTools

open Polynomial Complex

def RootsInDisc (u : ℝ[X]) : Prop := ∀ z : ℂ, aeval z u = 0 → ‖z‖ < 1

theorem norm_one_sub_conj_mul_le (z a : ℂ) (hz : 1 ≤ ‖z‖) (ha : ‖a‖ ≤ 1) :
    ‖1 - (starRingEnd ℂ) z * a‖ ≤ ‖z - a‖ := by
  have h : ‖z - a‖ ^ 2 - ‖1 - (starRingEnd ℂ) z * a‖ ^ 2 = (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have := mul_nonneg (by nlinarith : 0 ≤ ‖z‖ ^ 2 - 1) (by nlinarith [norm_nonneg a] : 0 ≤ 1 - ‖a‖ ^
      2)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

theorem RootsInDisc.ne_zero {u : ℝ[X]} (hu : RootsInDisc u) : u ≠ 0 := fun h => by
  have := hu 2 (by simp [h])
  norm_num at this

theorem RootsInDisc.norm_lt {u : ℝ[X]} (hu : RootsInDisc u) {a : ℂ}
    (ha : a ∈ (u.map (algebraMap ℝ ℂ)).roots) : ‖a‖ < 1 :=
  hu a (by simpa [aeval_def, eval_map] using (mem_roots'.mp ha).2)

theorem aeval_eq_lead_mul_prod (u : ℝ[X]) (z : ℂ) :
    aeval z u = (u.leadingCoeff : ℂ) * ((u.map (algebraMap ℝ ℂ)).roots.map (fun a => z - a)).prod
        := by
  rw [aeval_def, ← eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots,
    leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective, Complex.coe_algebraMap]

theorem norm_reverse_le {u : ℝ[X]} (hu : RootsInDisc u) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖aeval z u.reverse‖ ≤ ‖aeval z u‖ := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  set R := (u.map (algebraMap ℝ ℂ)).roots
  have hdeg : u.natDegree = Multiset.card R := by
    rw [IsAlgClosed.card_roots_eq_natDegree,
        natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]

  have hrev : ‖aeval z u.reverse‖ =
      ‖(u.leadingCoeff : ℂ)‖ * (R.map fun a => ‖z‖ * ‖(starRingEnd ℂ) z⁻¹ - a‖).prod := by
    rw [aeval_reverse_eq_pow_mul_aeval_inv u hz0, norm_mul, norm_pow, ← norm_conj (aeval z⁻¹ u),
      ← aeval_conj, aeval_eq_lead_mul_prod, norm_mul, Multiset.norm_prod, Multiset.map_map,
      mul_left_comm, hdeg, ← Multiset.prod_replicate, ← Multiset.map_const',
          ← Multiset.prod_map_mul]
    rfl
  have hfwd : ‖aeval z u‖ = ‖(u.leadingCoeff : ℂ)‖ * (R.map fun a => ‖z - a‖).prod := by
    rw [aeval_eq_lead_mul_prod, norm_mul, Multiset.norm_prod, Multiset.map_map]
    rfl

  have hfactor (a : ℂ) (ha : a ∈ R) : ‖z‖ * ‖(starRingEnd ℂ) z⁻¹ - a‖ ≤ ‖z - a‖ := by
    rw [← norm_conj z, ← norm_mul, mul_sub, ← map_mul, mul_inv_cancel₀ hz0, map_one]
    exact norm_one_sub_conj_mul_le z a hz (hu.norm_lt ha).le
  rw [hrev, hfwd]
  exact mul_le_mul_of_nonneg_left
    (Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) hfactor) (norm_nonneg _)

noncomputable def schurCohnParam (u : ℝ[X]) : ℝ := u.coeff 0 / u.leadingCoeff

noncomputable def schurCohnStep (u : ℝ[X]) : ℝ[X] := divX (u - C (schurCohnParam u) * u.reverse)

theorem abs_schurCohnParam_lt {u : ℝ[X]} (hu : RootsInDisc u) (hn : 1 ≤ u.natDegree) :
    |schurCohnParam u| < 1 := by
  obtain ⟨a, ha⟩ : ∃ a, a ∈ (u.map (algebraMap ℝ ℂ)).roots := Multiset.card_pos_iff_exists_mem.mp
    (by rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]; omega)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
  have h := congrArg norm (aeval_eq_lead_mul_prod u 0)
  rw [← coeff_zero_eq_aeval_zero', hs, Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_mul,
    Multiset.norm_prod, Multiset.map_map] at h
  have hp : (s.map (norm ∘ fun b => 0 - b)).prod ≤ 1 :=
    (Multiset.prod_map_le_prod_map₀ _ (fun _ => 1) (fun _ _ => norm_nonneg _) fun b hb => by
      simpa using (hu.norm_lt (hs ▸ Multiset.mem_cons_of_mem hb)).le).trans_eq (by simp)
  have hl : 0 < |u.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hu.ne_zero)
  simp only [Complex.coe_algebraMap, norm_real, Real.norm_eq_abs] at h
  rw [schurCohnParam, abs_div, div_lt_one hl, h]
  exact mul_lt_of_lt_one_right hl (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
    (by simpa using hu.norm_lt ha) hp)

theorem X_mul_schurCohnStep (u : ℝ[X]) (hu : u ≠ 0) :
    X * schurCohnStep u = u - C (schurCohnParam u) * u.reverse := by
  have h := X_mul_divX_add (u - C (schurCohnParam u) * u.reverse)
  rwa [coeff_sub, coeff_C_mul, coeff_zero_reverse, schurCohnParam,
    div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hu), sub_self, C_0, add_zero] at h

theorem natDegree_schurCohnStep {u : ℝ[X]} (hu : RootsInDisc u) (hn : 1 ≤ u.natDegree) :
    (schurCohnStep u).natDegree = u.natDegree - 1 := by
  have hl := leadingCoeff_ne_zero.mpr hu.ne_zero
  have hγ := (sq_lt_one_iff_abs_lt_one _).mpr (abs_schurCohnParam_lt hu hn)
  rw [schurCohnStep, natDegree_divX_eq_natDegree_tsub_one, natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le _ _).trans (max_le le_rfl ((natDegree_C_mul_le _ _).trans
        (reverse_natDegree_le u))))]
  rw [coeff_sub, coeff_C_mul, coeff_reverse, revAt_le le_rfl, Nat.sub_self,
    ← leadingCoeff, show u.leadingCoeff - schurCohnParam u * u.coeff 0 =
      u.leadingCoeff * (1 - schurCohnParam u ^ 2) by rw [schurCohnParam]; field_simp]
  exact mul_ne_zero hl (by linarith)

theorem rootsInDisc_schurCohnStep {u : ℝ[X]} (hu : RootsInDisc u) (hn : 1 ≤ u.natDegree) :
    RootsInDisc (schurCohnStep u) := fun z hz => by
  by_contra! hge
  have hX := congrArg (aeval z) (X_mul_schurCohnStep u hu.ne_zero)
  rw [map_mul, hz, mul_zero, map_sub, map_mul, aeval_C, eq_comm, sub_eq_zero] at hX
  have h1 : ‖aeval z u‖ = |schurCohnParam u| * ‖aeval z u.reverse‖ := by rw [hX, norm_mul]; simp
  have h2 := norm_reverse_le hu z hge
  have h3 := abs_schurCohnParam_lt hu hn
  have h4 : ‖aeval z u‖ = 0 := by nlinarith [norm_nonneg (aeval z u), abs_nonneg (schurCohnParam u)]
  linarith [hu z (norm_eq_zero.mp h4)]

theorem reverse_schurCohnStep {u : ℝ[X]} (hu : RootsInDisc u) (hn : 1 ≤ u.natDegree) :
    (schurCohnStep u).reverse = u.reverse - C (schurCohnParam u) * u := by
  have hd := natDegree_schurCohnStep hu hn
  have hm := reflect_mul X (schurCohnStep u) natDegree_X_le hd.le
  rw [reflect_one_X, one_mul, show 1 + (u.natDegree - 1) = u.natDegree by omega,
    X_mul_schurCohnStep u hu.ne_zero, reflect_sub, reflect_C_mul] at hm
  rw [Polynomial.reverse, hd, ← hm, Polynomial.reverse, reflect_reflect]

end AnalyticTools
