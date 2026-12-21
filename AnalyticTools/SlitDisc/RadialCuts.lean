import AnalyticTools.SlitDisc.PairCut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Radial slits from finitely many tips, and the capacity and harmonic measure of a single slit. -/

namespace AnalyticTools

open scoped ComplexConjugate
noncomputable section

/-- Finitely many points outside the closed unit disc, closed under conjugation: the tips of radial slits. -/
structure SlitTips where
  tips : Multiset ℂ
  norm_tip : ∀ {z : ℂ}, z ∈ tips → 1 < ‖z‖
  conj_tips : tips.map (starRingEnd ℂ) = tips

variable {P : SlitTips}

def radial (w : ℂ) : Set ℂ :=
  (fun t : ℝ => (t : ℂ) * w) '' Set.Icc (‖w‖ ^ 2)⁻¹ 1

def radialCuts (P : SlitTips) : Set ℂ := ⋃ w ∈ P.tips, radial w

theorem radialCuts_compact (P : SlitTips) : IsCompact (radialCuts P) := by
  apply (Multiset.finite_toSet (P.tips)).isCompact_biUnion (f := radial)
  intro w _
  exact isCompact_Icc.image (by fun_prop)

theorem radialCuts_zero (P : SlitTips) : 0 ∉ radialCuts P := by
  intro h
  obtain ⟨w, hw, t, ht, he⟩ := Set.mem_iUnion₂.mp h
  have hp := zero_lt_one.trans (P.norm_tip hw)
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht'.ne') (norm_pos_iff.mp hp) he

theorem radialCuts_conj {z : ℂ} (hz : z ∈ radialCuts P) : conj z ∈ radialCuts P := by
  obtain ⟨w, hw, t, ht, rfl⟩ := Set.mem_iUnion₂.mp hz
  have hc : conj w ∈ P.tips := by
    rw [← P.conj_tips]
    exact Multiset.mem_map.mpr ⟨w, hw, rfl⟩
  exact Set.mem_iUnion₂.mpr ⟨_, hc, t, by simpa using ht, by simp⟩

private theorem inv_eq_scaled {w : ℂ} (hw : 1 < ‖w‖) :
    w⁻¹ = (((‖w‖ ^ 2)⁻¹ : ℝ) : ℂ) * conj w := by
  have hp := zero_lt_one.trans hw
  have hn := norm_pos_iff.mp hp
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn, mul_left_comm, Complex.mul_conj', Complex.ofReal_inv]
  push_cast
  exact (inv_mul_cancel₀ (by exact_mod_cast (pow_ne_zero 2 hp.ne') : (‖w‖ : ℂ) ^ 2 ≠ 0)).symm

theorem radialCuts_inv {z : ℂ} (hz : z ∈ radialCuts P) : z⁻¹ ∈ radialCuts P := by
  obtain ⟨w, hw, t, ht, rfl⟩ := Set.mem_iUnion₂.mp hz
  have hc : conj w ∈ P.tips := by
    rw [← P.conj_tips]
    exact Multiset.mem_map.mpr ⟨w, hw, rfl⟩
  have hp := zero_lt_one.trans (P.norm_tip hw)
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  refine Set.mem_iUnion₂.mpr ⟨_, hc, (‖w‖ ^ 2)⁻¹ / t, ?_, ?_⟩
  · rw [Complex.norm_conj]
    exact ⟨(le_div_iff₀ ht').mpr (mul_le_of_le_one_right (by positivity) ht.2),
      (div_le_one ht').mpr ht.1⟩
  · dsimp only
    rw [mul_inv, inv_eq_scaled (P.norm_tip hw), Complex.ofReal_div, div_eq_mul_inv]
    ac_rfl

private theorem scaled_pairCut {w : ℂ} (hw : w ≠ 0) {r : ℝ} (hr : r ≤ 1) :
    pairCut w ((r : ℂ) * w) 1 =
      (fun t : ℝ => (t : ℂ) * w) '' Set.Icc r 1 := by
  ext z
  constructor
  · rintro (rfl | h)
    · exact ⟨r, ⟨le_rfl, hr⟩, rfl⟩
    by_cases hz : z = (r : ℂ) * w
    · exact ⟨r, ⟨le_rfl, hr⟩, hz.symm⟩
    rw [one_mul, Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
    let q := (z - w) / (z - (r : ℂ) * w)
    have hq : q.re ≤ 0 := h.1
    have eq : (q.re : ℂ) = q := by
      apply Complex.ext
      · simp
      · exact h.2.symm
    have hd : 0 < 1 - q.re := by linarith
    refine ⟨(1 - q.re * r) / (1 - q.re), ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · push_cast
      have hn : (1 - (q.re : ℂ)) ≠ 0 := by exact_mod_cast hd.ne'
      have ee : (q.re : ℂ) * (z - (r : ℂ) * w) = z - w := by
        rw [eq]
        exact div_mul_cancel₀ _ (sub_ne_zero.mpr hz)
      field_simp
      linear_combination ee
  · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
    right
    rw [one_mul, ← sub_mul, show (t : ℂ) * w - w = ((t : ℂ) - 1) * w by ring,
      mul_div_mul_right _ _ hw]
    have hn : (t - 1) / (t - r) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht') (sub_nonneg.mpr ht)
    simpa only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one] using
      (show (((t - 1) / (t - r) : ℝ) : ℂ) ∉ Complex.slitPlane by
        rw [Complex.ofReal_mem_slitPlane]; exact not_lt.mpr hn)

theorem pairCut_radial {w : ℂ} (h : 1 < ‖w‖) : pairCut w (conj w)⁻¹ 1 = radial w := by
  have he := inv_eq_scaled (w := conj w) (by simpa using h)
  rw [Complex.norm_conj, starRingEnd_self_apply] at he
  rw [he]
  exact scaled_pairCut (norm_pos_iff.mp (one_pos.trans h)) (inv_le_one_of_one_le₀ (one_le_pow₀ h.le))

open Real

def singleCapacity (z : ℂ) : ℝ := cosh (log ‖z‖ / 2) ^ 2

def singleMeasure (z : ℂ) : ℝ := 2 * arctan (sinh (log ‖z‖ / 2)) / π

theorem singleCapacity_eq {z : ℂ} (hz : z ≠ 0) :
    singleCapacity z = (1 + ‖z‖) ^ 2 / (4 * ‖z‖) := by
  have hp := norm_pos_iff.mpr hz
  have he : exp (log ‖z‖ / 2) ^ 2 = ‖z‖ := by
    rw [sq, ← exp_add, add_halves, exp_log hp]
  unfold singleCapacity
  rw [cosh_eq, exp_neg]
  generalize exp (log ‖z‖ / 2) = u at *
  have hu : u ≠ 0 := by intro h; rw [h] at he; nlinarith
  rw [← he]
  field_simp
  ring

theorem arctan_sinh_le {x : ℝ} (hx : 0 ≤ x) : arctan (sinh x) ≤ x := by
  have hm : Monotone (fun u : ℝ => u - arctan (sinh u)) := by
    apply monotone_of_hasDerivAt_nonneg
      (f' := fun u => 1 - 1 / (1 + sinh u ^ 2) * cosh u)
    · intro u
      exact (hasDerivAt_id' u).sub ((hasDerivAt_arctan _).comp u (hasDerivAt_sinh u))
    intro u
    change (0 : ℝ) ≤ 1 - 1 / (1 + sinh u ^ 2) * cosh u
    rw [sub_nonneg, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [cosh_sq' u, cosh_pos u, sq_nonneg (sinh u), sq_nonneg (cosh u - 1)]
  simpa [sub_nonneg] using hm hx

theorem singleMeasure_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    singleMeasure z ≤ log ‖z‖ / π := by
  apply div_le_div_of_nonneg_right _ pi_pos.le
  linarith [arctan_sinh_le (div_nonneg (log_nonneg hz) (by norm_num : (0 : ℝ) ≤ 2))]

theorem singleCapacity_le (z : ℂ) :
    singleCapacity z ≤ exp ((log ‖z‖ / 2) ^ 2) := by
  calc singleCapacity z ≤ exp ((log ‖z‖ / 2) ^ 2 / 2) ^ 2 :=
          pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
    _ = _ := by rw [sq (exp _), ← exp_add, add_halves]

theorem singleMeasure_nonneg {z : ℂ} (hz : 1 ≤ ‖z‖) : 0 ≤ singleMeasure z := by
  have h := arctan_nonneg.mpr (sinh_nonneg_iff.mpr
    (div_nonneg (log_nonneg hz) (by norm_num : (0 : ℝ) ≤ 2)))
  unfold singleMeasure
  positivity

end

end AnalyticTools
