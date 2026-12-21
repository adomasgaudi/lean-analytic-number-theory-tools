import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

theorem monotoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ interior s, 0 ≤ f' x) : MonotoneOn f s :=
  monotoneOn_of_deriv_nonneg hs (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => (hd x (interior_subset hx)).deriv ▸ h x hx

theorem antitoneOn_of_hasDerivAt {f f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt f (f' x) x) (h : ∀ x ∈ interior s, f' x ≤ 0) : AntitoneOn f s :=
  antitoneOn_of_deriv_nonpos hs (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx => (hd x (interior_subset hx)).deriv ▸ h x hx

theorem cube_le_mul_cosh_sub_sinh {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 / 3 ≤ x * Real.cosh x - Real.sinh x := by
  have hd (y : ℝ) : HasDerivAt (fun y => y * Real.cosh y - Real.sinh y - y ^ 3 / 3)
      (y * (Real.sinh y - y)) y := by
    convert (((hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)).sub (Real.hasDerivAt_sinh y)).sub
      (((hasDerivAt_id y).pow 3).div_const 3) using 1
    · rfl
    · dsimp [id]
      ring
  have h := monotoneOn_of_hasDerivAt (convex_Ici 0) (fun y _ => hd y) (fun y hy =>
    mul_nonneg (interior_subset hy) (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr
      (interior_subset hy)))) (Set.mem_Ici.mpr le_rfl) hx hx
  simp at h
  linarith

open Set

theorem log_compare {a b K : ℝ} {f f' : ℝ → ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hK : ∀ x ∈ Icc a b, x * f' x ≤ K) :
    f b - f a ≤ K * (Real.log b - Real.log a) := by
  have hg (x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivAt (fun x => K * Real.log x - f x) (K / x - f' x) x := by
    have h := ((Real.hasDerivAt_log (ha.trans_le hx.1).ne').const_mul K).sub (hf x hx)
    rw [div_eq_mul_inv]
    exact h
  have hm := monotoneOn_of_hasDerivAt (convex_Icc a b) hg
    (fun x hx => by
      have hx' := interior_subset hx
      rw [sub_nonneg]
      exact (le_div_iff₀ (ha.trans_le hx'.1)).mpr (by simpa [mul_comm] using hK x hx'))
  have hh := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  linarith

theorem log_relative_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log b - Real.log a ≤ (b - a) / a := by
  rw [← Real.log_div hb.ne' ha.ne']
  have hh := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rwa [sub_div, div_self ha.ne']

theorem log_ratio_antitone : AntitoneOn
    (fun t : ℝ => Real.log (1 + t) / (-Real.log (1 - t))) (Ioo 0 1) := by
  intro s hs t ht hst
  let r := (1 - s) / (1 + s)
  let f := fun x : ℝ => Real.log (1 + x) + r * Real.log (1 - x)
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt f ((2 * (s - x)) / ((1 + s) * (1 + x) * (1 - x))) x := by
    have hxp : 0 < 1 + x := by linarith [hx.1]
    have hxm : 0 < 1 - x := by linarith [hx.2, ht.2]
    have h := (((hasDerivAt_id x).const_add 1).log hxp.ne').add
      ((((hasDerivAt_id x).const_sub 1).log hxm.ne').const_mul r)
    convert h using 1
    · rfl
    · simp only [r, id_eq]
      have hs' : 0 < 1 + s := by linarith [hs.1]
      field_simp [hxp.ne', hxm.ne', hs'.ne']
      <;> ring
  have hd0 (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < (1 + s) * (1 + x) * (1 - x) := by
    exact mul_pos (mul_pos (by linarith [hs.1]) (by linarith [hx.1])) (by linarith [hx.2, ht.2])
  have hmon : MonotoneOn f (Icc 0 s) := by
    have hh (x : ℝ) (hx : x ∈ Icc 0 s) := hd x ⟨hx.1, hx.2.trans hst⟩
    refine monotoneOn_of_hasDerivAt (convex_Icc _ _) hh fun x hx => ?_
    have hx' := interior_subset hx
    exact div_nonneg (by linarith [hx'.2]) (hd0 x ⟨hx'.1, hx'.2.trans hst⟩).le
  have hanti : AntitoneOn f (Icc s t) := by
    have hh (x : ℝ) (hx : x ∈ Icc s t) := hd x ⟨hs.1.le.trans hx.1, hx.2⟩
    refine antitoneOn_of_hasDerivAt (convex_Icc _ _) hh fun x hx => ?_
    have hx' := interior_subset hx
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hx'.1]) (hd0 x ⟨hs.1.le.trans hx'.1, hx'.2⟩).le
  have hfs : 0 ≤ f s := by
    simpa [f] using hmon (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le) hs.1.le
  have hft := hanti (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst
  have hs0 : 0 < -Real.log (1 - s) := neg_pos.mpr (Real.log_neg (by linarith [hs.2]) (by linarith [hs.1]))
  have ht0 : 0 < -Real.log (1 - t) := neg_pos.mpr (Real.log_neg (by linarith [ht.2]) (by linarith [ht.1]))
  have hle : -Real.log (1 - s) ≤ -Real.log (1 - t) :=
    neg_le_neg (Real.log_le_log (by linarith [ht.2]) (by linarith))
  apply (div_le_div_iff₀ ht0 hs0).mpr
  have hmul := mul_nonneg hfs (sub_nonneg.mpr hle)
  have hmul' := mul_le_mul_of_nonneg_right hft hs0.le
  dsimp [f] at *
  nlinarith

end
