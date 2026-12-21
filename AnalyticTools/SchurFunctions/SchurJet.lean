import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Basic

namespace AnalyticTools.Disc

open Complex Filter Metric Set
open scoped Topology ComplexConjugate

noncomputable section

private def defect (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

private theorem defect_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ defect z :=
  sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz)

def mob (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

theorem den_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  refine sub_ne_zero.mpr fun h => ?_
  have := congrArg norm h
  rw [norm_one, norm_mul, norm_conj] at this
  nlinarith [norm_nonneg a, norm_nonneg z]

private theorem defect_mob {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    defect (mob a z) = defect a * defect z / ‖1 - conj a * z‖ ^ 2 := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (den_ne ha hz))
  have h : ‖1 - conj a * z‖ ^ 2 = ‖z - a‖ ^ 2 + defect a * defect z := by
    simp only [defect, Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
      one_re, one_im]
    ring
  rw [eq_div_iff hn, defect, mob, norm_div, div_pow, sub_mul, div_mul_cancel₀ _ hn]
  linarith

theorem mob_le_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : ‖mob a z‖ ≤ 1 := by
  have h := defect_mob ha hz ▸
    div_nonneg (mul_nonneg (defect_nonneg ha.le) (defect_nonneg hz)) (sq_nonneg _)
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by unfold defect at h; linarith)

private theorem mob_sub {a x y : ℂ} (hx : 1 - conj a * x ≠ 0) (hy : 1 - conj a * y ≠ 0) :
    mob a x - mob a y = (1 - a * conj a) * (x - y) / ((1 - conj a * x) * (1 - conj a * y)) := by
  rw [mob, mob, div_sub_div _ _ hx hy]
  ring

private theorem norm_mob_sub {a x y : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖mob a x - mob a y‖ = defect a * ‖x - y‖ / (‖1 - conj a * x‖ * ‖1 - conj a * y‖) := by
  have hn : ‖1 - a * conj a‖ = defect a := by
    rw [mul_conj', ← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real,
]
    exact Real.norm_of_nonneg (defect_nonneg ha.le)
  rw [mob_sub (den_ne ha hx) (den_ne ha hy), norm_div, norm_mul, norm_mul, hn]

private def Close (t : ℝ) (x y : ℂ) : Prop :=
  ((1 - t ^ 2) * ‖x - y‖) ^ 2 ≤ (2 * t) ^ 2 * (defect x * defect y)

private theorem close_of_mob {t : ℝ} {a x y : ℂ} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (h : Close t (mob a x) (mob a y)) : Close t x y := by
  have hX := norm_pos_iff.mpr (den_ne ha hx)
  have hY := norm_pos_iff.mpr (den_ne ha hy)
  have hda : 0 < defect a := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ha two_ne_zero)
  unfold Close at h ⊢
  rw [norm_mob_sub ha hx hy, defect_mob ha hx, defect_mob ha hy] at h
  refine le_of_mul_le_mul_left ?_
    (by positivity : 0 < (defect a / (‖1 - conj a * x‖ * ‖1 - conj a * y‖)) ^ 2)
  convert h using 1 <;> field_simp

private theorem close_mul {t : ℝ} {b x y : ℂ} (ht : 0 < t) (ht' : t ≤ 1) (hb : ‖b‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : Close t x y) : Close (‖b‖ * t) (b * x) (b * y) := by
  set r := ‖b‖
  set d := ‖x - y‖
  set p := √(defect x)
  set q := √(defect y)
  have hr : 0 ≤ r := norm_nonneg _
  have hp : p ^ 2 = defect x := Real.sq_sqrt (defect_nonneg hx)
  have hq : q ^ 2 = defect y := Real.sq_sqrt (defect_nonneg hy)
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hs : 0 ≤ 1 - r ^ 2 := sub_nonneg.mpr (pow_le_one₀ hr hb)
  have ht2 : 0 ≤ 1 - t ^ 2 := sub_nonneg.mpr (pow_le_one₀ ht.le ht')
  have hj : (1 - t ^ 2) * d ≤ 2 * t * (p * q) := by
    have e : (2 * t * (p * q)) ^ 2 = (2 * t) ^ 2 * (defect x * defect y) := by rw [← hp, ← hq]; ring
    exact (pow_le_pow_iff_left₀ (mul_nonneg ht2 (norm_nonneg _)) (by positivity)
      two_ne_zero).mp (e ▸ h)
  have hsum : d ^ 2 / 4 + p * q ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2
    unfold defect at hp hq
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (p - q)]
  have hdist : d ≤ 2 * t := by
    by_contra! hlt
    have : p * q < 1 - t ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (by positivity : 0 < d + 2 * t)]
    nlinarith [mul_nonneg ht2 (sub_nonneg.mpr hlt.le), mul_pos (mul_pos two_pos ht) (sub_pos.mpr this)]
  have hD (z : ℂ) : defect (b * z) = 1 - r ^ 2 + r ^ 2 * defect z := by
    simp only [defect, norm_mul, r]; ring
  have hlin : (1 - (r * t) ^ 2) * (r * d) ≤ 2 * (r * t) * (1 - r ^ 2 + r ^ 2 * (p * q)) := by
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hs) hr,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (sq_nonneg r)) hr]
  have hsq : (1 - r ^ 2 + r ^ 2 * (p * q)) ^ 2 ≤ defect (b * x) * defect (b * y) := by
    rw [hD, hD, ← hp, ← hq]
    nlinarith [mul_nonneg (mul_nonneg hs (sq_nonneg r)) (sq_nonneg (p - q))]
  have hrt : r * t ≤ 1 := mul_le_one₀ hb ht.le ht'
  unfold Close
  rw [← mul_sub, norm_mul]
  calc ((1 - (r * t) ^ 2) * (r * d)) ^ 2 ≤ (2 * (r * t) * (1 - r ^ 2 + r ^ 2 * (p * q))) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) hrt))
          (mul_nonneg hr (norm_nonneg _))) hlin 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

def IsSchurFn (f : ℂ → ℂ) : Prop :=
  (∀ z, ‖z‖ < 1 → AnalyticAt ℂ f z) ∧ ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ 1

def Jet (m : ℕ) (f g : ℂ → ℂ) : Prop :=
  ∃ k : ℂ → ℂ, AnalyticAt ℂ k 0 ∧ (fun z => f z - g z) =ᶠ[𝓝 0] fun z => z ^ m * k z

private def schurStep (f : ℂ → ℂ) : ℂ → ℂ := dslope (fun z => mob (f 0) (f z)) 0

private theorem mul_step (f : ℂ → ℂ) (z : ℂ) : z * schurStep f z = mob (f 0) (f z) := by
  simpa [schurStep, mob, smul_eq_mul] using sub_smul_dslope (fun w => mob (f 0) (f w)) 0 z

private theorem zero_mem : ‖(0 : ℂ)‖ < 1 := by simp

private theorem IsSchurFn.step {f : ℂ → ℂ} (hf : IsSchurFn f) (ha : ‖f 0‖ < 1) :
    IsSchurFn (schurStep f) := by
  have hm (z) (hz : ‖z‖ < 1) : AnalyticAt ℂ (fun z => mob (f 0) (f z)) z :=
    ((hf.1 z hz).sub analyticAt_const).div (analyticAt_const.sub (analyticAt_const.mul (hf.1 z hz)))
      (den_ne ha (hf.2 z hz))
  refine ⟨fun z hz => (hm z hz).dslope 0, fun z hz => ?_⟩
  have hmaps : MapsTo (fun w => mob (f 0) (f w)) (ball 0 1) (closedBall (mob (f 0) (f 0)) 1) :=
    fun w hw => by
      simpa [mob, mem_closedBall, dist_eq_norm] using mob_le_one ha (hf.2 w (mem_ball_zero_iff.mp hw))
  simpa [schurStep] using Complex.norm_dslope_le_div_of_mapsTo_ball
    (fun w hw => (hm w (mem_ball_zero_iff.mp hw)).differentiableAt.differentiableWithinAt) hmaps
    (mem_ball_zero_iff.mpr hz)

theorem Jet.eq_zero {m : ℕ} {f g : ℂ → ℂ} (h : Jet (m + 1) f g) : f 0 = g 0 := by
  obtain ⟨k, _, hk⟩ := h
  simpa [pow_succ, sub_eq_zero] using hk.eq_of_nhds

private theorem Jet.step {m : ℕ} {f g : ℂ → ℂ} (hf : IsSchurFn f) (hg : IsSchurFn g)
    (h : Jet (m + 1) f g) (ha : ‖f 0‖ < 1) : Jet m (schurStep f) (schurStep g) := by
  have he := h.eq_zero
  obtain ⟨k, hk, hfg⟩ := h
  set a := f 0
  have h0 (F : ℂ → ℂ) (hF : IsSchurFn F) := den_ne (z := F 0) ha (hF.2 0 zero_mem)
  let q z := (1 - a * conj a) * k z / ((1 - conj a * f z) * (1 - conj a * g z))
  have hq : AnalyticAt ℂ q 0 := (analyticAt_const.mul hk).div
    ((analyticAt_const.sub (analyticAt_const.mul (hf.1 0 zero_mem))).mul
      (analyticAt_const.sub (analyticAt_const.mul (hg.1 0 zero_mem)))) (mul_ne_zero (h0 f hf) (he ▸ h0 g hg))
  refine ⟨q, hq, ?_⟩
  apply (((hf.step ha).1 0 zero_mem).sub ((hg.step (he ▸ ha)).1 0 zero_mem)).continuousAt
    |>.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE ((analyticAt_id.pow m).mul hq).continuousAt |>.mp
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, (Filter.eventually_of_mem
    (ball_mem_nhds (0 : ℂ) one_pos) fun _ => id).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hz hzd hz0
  have hzd := mem_ball_zero_iff.mp hzd
  apply mul_left_cancel₀ (show z ≠ 0 from hz0)
  change f z - g z = z ^ (m + 1) * k z at hz
  change z * (schurStep f z - schurStep g z) = z * (z ^ m * q z)
  rw [mul_sub, mul_step, mul_step, ← he, mob_sub (den_ne ha (hf.2 z hzd)) (den_ne ha (hg.2 z hzd)),
    hz, pow_succ]
  ring

private theorem close_of_jet {m : ℕ} {f g : ℂ → ℂ} {b : ℂ} (hf : IsSchurFn f) (hg : IsSchurFn g)
    (h : Jet m f g) (hb : ‖b‖ < 1) (hb₀ : 0 < ‖b‖) : Close (‖b‖ ^ m) (f b) (g b) := by
  induction m generalizing f g with
  | zero =>
    simpa [Close] using mul_nonneg (defect_nonneg (hf.2 b hb)) (defect_nonneg (hg.2 b hb))
  | succ m ih =>
    have he := h.eq_zero
    by_cases ha : ‖f 0‖ < 1
    · have hs := close_mul (pow_pos hb₀ m) (pow_le_one₀ hb₀.le hb.le) hb.le
        ((hf.step ha).2 b hb) ((hg.step (he ▸ ha)).2 b hb) (ih (hf.step ha) (hg.step (he ▸ ha))
          (h.step hf hg ha))
      rw [mul_step, mul_step, ← he, ← pow_succ'] at hs
      exact close_of_mob ha (hf.2 b hb) (hg.2 b hb) hs
    ·
      have hc (F : ℂ → ℂ) (hF : IsSchurFn F) (h1 : ¬‖F 0‖ < 1) : F b = F 0 :=
        Complex.eq_const_of_exists_max
          (fun z hz => (hF.1 z (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt)
          (mem_ball_zero_iff.mpr zero_mem)
          (isMaxOn_iff.mpr fun w hw => (hF.2 w (mem_ball_zero_iff.mp hw)).trans (not_lt.mp h1))
          (mem_ball_zero_iff.mpr hb)
      simpa [Close, (hc f hf ha).trans (he.trans (hc g hg (he ▸ ha)).symm)] using
        mul_nonneg (sq_nonneg (2 * ‖b‖ ^ (m + 1))) (mul_nonneg (defect_nonneg (hg.2 b hb))
          (defect_nonneg (hg.2 b hb)))

theorem norm_le_of_jet {A H : ℂ → ℂ} {m : ℕ} (hA : IsSchurFn A) (hH : IsSchurFn H)
    (hjet : Jet m A H) {b : ℂ} (hb : ‖b‖ < 1) (hb₀ : 0 < ‖b‖) (hAb : A b = 0) :
    ‖H b‖ ≤ 2 * ‖b‖ ^ m / (1 + ‖b‖ ^ (2 * m)) := by
  have h := close_of_jet hA hH hjet hb hb₀
  set t := ‖b‖ ^ m
  have ht : 0 < t := pow_pos hb₀ m
  simp only [Close, hAb, zero_sub, norm_neg, defect, norm_zero] at h
  rw [pow_mul', le_div_iff₀ (by positivity)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp (by nlinarith [h])

end
end AnalyticTools.Disc
