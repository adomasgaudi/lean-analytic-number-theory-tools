import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.RingTheory.PiTensorProduct
import AnalyticTools.SlitDisc.Transfer
import AnalyticTools.SlitDisc.Rays
import AnalyticTools.ThirdParty.DimitrovGraham.HoloInverse

namespace AnalyticTools
open Set Metric Filter
open scoped ComplexConjugate Topology
noncomputable section

structure PolarMap (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  zero : 0 ∈ U
  bounded : U ⊆ ball 0 1
  radial : StarConvex ℝ (0 : ℂ) U
  symmetric : ∀ z ∈ U, conj z ∈ U
  diff : DifferentiableOn ℂ f U
  bij : BijOn f U (ball 0 1)
  fixed : f 0 = 0
  ne : deriv f 0 ≠ 0
  positive : deriv f 0 = (‖deriv f 0‖ : ℂ)
  reflection : ∀ z ∈ U, f (conj z) = conj (f z)

namespace PolarMap
variable {U : Set ℂ} {f : ℂ → ℂ} (m : PolarMap U f) {z w : ℂ}

include m

theorem scale_mem (hz : z ∈ U) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t : ℂ) * z ∈ U := by
  simpa [Complex.real_smul] using m.radial hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem nonzero (hz : z ∈ U) (hne : z ≠ 0) : f z ≠ 0 :=
  fun h => hne (m.bij.injOn hz m.zero (h.trans m.fixed.symm))

theorem radial_lt (hz : z ∈ U) (hne : z ≠ 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ‖f ((t : ℂ) * z)‖ < ‖f z‖ := by
  let g := fun w : ℂ => f ((t : ℂ) * w)
  have hsub : MapsTo (fun w : ℂ => (t : ℂ) * w) U U :=
    fun _ h => m.scale_mem h ⟨ht, ht'.le⟩
  have hg : DifferentiableOn ℂ g U := m.diff.comp (by fun_prop) hsub
  have hg0 : g 0 = 0 := by simp [g, m.fixed]
  have hgd : deriv g 0 = deriv f 0 * (t : ℂ) := by
    have hm : HasDerivAt (fun w : ℂ => (t : ℂ) * w) t 0 := by
      simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (t : ℂ)
    have hdf : HasDerivAt f (deriv f 0) ((t : ℂ) * 0) := by
      rw [mul_zero]
      exact (m.diff.differentiableAt (m.isOpen.mem_nhds m.zero)).hasDerivAt
    exact (hdf.comp 0 hm).deriv
  let q := dslope g 0 / dslope f 0
  have hn : ∀ x ∈ U, dslope f 0 x ≠ 0 := by
    intro x hx
    by_cases h : x = 0
    · simpa [h] using m.ne
    rw [dslope_of_ne _ h, slope_def_field, m.fixed, sub_zero, sub_zero]
    exact div_ne_zero (m.nonzero hx h) h
  have hq : DifferentiableOn ℂ q U :=
    ((Complex.differentiableOn_dslope (m.isOpen.mem_nhds m.zero)).mpr hg).div
      ((Complex.differentiableOn_dslope (m.isOpen.mem_nhds m.zero)).mpr m.diff) hn
  have hq0 : ‖q 0‖ = t := by
    simp [q, hgd, m.ne, abs_of_nonneg ht]
  have hmul {x : ℂ} (h : x ≠ 0) : q x = g x / f x := by
    simp only [q, Pi.div_apply, dslope_of_ne _ h, slope_def_field, m.fixed, hg0, sub_zero]
    exact div_div_div_cancel_right₀ h _ _
  have hle (x : ℂ) (hx : x ∈ U) : ‖q x‖ ≤ 1 := by
    by_cases h : x = 0
    · rw [h, hq0]; exact ht'.le
    rw [hmul h, norm_div, div_le_one (norm_pos_iff.mpr (m.nonzero hx h))]
    exact disk_map_compare m.isOpen (isBounded_ball.subset m.bounded) m.zero m.diff m.bij
      m.fixed m.ne hg hg0 (fun _ hw => (mem_ball_zero_iff.mp (m.bij.mapsTo (hsub hw))).le) hx
  have hlt : ‖q z‖ < 1 := by
    by_contra! h
    have hm : IsMaxOn (norm ∘ q) U z := fun x hx => (hle x hx).trans h
    have he := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (m.radial.isPathConnected m.zero).isConnected.isPreconnected m.isOpen hq hz hm
    have he0 : q 0 = q z := he m.zero
    rw [he0] at hq0
    linarith
  rw [hmul hne, norm_div, div_lt_one (norm_pos_iff.mpr (m.nonzero hz hne))] at hlt
  exact hlt

theorem same_ray (hz : z ∈ U) (hw : w ∈ U) (he : ‖f z‖ = ‖f w‖)
    (ha : z.arg = w.arg) : z = w := by
  suffices h : ∀ {a b : ℂ}, a ∈ U → b ∈ U → ‖f a‖ = ‖f b‖ → a.arg = b.arg → ¬ ‖a‖ < ‖b‖ from
    Complex.ext_norm_arg (le_antisymm (not_lt.mp (h hw hz he.symm ha.symm))
      (not_lt.mp (h hz hw he ha))) ha
  intro a b _ hb he' ha' hlt
  have hp := lt_of_le_of_lt (norm_nonneg _) hlt
  have hk := m.radial_lt hb (norm_pos_iff.mp hp) (div_nonneg (norm_nonneg a) hp.le)
    ((div_lt_one hp).mpr hlt)
  have he'' : ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b = a := by
    calc _ = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * ((‖b‖ : ℂ) * Complex.exp (b.arg * Complex.I)) := by
              rw [Complex.norm_mul_exp_arg_mul_I]
      _ = a := by
        rw [← mul_assoc, Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne'),
          ← ha', Complex.norm_mul_exp_arg_mul_I]
  rw [he'', he'] at hk
  exact lt_irrefl _ hk

end PolarMap
end
end AnalyticTools

namespace AnalyticTools.PolarMap
open Set Metric Filter
open scoped ComplexConjugate Topology
noncomputable section

variable {U : Set ℂ} {f : ℂ → ℂ} (m : PolarMap U f) {z : ℂ}
include m

theorem dslope_ne (hz : z ∈ U) : dslope f 0 z ≠ 0 := by
  by_cases h : z = 0
  · simpa [h] using m.ne
  rw [dslope_of_ne _ h, slope_def_field, m.fixed, sub_zero, sub_zero]
  exact div_ne_zero (m.nonzero hz h) h

theorem dslope_conj (hz : z ∈ U) : dslope f 0 (conj z) = conj (dslope f 0 z) := by
  by_cases h : z = 0
  · rw [h, map_zero, dslope_same, m.positive, Complex.conj_ofReal]
  simp [dslope_of_ne, h, slope_def_field, m.fixed, m.reflection z hz]

theorem dslope_cont : ContinuousOn (dslope f 0) U :=
  ((Complex.differentiableOn_dslope (m.isOpen.mem_nhds m.zero)).mpr m.diff).continuousOn

theorem ray_cont (hz : z ∈ U) :
    ContinuousOn (fun t : ℝ => dslope f 0 (t * z)) (Icc 0 1) :=
  m.dslope_cont.comp (by fun_prop) (fun _ ht => m.scale_mem hz ht)

theorem real_positive (hz : z ∈ U) (hi : z.im = 0) : 0 < (dslope f 0 z).re := by
  have hc := Complex.continuous_re.comp_continuousOn (m.ray_cont hz)
  have he : 0 < (dslope f 0 0).re := by
    rw [dslope_same, m.positive, Complex.ofReal_re]
    exact norm_pos_iff.mpr m.ne
  by_contra! h
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hc
    (show (0 : ℝ) ∈ _ from ⟨by simpa using h, by simpa using he.le⟩)
  have hm := m.scale_mem hz ht
  apply m.dslope_ne hm
  have hh := m.dslope_conj hm
  rw [map_mul, Complex.conj_ofReal, Complex.conj_eq_iff_im.mpr hi] at hh
  exact Complex.ext hzero (Complex.conj_eq_iff_im.mp hh.symm)

theorem im_preserved (hz : z ∈ U) (hi : z.im ≠ 0) :
    0 < (f z).im * z.im := by
  let g (t : ℝ) := (z * dslope f 0 (t * z)).im * z.im
  have hc : ContinuousOn g (Icc 0 1) :=
    (Complex.continuous_im.comp_continuousOn (continuousOn_const.mul (m.ray_cont hz))).mul
      continuousOn_const
  have h0 : 0 < g 0 := by
    unfold g
    rw [Complex.ofReal_zero, zero_mul, dslope_same, m.positive, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [mul_right_comm]
    exact mul_pos (mul_self_pos.mpr hi) (norm_pos_iff.mpr m.ne)
  have h1 : g 1 = (f z).im * z.im := by
    have hu : z * dslope f 0 z = f z := by simpa [m.fixed] using sub_smul_dslope f 0 z
    simp only [g, Complex.ofReal_one, one_mul, hu]
  rw [← h1]
  by_contra! hh
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' zero_le_one hc ⟨hh, h0.le⟩
  have ht0 : t ≠ 0 := fun h => h0.ne' (h ▸ he)
  have hm := m.scale_mem hz ht
  have hmul : f (t * z) = (t : ℂ) * (z * dslope f 0 (t * z)) := by
    rw [← mul_assoc]
    simpa [m.fixed] using (sub_smul_dslope f 0 ((t : ℂ) * z)).symm
  have hreal : (f (t * z)).im = 0 := by
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, (mul_eq_zero.mp he).resolve_right hi, mul_zero]
  have hc' := m.bij.injOn (m.symmetric _ hm) hm
    ((m.reflection _ hm).trans (Complex.conj_eq_iff_im.mpr hreal))
  have hz' := Complex.conj_eq_iff_im.mp hc'
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hz'
  exact mul_ne_zero ht0 hi hz'

theorem dslope_slitPlane (hz : z ∈ U) : dslope f 0 z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hi : z.im = 0
  · exact .inl (m.real_positive hz hi)
  by_cases h : (dslope f 0 z).im = 0
  · left
    have hu : z * dslope f 0 z = f z := by simpa [m.fixed] using sub_smul_dslope f 0 z
    have hp := m.im_preserved hz hi
    rw [← hu, Complex.mul_im, h, mul_zero, zero_add, mul_right_comm] at hp
    exact pos_of_mul_pos_right hp (mul_self_nonneg _)
  · exact .inr h

end
end AnalyticTools.PolarMap

namespace AnalyticTools
open Polynomial

structure AngularLabels (P : SlitTips) where
  left : ℝ → ℝ
  right : ℝ → ℝ
  ordered : ∀ t, left t ≤ right t
  mono : ∀ {s t : ℝ}, s < t → right s ≤ left t
  shiftL : ∀ t, left (t+1) = left t+1
  shiftR : ∀ t, right (t+1) = right t+1
  reflect : ∀ t, left (-t) = -right t
  noJump : ∀ t, (∀ w ∈ P.tips, ¬ OnRay w t) → left t = right t

end AnalyticTools

namespace AnalyticTools
open Real
open scoped ComplexConjugate
noncomputable section

open Set Metric Filter Function Real
open scoped ComplexConjugate Topology

def turnArg (z : ℂ) : ℝ := z.arg / (2 * π)

theorem onRay_arg (z : ℂ) : OnRay z (turnArg z) := by
  unfold OnRay turnArg rayPoint
  rw [mul_div_cancel₀ _ (mul_pos two_pos pi_pos).ne', Complex.norm_mul_exp_arg_mul_I]

theorem onRay_mul {z w : ℂ} {a b : ℝ} (hz : OnRay z a) (hw : OnRay w b) :
    OnRay (z*w) (a+b) := by
  change z*w = (‖z*w‖ : ℂ) * rayPoint (a+b)
  rw [norm_mul, Complex.ofReal_mul, rayPoint_add, mul_mul_mul_comm]
  exact congrArg₂ (· * ·) hz hw

theorem onRay_div {z w : ℂ} {a b : ℝ} (hz : OnRay z a) (hw : OnRay w b) :
    OnRay (z/w) (a-b) := by
  change z/w = (‖z/w‖ : ℂ) * rayPoint (a-b)
  have he : rayPoint (-b) = (rayPoint b)⁻¹ := by
    simp only [rayPoint, mul_neg, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  rw [norm_div, Complex.ofReal_div, sub_eq_add_neg, rayPoint_add, he, ← div_eq_mul_inv,
    div_mul_div_comm]
  exact congrArg₂ (· / ·) hz hw

theorem turnArg_cont {z : ℂ} (h : z ∈ Complex.slitPlane) : ContinuousAt turnArg z :=
  (Complex.continuousAt_arg h).div_const _

theorem turnArg_bound (z : ℂ) : |turnArg z| ≤ 1 / 2 := by
  rw [turnArg, abs_div, abs_of_pos (mul_pos two_pos pi_pos), div_le_iff₀ (mul_pos two_pos pi_pos)]
  linarith [Complex.abs_arg_le_pi z]

namespace PolarMap
variable {U : Set ℂ} {f : ℂ → ℂ} (m : PolarMap U f) {z : ℂ} {r : ℝ}

def point (U : Set ℂ) (f : ℂ → ℂ) (r t : ℝ) :=
  invFunOn f U ((r : ℂ) * rayPoint t)

def level (U : Set ℂ) (f : ℂ → ℂ) (r t : ℝ) :=
  t - turnArg (dslope f 0 (point U f r t))

theorem point_norm_arg (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ‖(r : ℂ) * rayPoint t‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, rayPoint_norm, mul_one]

theorem point_ball (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    (r : ℂ) * rayPoint t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, point_norm_arg hr]
  exact hr.2

include m

theorem point_mem (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) : point U f r t ∈ U :=
  invFunOn_mem (m.bij.surjOn (point_ball hr t))

theorem point_eval (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    f (point U f r t) = (r : ℂ) * rayPoint t :=
  invFunOn_eq (m.bij.surjOn (point_ball hr t))

theorem point_norm (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) : ‖f (point U f r t)‖ = r := by
  rw [m.point_eval hr, point_norm_arg hr]

theorem point_ne (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) : point U f r t ≠ 0 := by
  intro he
  have hh := m.point_norm hr t
  rw [he, m.fixed, norm_zero] at hh
  exact hr.1.ne hh

theorem eval_dslope (z : ℂ) : z * dslope f 0 z = f z := by
  simpa [m.fixed] using sub_smul_dslope f 0 z

theorem point_ray (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    OnRay (point U f r t) (level U f r t) := by
  have he : OnRay (f (point U f r t)) t := by
    unfold OnRay
    rw [m.point_norm hr, m.point_eval hr]
  have hd := onRay_div he (onRay_arg (dslope f 0 (point U f r t)))
  rw [← m.eval_dslope, mul_div_cancel_right₀ _ (m.dslope_ne (m.point_mem hr t))] at hd
  exact hd

theorem level_cont (hr : r ∈ Ioo (0 : ℝ) 1) : Continuous (level U f r) := by
  have hp : Continuous (point U f r) := (inverse_continuous m.isOpen m.diff m.bij).comp_continuous
    (continuous_const.mul rayPoint_cont) (point_ball hr)
  have hd := m.dslope_cont.comp_continuous hp (m.point_mem hr)
  have hct : Continuous (turnArg ∘ (dslope f 0 ∘ point U f r)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have h₁ : Tendsto (dslope f 0 ∘ point U f r) (𝓝 t) (𝓝 ((dslope f 0 ∘ point U f r) t)) :=
      hd.tendsto t
    have h₂ : Tendsto turnArg (𝓝 ((dslope f 0 ∘ point U f r) t))
        (𝓝 (turnArg ((dslope f 0 ∘ point U f r) t))) :=
      (turnArg_cont (m.dslope_slitPlane (m.point_mem hr t))).tendsto
    exact h₂.comp h₁
  exact continuous_id.sub hct

theorem level_injective (hr : r ∈ Ioo (0 : ℝ) 1) : Injective (level U f r) := by
  intro a b hab
  have he (t : ℝ) : (point U f r t).arg = (rayPoint (level U f r t)).arg := by
    have hh := m.point_ray hr t
    change point U f r t = (‖point U f r t‖ : ℂ) * rayPoint (level U f r t) at hh
    exact (congrArg Complex.arg hh).trans (Complex.arg_real_mul _
      (norm_pos_iff.mpr (m.point_ne hr t)))
  have hp := m.same_ray (m.point_mem hr a) (m.point_mem hr b)
    ((m.point_norm hr a).trans (m.point_norm hr b).symm) (by rw [he, he b, hab])
  unfold level at hab
  rw [hp] at hab
  linarith

theorem level_strict (hr : r ∈ Ioo (0 : ℝ) 1) : StrictMono (level U f r) := by
  rcases (m.level_cont hr).strictMono_of_inj (m.level_injective hr) with h | h
  · exact h
  have he := h (show (0 : ℝ) < 0 + 1 by norm_num)
  unfold level point at he
  rw [rayPoint_shift] at he
  linarith

theorem level_surj (hr : r ∈ Ioo (0 : ℝ) 1) : Surjective (level U f r) := by
  intro t
  have he (s : ℝ) : s - 1 / 2 ≤ level U f r s ∧ level U f r s ≤ s + 1 / 2 := by
    unfold level
    constructor <;> linarith [(abs_le.mp (turnArg_bound (dslope f 0 (point U f r s)))).1,
      (abs_le.mp (turnArg_bound (dslope f 0 (point U f r s)))).2]
  obtain ⟨s, _, h⟩ := intermediate_value_Icc (show t - 1 ≤ t + 1 by linarith)
    (m.level_cont hr).continuousOn (show t ∈ _ from
      ⟨by linarith [(he (t-1)).2], by linarith [(he (t+1)).1]⟩)
  exact ⟨s, h⟩

end PolarMap

open Polynomial Set Metric

variable {P : SlitTips}

theorem slit_frontier {x : ℂ} (hx : x ∈ frontier (slitDomain P)) :
    ‖x‖ ≤ 1 ∧ (‖x‖ = 1 ∨ x ∈ radialCuts P) ∧ x ≠ 0 := by
  have hn : x ∉ slitDomain P := by simpa [(isOpen_slitDomain P).interior_eq] using hx.2
  have hu : x ∈ closedBall (0 : ℂ) 1 :=
    closure_minimal (s := slitDomain P) (fun _ hz => ball_subset_closedBall hz.1) isClosed_closedBall hx.1
  have hh : ‖x‖ ≤ 1 := by simpa using hu
  refine ⟨hh, ?_, fun h => hn (h.symm ▸ zero_mem_slitDomain P)⟩
  rcases hh.eq_or_lt with he | h
  · exact Or.inl he
  · exact Or.inr (by by_contra ht; exact hn ⟨by simpa using h, ht⟩)

theorem maximal_ray {t : ℝ} (ht : ∃ w ∈ P.tips, OnRay w t) :
    ∃ w ∈ P.tips, OnRay w t ∧ ∀ x ∈ frontier (slitDomain P), OnRay x t → x ∈ radial w := by
  classical
  let s := (P.tips).toFinset.filter (fun w => OnRay w t)
  obtain ⟨a, ha, hat⟩ := ht
  have hs : s.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hat⟩⟩
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image (fun w => ‖w‖) hs
  obtain ⟨hw', hwt⟩ := Finset.mem_filter.mp hw
  have hwP := Multiset.mem_toFinset.mp hw'
  have hw1 := P.norm_tip hwP
  have hw0 := zero_lt_one.trans hw1
  refine ⟨w, hwP, hwt, ?_⟩
  intro x hx hxt
  obtain ⟨hxu, hxr, hx0⟩ := slit_frontier hx
  have hlo : 1 ≤ ‖x‖ * ‖w‖ := by
    rcases hxr with he | hr
    · simpa [he] using hw1.le
    obtain ⟨y, hy, b, ⟨hb, _⟩, hby⟩ := mem_iUnion₂.mp hr
    change (b : ℂ) * y = x at hby
    have hy0 := zero_lt_one.trans (P.norm_tip hy)
    have hb0 : 0 < b := (by positivity : 0 < (‖y‖ ^ 2)⁻¹).trans_le hb
    have hxnorm : ‖x‖ = b * ‖y‖ := by
      rw [← hby, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0]
    have hyt : OnRay y t := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb0.ne')
      unfold OnRay at hxt
      rw [hby, hxt, hxnorm, Complex.ofReal_mul, mul_assoc]
    have hle : ‖y‖ ≤ ‖w‖ := hmax y (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hy, hyt⟩)
    rw [← one_div, div_le_iff₀ (by positivity)] at hb
    exact le_trans (by rw [hxnorm]; nlinarith : 1 ≤ ‖x‖ * ‖y‖)
      (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
  refine ⟨‖x‖ / ‖w‖, ⟨?_, (div_le_one hw0).mpr (hxu.trans hw1.le)⟩, ?_⟩
  · rw [← one_div, div_le_div_iff₀ (by positivity) hw0]
    nlinarith [mul_le_mul_of_nonneg_right hlo hw0.le]
  · change ((‖x‖ / ‖w‖ : ℝ) : ℂ) * w = x
    unfold OnRay at hwt hxt
    calc
      _ = ((‖x‖ / ‖w‖ : ℝ) : ℂ) * (‖w‖ * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)) :=
        congrArg _ hwt
      _ = x := by rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hw0.ne']; exact hxt.symm

theorem regular_dense (P : SlitTips) : Dense {t : ℝ | ∀ w ∈ P.tips, ¬ OnRay w t} := by
  let v := fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I
  have hi : Function.Injective v := by
    intro x y he
    exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))
  let s := (fun w : ℂ => w / ‖w‖) '' {w | w ∈ P.tips}
  have hs : s.Countable := (Multiset.finite_toSet _).countable.image _
  apply ((hs.preimage_cexp.preimage hi).dense_compl ℝ).mono
  intro t ht w hw hr
  have hw0 := zero_lt_one.trans (P.norm_tip hw)
  apply ht
  refine ⟨w, hw, ?_⟩
  change w / (‖w‖ : ℂ) = Complex.exp (v t)
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hw0.ne'), mul_comm]
  exact hr

open scoped ComplexConjugate

def Regular (P : SlitTips) (t : ℝ) : Prop := ∀ w ∈ P.tips, ¬ OnRay w t

variable {P : SlitTips} {t : ℝ}

theorem regular_add_one_iff : Regular P (t + 1) ↔ Regular P t := by
  simp only [Regular, OnRay, rayPoint_shift]

theorem regular_add_one (h : Regular P t) : Regular P (t + 1) :=
  regular_add_one_iff.mpr h

theorem regular_sub_one (h : Regular P t) : Regular P (t - 1) :=
  regular_add_one_iff.mp (by simpa using h)

theorem regular_neg (h : Regular P t) : Regular P (-t) := by
  intro w hw he
  have hc : conj w ∈ P.tips := by
    rw [← P.conj_tips]
    exact Multiset.mem_map.mpr ⟨w, hw, rfl⟩
  apply h _ hc
  unfold OnRay at *
  have he' := congrArg (starRingEnd ℂ) he
  simpa [rayPoint_neg] using he'

theorem complete_labels {P : SlitTips} (B : ℝ → ℝ)
    (hm : ∀ s t, Regular P s → Regular P t → s < t → B s ≤ B t)
    (hc : ∀ t, Regular P t → ContinuousWithinAt B {s | Regular P s} t)
    (hp : ∀ t, Regular P t → B (t+1) = B t+1)
    (hr : ∀ t, Regular P t → B (-t) = -B t) :
    ∃ A : AngularLabels P,
      (∀ t, IsLUB (B '' {s | Regular P s ∧ s < t}) (A.left t)) ∧
      ∀ t, IsGLB (B '' {s | Regular P s ∧ t < s}) (A.right t) := by
  have hd : Dense {t | Regular P t} := regular_dense P
  let L := fun t => sSup (B '' {s | Regular P s ∧ s < t})
  let R := fun t => -L (-t)
  have hl (t : ℝ) : IsLUB (B '' {s | Regular P s ∧ s < t}) (L t) := by
    obtain ⟨u, hu, _, hu'⟩ := hd.exists_between (show t - 1 < t by linarith)
    obtain ⟨v, hv, hv', _⟩ := hd.exists_between (show t < t + 1 by linarith)
    refine isLUB_csSup ⟨B u, u, ⟨hu, hu'⟩, rfl⟩ ?_
    refine ⟨B v, ?_⟩
    rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
    exact hm _ _ hs hv (hst.trans hv')
  have hg (t : ℝ) : IsGLB (B '' {s | Regular P s ∧ t < s}) (R t) := by
    constructor
    · rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
      have hh := (hl (-t)).1 (show B (-s) ∈ B '' {s | Regular P s ∧ s < -t} from
        ⟨-s, ⟨regular_neg hs, neg_lt_neg hst⟩, rfl⟩)
      rw [hr s hs] at hh
      exact neg_le.mp hh
    · intro b hb
      apply le_neg.mpr
      apply (hl (-t)).2
      rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
      have hh : b ≤ B (-s) := hb ⟨-s, ⟨regular_neg hs, by linarith⟩, rfl⟩
      rw [hr s hs] at hh
      linarith
  have hshift (t : ℝ) : L (t+1) = L t+1 := by
    apply le_antisymm
    · apply (hl _).2
      rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
      have hsub := regular_sub_one hs
      have hh : B (s-1) ≤ L t := (hl t).1 ⟨s-1, ⟨hsub, by linarith⟩, rfl⟩
      have he := hp _ hsub
      rw [sub_add_cancel] at he
      linarith
    · apply le_sub_iff_add_le.mp
      apply (hl t).2
      rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
      have hh : B (s+1) ≤ L (t+1) := (hl _).1 ⟨s+1, ⟨regular_add_one hs, by linarith⟩, rfl⟩
      rw [hp s hs] at hh
      linarith
  have heq (t : ℝ) (ht : Regular P t) : L t = B t := by
    apply le_antisymm
    · apply (hl t).2
      rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
      exact hm _ _ hs ht hst
    · by_contra! h
      obtain ⟨δ, hδ, hu⟩ := Metric.continuousWithinAt_iff.mp (hc t ht) (B t - L t) (by linarith)
      obtain ⟨u, hu', ht', hu''⟩ := hd.exists_between (show t - δ < t by linarith)
      have hd' : dist u t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have hv := hu hu' hd'
      rw [Real.dist_eq, abs_lt] at hv
      have hh : B u ≤ L t := (hl t).1 ⟨u, ⟨hu', hu''⟩, rfl⟩
      linarith
  refine ⟨⟨L, R, ?_, ?_, hshift, ?_, fun t => (neg_neg _).symm, ?_⟩, hl, hg⟩
  · intro t
    apply (hl t).2
    rintro _ ⟨s, ⟨hs, hst⟩, rfl⟩
    apply (hg t).2
    rintro _ ⟨u, ⟨hu, htu⟩, rfl⟩
    exact hm _ _ hs hu (hst.trans htu)
  · intro s t hst
    obtain ⟨u, hu, hsu, hut⟩ := hd.exists_between hst
    exact le_trans (show R s ≤ B u from (hg s).1 ⟨u, ⟨hu, hsu⟩, rfl⟩)
      ((hl t).1 ⟨u, ⟨hu, hut⟩, rfl⟩)
  · intro t
    unfold R
    have hh := hshift (-(t+1))
    rw [show -(t+1)+1 = -t by ring] at hh
    linarith
  · intro t ht
    unfold R
    rw [heq t ht, heq _ (regular_neg ht), hr t ht, neg_neg]

end
end AnalyticTools

namespace AnalyticTools
open Polynomial Set Metric
variable {P : SlitTips} {t : ℝ}

theorem regular_ray_not_cut (ht : ∀ w ∈ P.tips, ¬ OnRay w t)
    {r : ℝ} (hr : 0 < r) : (r : ℂ) * rayPoint t ∉ radialCuts P := by
  intro hc
  obtain ⟨w, hw, b, ⟨hb, _⟩, he⟩ := mem_iUnion₂.mp hc
  change (b : ℂ) * w = r * rayPoint t at he
  have hw0 := zero_lt_one.trans (P.norm_tip hw)
  have hb0 : 0 < b := (by positivity : 0 < (‖w‖ ^ 2)⁻¹).trans_le hb
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0, abs_of_pos hr,
    rayPoint_norm, mul_one] at hn
  apply ht w hw
  change w = (‖w‖ : ℂ) * rayPoint t
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb0.ne')
  rw [← mul_assoc, ← Complex.ofReal_mul, hn, he]

theorem regular_ray_ball (ht : ∀ w ∈ P.tips, ¬ OnRay w t) :
    ∃ r : ℝ, 0 < r ∧ ball (rayPoint t) r ∩ ball 0 1 ⊆ slitDomain P := by
  have hn : rayPoint t ∉ radialCuts P := by simpa using regular_ray_not_cut ht zero_lt_one
  obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (radialCuts_compact P).isClosed.isOpen_compl _ hn
  exact ⟨r, hr, fun _ hz => ⟨hz.2, h hz.1⟩⟩

theorem regular_ray_mem (ht : ∀ w ∈ P.tips, ¬ OnRay w t)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : (r : ℂ) * rayPoint t ∈ slitDomain P :=
  ⟨by simpa [mem_ball, rayPoint_norm, abs_of_pos hr.1] using hr.2, regular_ray_not_cut ht hr.1⟩

end AnalyticTools

namespace AnalyticTools.PolarMap
open Set Metric Filter Polynomial
open scoped Topology
noncomputable section

theorem boundary_value {P : SlitTips} {f : ℂ → ℂ} (m : PolarMap (slitDomain P) f)
    {t : ℝ} (ht : ∀ w ∈ P.tips, ¬ OnRay w t) :
    ∃ d ∈ Complex.slitPlane, Tendsto (dslope f 0) (𝓝[slitDomain P] (rayPoint t)) (𝓝 d) := by
  let x := rayPoint t
  have hx : ‖x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)
  obtain ⟨r, hr, hU⟩ := regular_ray_ball ht
  have hlow : ∀ w ∈ slitDomain P, ‖w‖ ≤ ‖f w‖ :=
    fun _ hz => disk_map_norm_ge m.isOpen m.bounded m.zero m.diff m.bij m.fixed m.ne hz
  obtain ⟨g, hg, he, hg1⟩ := gap_extension m.diff m.bij.mapsTo hlow hx hr hU
  have hxr := mem_ball_self (x := x) (half_pos hr)
  have hgm := hg1 x hxr hx
  have hfx : Tendsto f (𝓝[slitDomain P] x) (𝓝 (g x)) := by
    have hgx := hg x ⟨hxr, mem_closedBall_zero_iff.mpr hx.le⟩
    have hev : ∀ᶠ z in 𝓝[slitDomain P] x, z ∈ ball x (r / 2) ∩ ball 0 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds x (half_pos hr))] with z hz hzx
      exact ⟨hzx, m.bounded hz⟩
    have hu : Tendsto id (𝓝[slitDomain P] x)
        (𝓝[ball x (r / 2) ∩ closedBall 0 1] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        hev.mono fun _ h => ⟨h.1, ball_subset_closedBall h.2⟩⟩
    exact (hgx.tendsto.comp hu).congr' (hev.mono fun _ h => he h)
  let d := g x / x
  have hd : Tendsto (dslope f 0) (𝓝[slitDomain P] x) (𝓝 d) := by
    have hix : Tendsto id (𝓝[slitDomain P] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine (hfx.div hix hx0).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hx0)] with z hz
    simp [dslope_of_ne _ (show z ≠ 0 from hz), slope_def_field, m.fixed]
  refine ⟨d, ?_, hd⟩
  have hd0 : d ≠ 0 := div_ne_zero (norm_ne_zero_iff.mp (by rw [hgm]; norm_num)) hx0
  by_cases hi : d.im = 0
  swap
  · exact Or.inr hi
  left
  have hdr : d.re ≠ 0 := fun h => hd0 (Complex.ext h hi)
  have hp : Tendsto (fun u : ℝ => (u : ℂ) * x) (𝓝[<] 1) (𝓝[slitDomain P] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun u : ℝ => (u : ℂ) * x) := by fun_prop
      simpa using (hcont.continuousWithinAt (x := 1) (s := Set.Iio 1)).tendsto
    · filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
        nhdsWithin_le_nhds] with u hu hu'
      exact regular_ray_mem ht ⟨hu', hu⟩
  have hu : ∀ᶠ u : ℝ in 𝓝[<] 1, (u : ℂ) * x ∈ slitDomain P :=
    hp.eventually self_mem_nhdsWithin
  by_cases hxi : x.im = 0
  · apply lt_of_le_of_ne _ hdr.symm
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hd.comp hp))
    filter_upwards [hu] with u hum
    exact (m.real_positive hum (by simp [hxi])).le
  have hix : Tendsto id (𝓝[slitDomain P] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : 0 ≤ (g x).im * x.im := by
    apply ge_of_tendsto (((Complex.continuous_im.continuousAt.tendsto.comp hfx).mul
      (Complex.continuous_im.continuousAt.tendsto.comp hix)).comp hp)
    filter_upwards [hu, (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds] with u hum hu0
    exact (m.im_preserved hum (by simp [hxi, hu0.ne'])).le
  have hde : g x = d * x := (div_mul_cancel₀ _ hx0).symm
  rw [hde, Complex.mul_im, hi, zero_mul, add_zero, mul_assoc] at hpos
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hpos (mul_self_pos.mpr hxi)) hdr.symm

end
end AnalyticTools.PolarMap

namespace AnalyticTools
open Polynomial Filter Metric Set
open scoped Topology
noncomputable section

theorem slit_cluster {P : SlitTips} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (slitDomain P))
    (hb : BijOn f (slitDomain P) (ball 0 1)) {ι : Type} {l : Filter ι} [l.NeBot]
    {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ slitDomain P)
    (ht : Tendsto (fun i => ‖f (z i)‖) l (𝓝 1)) :
    ∃ x ∈ frontier (slitDomain P), ∃ l' : Filter ι, l' ≤ l ∧ l'.NeBot ∧ Tendsto z l' (𝓝 x) := by
  have hsub : slitDomain P ⊆ ball (0 : ℂ) 1 := fun _ h => h.1
  have hc := (isBounded_ball.subset hsub).isCompact_closure
  have hl : Filter.map z l ≤ 𝓟 (closure (slitDomain P)) :=
    le_principal_iff.mpr (hz.mono fun _ h => subset_closure h)
  obtain ⟨x, hx, hx'⟩ := hc hl
  let l' := l ⊓ Filter.comap z (𝓝 x)
  have hn : l'.NeBot := by
    unfold l'
    rw [neBot_inf_comap_iff_map, inf_comm]
    exact hx'.neBot
  have hle : l' ≤ l := inf_le_left
  have htz : Tendsto z l' (𝓝 x) := tendsto_iff_comap.mpr inf_le_right
  refine ⟨x, ⟨hx, ?_⟩, l', hle, hn, htz⟩
  intro hi
  have hxu := interior_subset hi
  have hcont := hf.continuousOn.continuousAt ((isOpen_slitDomain P).mem_nhds hxu)
  have he : ‖f x‖ = 1 := tendsto_nhds_unique (hcont.norm.tendsto.comp htz) (ht.mono_left hle)
  exact (mem_ball_zero_iff.mp (hb.mapsTo hxu)).ne he

theorem slit_cluster_eventually {P : SlitTips} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (slitDomain P)) (hb : BijOn f (slitDomain P) (ball 0 1))
    {ι : Type} {l : Filter ι} {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ slitDomain P)
    (ht : Tendsto (fun i => ‖f (z i)‖) l (𝓝 1)) {V : Set ℂ} (ho : IsOpen V)
    (hall : ∀ x ∈ frontier (slitDomain P), ∀ l' : Filter ι, l' ≤ l → l'.NeBot →
      Tendsto z l' (𝓝 x) → x ∈ V) : ∀ᶠ i in l, z i ∈ V := by
  by_contra hn
  have hh : ∃ᶠ i in l, z i ∉ V := not_eventually.mp hn
  let L := l ⊓ 𝓟 {i | z i ∉ V}
  have : L.NeBot := frequently_iff_neBot.mp hh
  have hL : L ≤ l := inf_le_left
  obtain ⟨x, hx, l', hl', hn', hx'⟩ :=
    slit_cluster hf hb (hz.filter_mono hL) (ht.mono_left hL)
  have he := hx'.eventually (ho.eventually_mem (hall x hx l' (hl'.trans hL) hn' hx'))
  have hnot : ∀ᶠ i in l', z i ∉ V := le_principal_iff.mp (hl'.trans inf_le_right)
  obtain ⟨_, h1, h2⟩ := (he.and hnot).exists
  exact h2 h1

theorem slit_cluster_tendsto {P : SlitTips} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (slitDomain P)) (hb : BijOn f (slitDomain P) (ball 0 1))
    {ι : Type} {l : Filter ι} {z : ι → ℂ} (hz : ∀ᶠ i in l, z i ∈ slitDomain P)
    (ht : Tendsto (fun i => ‖f (z i)‖) l (𝓝 1)) {w : ℂ}
    (hall : ∀ x ∈ frontier (slitDomain P), ∀ l' : Filter ι, l' ≤ l → l'.NeBot →
      Tendsto z l' (𝓝 x) → x = w) : Tendsto z l (𝓝 w) := by
  intro V hV
  obtain ⟨W, hw, ho, hm⟩ := _root_.mem_nhds_iff.mp hV
  exact (slit_cluster_eventually hf hb hz ht ho (fun x hx L hL hn ht' =>
    (hall x hx L hL hn ht').symm ▸ hm)).mono fun _ h => hw h

end
end AnalyticTools

namespace AnalyticTools.PolarMap
open Set Metric Filter Function Real Polynomial
open scoped ComplexConjugate Topology
noncomputable section

variable {P : SlitTips} {f : ℂ → ℂ} (m : PolarMap (slitDomain P) f)
variable {r s t : ℝ}

theorem eventually_radius : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo (0 : ℝ) 1 :=
  ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin

theorem along_ray (ht : Regular P t) :
    Tendsto (fun r : ℝ => (r : ℂ) * rayPoint t) (𝓝[<] 1) (𝓝[slitDomain P] (rayPoint t)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_radius.mono fun _ hr => regular_ray_mem ht hr⟩
  have hc : Continuous (fun r : ℝ => (r : ℂ) * rayPoint t) := by fun_prop
  simpa using (hc.continuousWithinAt (x := 1) (s := Iio 1)).tendsto

def correction (f : ℂ → ℂ) (z : ℂ) := turnArg (dslope f 0 z)
def boundaryAngle (P : SlitTips) (f : ℂ → ℂ) (t : ℝ) :=
  t + limUnder (𝓝[slitDomain P] (rayPoint t)) (correction f)

include m

theorem correction_limit (ht : Regular P t) :
    Tendsto (correction f) (𝓝[slitDomain P] (rayPoint t)) (𝓝 (boundaryAngle P f t - t)) := by
  obtain ⟨d, hd, he⟩ := m.boundary_value ht
  have hi := (along_ray ht).neBot
  have hu : Tendsto (correction f) (𝓝[slitDomain P] (rayPoint t)) (𝓝 (turnArg d)) :=
    (turnArg_cont hd).tendsto.comp he
  rw [boundaryAngle, hu.limUnder_eq, add_sub_cancel_left]
  exact hu

theorem boundary_cont (ht : Regular P t) :
    ContinuousWithinAt (boundaryAngle P f) {s | Regular P s} t := by
  have hc : ContinuousWithinAt (fun s => boundaryAngle P f s - s) {s | Regular P s} t := by
    refine Metric.continuousWithinAt_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
      ((m.correction_limit ht) (ball_mem_nhds _ (half_pos hε)))
    obtain ⟨η, hp, hη⟩ := Metric.continuousAt_iff.mp (rayPoint_cont.continuousAt (x := t)) δ hd
    refine ⟨η, hp, ?_⟩
    intro s hs hst
    have hh := (along_ray (show Regular P s from hs)).neBot
    have hcl := (m.correction_limit hs).dist (tendsto_const_nhds (x := boundaryAngle P f t - t))
    refine lt_of_le_of_lt (le_of_tendsto hcl ?_) (half_lt_self hε)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball.mpr (hη hst)))] with z hz hz'
    exact (mem_ball.mp (hδ ⟨hz', hz⟩)).le
  have he : (fun s => boundaryAngle P f s - s) + id = boundaryAngle P f := by
    funext s
    simp
  rw [← he]
  exact hc.add continuousWithinAt_id

omit m in
theorem boundary_shift (_ht : Regular P t) : boundaryAngle P f (t + 1) = boundaryAngle P f t + 1 := by
  unfold boundaryAngle
  rw [rayPoint_shift]
  ring

theorem boundary_reflect (ht : Regular P t) : boundaryAngle P f (-t) = -boundaryAngle P f t := by
  have h := (m.correction_limit ht).comp (along_ray ht)
  have h' := (m.correction_limit (regular_neg ht)).comp (along_ray (regular_neg ht))
  have he : boundaryAngle P f (-t) - -t = -(boundaryAngle P f t - t) := by
    apply tendsto_nhds_unique h'
    apply h.neg.congr'
    filter_upwards [eventually_radius] with r hr
    have hm := regular_ray_mem ht hr
    have ha := Complex.slitPlane_arg_ne_pi (m.dslope_slitPlane hm)
    simp only [comp_apply, correction, rayPoint_neg, turnArg]
    rw [show (r : ℂ) * conj (rayPoint t) = conj ((r : ℂ) * rayPoint t) by simp,
      m.dslope_conj hm, Complex.arg_conj, ite_eq_right ha, neg_div]
  linarith

def alongLevel (P : SlitTips) (f : ℂ → ℂ) (r t : ℝ) :=
  invFun (level (slitDomain P) f r) t

theorem level_along (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    level (slitDomain P) f r (alongLevel P f r t) = t :=
  invFun_eq (m.level_surj hr t)

theorem along_limit (ht : Regular P t) :
    Tendsto (fun r => alongLevel P f r t) (𝓝[<] 1) (𝓝 (boundaryAngle P f t)) := by
  let z := fun r => point (slitDomain P) f r (alongLevel P f r t)
  have hm : ∀ᶠ r in 𝓝[<] 1, z r ∈ slitDomain P :=
    eventually_radius.mono fun _ hr => m.point_mem hr _
  have hn : Tendsto (fun r => ‖f (z r)‖) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_radius.mono fun _ hr => (m.point_norm hr _).symm)
  have hp : Tendsto z (𝓝[<] 1) (𝓝 (rayPoint t)) := by
    apply slit_cluster_tendsto m.diff m.bij hm hn
    intro x hx l hl hne hh
    have hx' : OnRay x t := by
      have hh' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hh.norm).mul
        (tendsto_const_nhds (x := rayPoint t))
      apply tendsto_nhds_unique_of_eventuallyEq hh hh'
      filter_upwards [eventually_radius.filter_mono hl] with r hr
      have he := m.point_ray hr (alongLevel P f r t)
      rw [m.level_along hr] at he
      exact he
    obtain ⟨_, hu, h0⟩ := slit_frontier hx
    change x = (‖x‖ : ℂ) * rayPoint t at hx'
    rcases hu with hu | hu
    · simpa [hu] using hx'
    · exact False.elim (regular_ray_not_cut ht (norm_pos_iff.mpr h0) (by rw [← hx']; exact hu))
  have hu := (m.correction_limit ht).comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hm⟩)
  have hh := hu.const_add t
  rw [show t + (boundaryAngle P f t - t) = boundaryAngle P f t by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_radius] with r hr
  have he := m.level_along hr t
  unfold level at he
  exact (eq_add_of_sub_eq he).symm

theorem boundary_mono (hs : Regular P s) (ht : Regular P t) (hst : s < t) :
    boundaryAngle P f s ≤ boundaryAngle P f t := by
  apply le_of_tendsto_of_tendsto (m.along_limit hs) (m.along_limit ht)
  filter_upwards [eventually_radius] with r hr
  exact (m.level_strict hr).le_iff_le.mp (by rw [m.level_along hr, m.level_along hr]; exact hst.le)

end
end AnalyticTools.PolarMap

namespace AnalyticTools
open Polynomial Set Filter Metric Real
open scoped Topology
noncomputable section

theorem local_ray_lift {x : ℂ} {t : ℝ} (hx : x ≠ 0) (ht : OnRay x t) :
    ∃ s : ℂ → ℝ, ContinuousAt s x ∧ s x = t ∧ ∀ z, OnRay z (s z) := by
  let s := fun z : ℂ => t + (z / x).arg / (2 * π)
  refine ⟨s, ?_, by simp [s, div_self hx], fun z => ?_⟩
  · have h : x / x ∈ Complex.slitPlane := by simp [div_self hx]
    have hdiv : ContinuousAt (fun z : ℂ => z / x) x := continuousAt_id.div_const x
    have ha := (Complex.continuousAt_arg h).comp (f := fun z : ℂ => z / x) hdiv
    exact continuousAt_const.add (ha.div_const _)
  · change z = (‖z‖ : ℂ) * rayPoint (t + (z / x).arg / (2 * π))
    have hh : z / x = (‖z / x‖ : ℂ) * rayPoint ((z / x).arg / (2 * π)) := by
      rw [rayPoint, mul_div_cancel₀ _ (mul_pos two_pos pi_pos).ne', Complex.norm_mul_exp_arg_mul_I]
    have hn : ‖z‖ = ‖x‖ * ‖z / x‖ := by rw [← norm_mul, mul_div_cancel₀ _ hx]
    rw [hn, Complex.ofReal_mul, rayPoint_add, mul_mul_mul_comm, ← hh,
      ← show x = (‖x‖ : ℂ) * rayPoint t from ht, mul_div_cancel₀ _ hx]

theorem forward_landing {P : SlitTips} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (slitDomain P)) (hb : BijOn f (slitDomain P) (ball 0 1))
    {x : ℂ} (hx : ‖x‖ ≥ 1 ∨ x ∈ radialCuts P) {t : ℝ} (ht : OnRay x t)
    {a b : ℝ} {V : Set ℂ} (ho : IsOpen V) (hv : ∀ u ∈ Icc a b, rayPoint u ∈ V)
    (h : ∀ s : ℂ → ℝ, Tendsto s (𝓝[slitDomain P] x) (𝓝 t) →
      (∀ᶠ z in 𝓝[slitDomain P] x, OnRay z (s z)) →
      ∃ u : ℂ → ℝ, (∀ᶠ z in 𝓝[slitDomain P] x, OnRay (f z) (u z)) ∧
        (∀ᶠ z in 𝓝[slitDomain P] x, |u z - s z| ≤ 1/2) ∧
        ∀ l : Filter ℂ, l ≤ 𝓝[slitDomain P] x → l.NeBot →
          ∀ v, Tendsto u l (𝓝 v) → v ∈ Icc a b) :
    ∀ᶠ z in 𝓝[slitDomain P] x, f z ∈ V := by
  have hn : x ∉ slitDomain P := by
    intro hz
    exact hx.elim (fun h => h.not_gt (by simpa [mem_ball] using hz.1)) hz.2
  obtain ⟨s, hs, hsx, hsr⟩ := local_ray_lift (x := x)
    (fun hx => hn (hx.symm ▸ zero_mem_slitDomain P)) ht
  have hst : Tendsto s (𝓝[slitDomain P] x) (𝓝 t) := by
    rw [← hsx]
    exact hs.continuousWithinAt
  obtain ⟨u, hu, hd, hlim⟩ := h s hst (Eventually.of_forall hsr)
  have hc : ∀ᶠ z in 𝓝[slitDomain P] x, u z ∈ Icc (t-2) (t+2) := by
    filter_upwards [hd, hst.eventually (ball_mem_nhds _ one_pos)] with z hz hz'
    rw [abs_le] at hz
    rw [Real.dist_eq, abs_lt] at hz'
    constructor <;> linarith
  apply mem_iff_ultrafilter.mpr
  intro l hl
  have hfront : x ∈ frontier (slitDomain P) :=
    ⟨mem_closure_iff_nhdsWithin_neBot.mpr (Filter.NeBot.mono inferInstance hl),
      fun h => hn (interior_subset h)⟩
  obtain ⟨v, _, ht'⟩ := (isCompact_Icc (a := t-2) (b := t+2)).ultrafilter_le_nhds'
    (l.map u) (show ∀ᶠ z in (l : Filter ℂ), u z ∈ Icc (t-2) (t+2) from hc.filter_mono hl)
  have ht'' : Tendsto u (l : Filter ℂ) (𝓝 v) := ht'
  have hh := hv v (hlim l hl inferInstance v ht'')
  have hm := (disk_map_boundary (isOpen_slitDomain P) hf hb hfront).mono_left hl
  have he : Tendsto f (l : Filter ℂ) (𝓝 (rayPoint v)) := by
    have hh' := (Complex.continuous_ofReal.continuousAt.tendsto.comp hm).mul
      (rayPoint_cont.continuousAt.tendsto.comp ht'')
    rw [Complex.ofReal_one, one_mul] at hh'
    exact hh'.congr' ((hu.filter_mono hl).mono fun _ hz => Eq.symm hz)
  exact he.eventually (ho.mem_nhds hh)

end
end AnalyticTools

namespace AnalyticTools.SlitAngle
open Filter Real
open scoped Topology ComplexConjugate
noncomputable section

def ratio (b : ℝ) (z : ℂ) : ℂ :=
  (z.sqrt + b * Complex.I) / (z.sqrt - b * Complex.I)

def angle (b : ℝ) (z : ℂ) : ℂ :=
  -Complex.I * Complex.log (ratio b z) / (π : ℂ)

def numerator (b : ℝ) (z : ℂ) : ℂ :=
  ((‖z‖ - b ^ 2 : ℝ) : ℂ) +
    ((2 * b * Real.sqrt ((‖z‖ + z.re) / 2) : ℝ) : ℂ) * Complex.I

theorem re_root (z : ℂ) : z.sqrt.re = Real.sqrt ((‖z‖ + z.re) / 2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp

theorem normSq_root (z : ℂ) : Complex.normSq z.sqrt = ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Complex.normSq_eq_norm_sq, ← norm_pow, sqrt_eq_exp hz, sq, ← Complex.exp_add,
    add_halves, Complex.exp_log hz]

theorem root_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < z.sqrt.re := by
  rw [re_root]
  apply Real.sqrt_pos_of_pos
  rcases hz with h | h
  · positivity
  have hh : z.re ^ 2 < ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_pos_of_ne_zero h]
  nlinarith [norm_nonneg z]

theorem denom_ne (b : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z.sqrt - b * Complex.I ≠ 0 := by
  intro h
  have ht := congrArg Complex.re h
  simp at ht
  exact (root_pos hz).ne' ht

theorem ratio_mul (b : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ratio b z * (Complex.normSq (z.sqrt - b * Complex.I) : ℂ) = numerator b z := by
  rw [← Complex.mul_conj, ratio, ← mul_assoc, div_mul_cancel₀ _ (denom_ne b hz)]
  unfold numerator
  rw [← re_root, ← normSq_root z]
  apply Complex.ext <;> simp [Complex.normSq_apply, sq] <;> ring

theorem ratio_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (ratio b z).im := by
  have he := congrArg Complex.im (ratio_mul b hz)
  rw [Complex.im_mul_ofReal, numerator, Complex.add_im, Complex.ofReal_im, zero_add,
    Complex.mul_I_im, Complex.ofReal_re, ← re_root] at he
  apply pos_of_mul_pos_left _ (Complex.normSq_nonneg (z.sqrt - b * Complex.I))
  rw [he]
  exact mul_pos (mul_pos (by norm_num) hb) (root_pos hz)

theorem angle_diff {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (angle b) z := by
  have h := Complex.differentiableAt_sqrt hz
  have hd : DifferentiableAt ℂ (ratio b) z :=
    (h.add_const _).div (h.sub_const _) (denom_ne b hz)
  exact (hd.clog (Or.inr (ratio_pos hb hz).ne')).const_mul _ |>.div_const _

theorem angle_re (b : ℝ) (z : ℂ) :
    (angle b z).re = (ratio b z).arg / π := by
  simp [angle, Complex.div_ofReal_re, Complex.log_im]

theorem angle_bounds {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (angle b z).re ∈ Set.Icc (0 : ℝ) 1 := by
  rw [angle_re]
  exact ⟨div_nonneg (Complex.arg_nonneg_iff.mpr (ratio_pos hb hz).le) pi_pos.le,
    (div_le_one pi_pos).mpr (Complex.arg_le_pi _)⟩

theorem angle_one (b : ℝ) : (angle b 1).re = 2 * Real.arctan b / π := by
  have he : angle b 1 = ((2 * Real.arctan b / π : ℝ) : ℂ) := by
    simp only [angle, ratio, Complex.sqrt_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_arctan, Complex.arctan]
    ring
  rw [he, Complex.ofReal_re]

theorem angle_limit {b : ℝ} (hb0 : 0 < b) {a : ℝ} (ha : a ≤ 0) (hl : -b ^ 2 < a) :
    Tendsto (fun z => (angle b z).re) (𝓝[Complex.slitPlane] (a : ℂ)) (𝓝 1) := by

  have hc : Continuous (numerator b) := by unfold numerator; fun_prop
  have he : numerator b a = ((-a - b ^ 2 : ℝ) : ℂ) := by
    simp [numerator, abs_of_nonpos ha]
  have harg := Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    (z := numerator b a) (by rw [he, Complex.ofReal_re]; linarith) (by rw [he, Complex.ofReal_im])
  have ht : Tendsto (numerator b) (𝓝[Complex.slitPlane] (a : ℂ))
      (𝓝[{y : ℂ | 0 ≤ y.im}] (numerator b a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    change 0 ≤ (numerator b z).im
    simp only [numerator, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
    positivity
  have hh := (harg.comp ht).div_const π
  rw [div_self pi_ne_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [angle_re, Function.comp_apply, ← ratio_mul b hz,
    Complex.arg_mul_real (Complex.normSq_pos.mpr (denom_ne b hz))]

end
end AnalyticTools.SlitAngle

namespace AnalyticTools.SlitAngle
open Koebe Real Filter Metric
open scoped Topology
noncomputable section

def square (w z : ℂ) : ℂ :=
  1 - (4 * (singleCapacity w : ℂ)) * (rot w z / (1 + rot w z)^2)

theorem square_zero (w : ℂ) : square w 0 = 1 := by simp [square, rot]

theorem interior_ne {w z : ℂ} (hw : 1 < ‖w‖) (hz : z ∈ singleDomain w) :
    1 + rot w z ≠ 0 := by
  have hn : ‖rot w z‖ < 1 := by
    rw [norm_rot (norm_pos_iff.mp (zero_lt_one.trans hw))]
    simpa using hz.1
  intro he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

theorem square_diff {w z : ℂ} (hw : 1 < ‖w‖) (hz : z ∈ singleDomain w) :
    DifferentiableAt ℂ (square w) z := by
  have h := pow_ne_zero 2 (interior_ne hw hz)
  have he := norm_pos_iff.mp (zero_lt_one.trans hw)
  unfold square
  unfold rot at *
  fun_prop

theorem square_slitPlane {w z : ℂ} (hw : 1 < ‖w‖) (hz : z ∈ singleDomain w) :
    square w z ∈ Complex.slitPlane := by
  let u := rot w z
  have hu : ‖u‖ < 1 := by
    rw [show u = rot w z from rfl, norm_rot (norm_pos_iff.mp (zero_lt_one.trans hw))]
    simpa using hz.1
  have hn : 1 + u ≠ 0 := interior_ne hw hz
  have hd := zero_lt_one.trans_le (scale_ge_one w)
  change 1 - (4 * (singleCapacity w : ℂ)) * (u / (1 + u)^2) ∈ _
  by_cases hi : u.im = 0
  · have hq : Q (singleCapacity w) u ∈ Complex.slitPlane := q_slit hw hz
    have hu' : u = (u.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have he : 1 - (4 * (singleCapacity w : ℂ)) * (u / (1 + u)^2) =
        Q (singleCapacity w) u / (1 + u)^2 := by unfold Q; field_simp
    rw [he]
    have hreal : (Q (singleCapacity w) u).im = 0 := by simp [Q, sq, hi]
    have hpos := hq.resolve_right (not_not.mpr hreal)
    have hr0 := (abs_lt.mp ((Complex.abs_re_le_norm u).trans_lt hu)).1
    have hr : 0 < (1 + u.re)^2 := pow_pos (by linarith : 0 < 1 + u.re) 2
    left
    rw [show (1 + u)^2 = (((1 + u.re)^2 : ℝ) : ℂ) by push_cast; rw [← hu'],
      Complex.div_ofReal_re]
    exact div_pos hpos hr
  · right
    have hh : (u / (1 + u)^2).im =
        u.im * (1 - ‖u‖^2) / Complex.normSq ((1 + u)^2) := by
      rw [Complex.div_im, ← sub_div, ← Complex.normSq_eq_norm_sq]
      congr 1
      simp only [sq, Complex.normSq_apply, Complex.add_im, Complex.add_re, Complex.one_im,
        Complex.one_re, Complex.mul_re, Complex.mul_im]
      ring
    have hne := div_ne_zero (mul_ne_zero hi (sub_ne_zero.mpr
      (pow_lt_one₀ (norm_nonneg _) hu (by decide : (2 : ℕ) ≠ 0)).ne'))
      (Complex.normSq_pos.mpr (pow_ne_zero 2 hn)).ne'
    rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, hh]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, mul_zero, sub_zero, add_zero, zero_add, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hd.ne') hne

theorem square_on_radial {w z : ℂ} (hw : 1 < ‖w‖) (hz : z ∈ radial w) :
    ContinuousAt (square w) z ∧ ∃ x : ℝ, square w z = x ∧
      1 - singleCapacity w ≤ x ∧ x ≤ 0 := by
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hz
  have hw0 := zero_lt_one.trans hw
  have hw' := norm_pos_iff.mp hw0
  let u := t * ‖w‖
  have hu : 0 < u := mul_pos ((by positivity : 0 < (‖w‖ ^ 2)⁻¹).trans_le ht) hw0
  have he : rot w ((t : ℂ) * w) = (u : ℂ) := by
    rw [rot, mul_div_cancel_right₀ _ hw', Complex.ofReal_mul]
  have hp : 0 < (1 + u)^2 := by positivity
  have hd := zero_lt_one.trans_le (scale_ge_one w)
  have hne : (1 + rot w ((t : ℂ) * w)) ^ 2 ≠ 0 := by
    rw [he, ← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  refine ⟨?_, 1 - 4 * singleCapacity w * (u / (1 + u)^2), ?_, ?_, ?_⟩
  · unfold square rot at *
    fun_prop
  · unfold square
    rw [he]
    push_cast
    rfl
  · rw [← mul_div_assoc, sub_le_sub_iff_left, div_le_iff₀ hp]
    nlinarith [mul_nonneg hd.le (sq_nonneg (1-u))]
  · rw [← mul_div_assoc, sub_nonpos, le_div_iff₀ hp, singleCapacity_eq hw']
    have ht0 : 1 ≤ t * ‖w‖ ^ 2 := by
      rw [← one_div, div_le_iff₀ (by positivity)] at ht
      exact ht
    have hh := mul_nonneg (sub_nonneg.mpr ht0) (sub_nonneg.mpr ht')
    unfold u
    field_simp
    nlinarith

end
end AnalyticTools.SlitAngle

namespace AnalyticTools

open Metric Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

theorem disk_mean_arc_le {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F (ball 0 1))
    (h : ∀ z ∈ ball (0:ℂ) 1, (F z).re ∈ Set.Icc (0:ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) (hlen : b-a ≤ 2*π)
    (hl : ∀ t ∈ Set.Ioo a b, Tendsto
      (fun r : ℝ => (F ((r : ℂ) * Complex.exp (t*Complex.I))).re) (𝓝[<] 1) (𝓝 1)) :
    (b-a)/(2*π) ≤ (F 0).re := by
  let G := fun r t : ℝ => (F (circleMap 0 r t)).re
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 :=
    (eventually_gt_nhds zero_lt_one |>.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hm {r : ℝ} (hr : r ∈ Ioo 0 1) (t : ℝ) : circleMap 0 r t ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have hc {r : ℝ} (hr : r ∈ Ioo 0 1) : Continuous (fun t => F (circleMap 0 r t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds (hm hr t))).comp
      (by fun_prop : ContinuousAt (circleMap 0 r) t)
  have hg {r : ℝ} (hr : r ∈ Ioo 0 1) : Continuous (G r) :=
    Complex.continuous_re.comp (hc hr)
  have hlim : Tendsto (fun r => ∫ t in a..b, G r t) (𝓝[<] 1) (𝓝 (b-a)) := by
    have H : Tendsto (fun r => ∫ t in a..b, G r t) (𝓝[<] 1)
        (𝓝 (∫ _t in a..b, (1 : ℝ))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (hr.mono fun r hr => (hg hr).aestronglyMeasurable) ?_ intervalIntegrable_const ?_
      · filter_upwards [hr] with r hr
        exact Eventually.of_forall fun t _ => by
          have ht := h _ (hm hr t)
          rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G r t from ht.1)]
          exact ht.2
      · filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ b from ae_iff.mpr (by simp)] with t ht
        rw [uIoc_of_le hab]
        intro hmem
        simpa only [G, circleMap, zero_add] using hl t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    simpa using H
  rw [div_le_iff₀ (by positivity), mul_comm]
  apply le_of_tendsto hlim
  filter_upwards [hr] with r hr
  have hp : Function.Periodic (G r) (2 * π) := fun t => by
    unfold G
    rw [periodic_circleMap]
  have hu : (∫ t in a..b, G r t) ≤ ∫ t in a..a+2*π, G r t :=
    intervalIntegral.integral_mono_interval le_rfl hab (by linarith)
      (Eventually.of_forall fun t => (h _ (hm hr t)).1) ((hg hr).intervalIntegrable _ _)
  rw [hp.intervalIntegral_add_eq a 0, zero_add] at hu
  have hav : circleAverage F 0 r = F 0 :=
    (hf.diffContOnCl_ball (by rw [abs_of_pos hr.1]; exact closedBall_subset_ball hr.2)).circleAverage
  have re := congrArg Complex.re hav
  rw [circleAverage_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at re
  have he : (∫ t in (0:ℝ)..2*π, G r t) = (∫ t in (0:ℝ)..2*π, F (circleMap 0 r t)).re :=
    Complex.reCLM.intervalIntegral_comp_comm ((hc hr).intervalIntegrable _ _)
  rw [← he] at re
  rw [← re, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact hu

open Polynomial Filter Metric Set Real Function SlitAngle
open scoped Topology

theorem tendsto_at_set {U K : Set ℂ} {g : ℂ → ℝ} {a : ℝ}
    (h : ∀ x ∈ K, Tendsto g (𝓝[U] x) (𝓝 a)) {L : Filter ℝ} {p : ℝ → ℂ}
    (hp : ∀ᶠ t in L, p t ∈ U)
    (hk : ∀ V : Set ℂ, IsOpen V → K ⊆ V → ∀ᶠ t in L, p t ∈ V) :
    Tendsto (fun t => g (p t)) L (𝓝 a) := by
  intro W hW
  let V := {z : ℂ | z ∈ U → g z ∈ W}
  have hv : K ⊆ interior V := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    exact eventually_nhdsWithin_iff.mp ((h x hx).eventually (show ∀ᶠ y in 𝓝 a, y ∈ W from hW))
  exact (hp.and (hk _ isOpen_interior hv)).mono fun _ ht => (interior_subset ht.2) ht.1

theorem slit_interval_bound {P : SlitTips} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (slitDomain P))
    (hb : BijOn f (slitDomain P) (ball 0 1)) (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    {w : ℂ} (hw : w ∈ P.tips) {a b : ℝ} (hab : a ≤ b) (hlen : b-a ≤ 2*π)
    (h : ∀ t ∈ Set.Ioo a b, ∀ V : Set ℂ, IsOpen V → radial w ⊆ V →
      ∀ᶠ r : ℝ in 𝓝[<] 1, Function.invFunOn f (slitDomain P)
        ((r : ℂ) * Complex.exp (t*Complex.I)) ∈ V) :
    (b-a)/(2*π) ≤ singleMeasure w := by
  let p := Function.invFunOn f (slitDomain P)
  have hw1 := P.norm_tip hw
  have hp : DifferentiableOn ℂ p (ball 0 1) :=
    LeanEval.HoloInverse.differentiableOn_invFunOn (isOpen_slitDomain P)
      (slitDomain_simplyConnected P).isPathConnected.isConnected.isPreconnected
      isOpen_ball hf hb (zero_mem_slitDomain P) hd
  have hp0 : p 0 = 0 := by
    simpa only [h0] using hb.injOn.leftInvOn_invFunOn (zero_mem_slitDomain P)
  have pm : ∀ z ∈ ball (0 : ℂ) 1, p z ∈ singleDomain w :=
    fun _ hz => slitDomain_subset_singleDomain hw (hb.surjOn.mapsTo_invFunOn hz)
  let s := Real.sinh (Real.log ‖w‖ / 2)
  have hs : 0 ≤ s := Real.sinh_nonneg_iff.mpr (by linarith [Real.log_pos hw1])
  have hs2 : s ^ 2 = singleCapacity w - 1 := by
    unfold s singleCapacity
    rw [Real.sinh_sq]
  have hc : Continuous (fun d : ℝ => 2 * Real.arctan d / π) := by fun_prop
  change _ ≤ 2 * Real.arctan s / π
  apply ge_of_tendsto (hc.continuousWithinAt (x := s) (s := Set.Ioi s))
  filter_upwards [self_mem_nhdsWithin] with d hd'
  change s < d at hd'
  have hd0 := hs.trans_lt hd'
  let F := fun z => angle d (square w (p z))
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    intro z hz
    exact ((angle_diff hd0 (square_slitPlane hw1 (pm z hz))).comp _ (square_diff hw1
      (pm z hz))).comp_differentiableWithinAt _ (hp z hz)
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, (F z).re ∈ Set.Icc (0 : ℝ) 1 :=
    fun z hz => angle_bounds hd0 (square_slitPlane hw1 (pm z hz))
  have hlim : ∀ x ∈ radial w, Tendsto (fun z => (angle d (square w z)).re)
      (𝓝[singleDomain w] x) (𝓝 1) := by
    intro x hx
    obtain ⟨hc', y, hy, hl, hu⟩ := square_on_radial hw1 hx
    have hsq : -d^2 < y := by linarith [pow_lt_pow_left₀ hd' hs (by decide : (2 : ℕ) ≠ 0)]
    apply (angle_limit hd0 hu hsq).comp
    rw [← hy]
    exact tendsto_nhdsWithin_iff.mpr ⟨hc'.continuousWithinAt,
      eventually_of_mem self_mem_nhdsWithin fun z hz => square_slitPlane hw1 hz⟩
  have hF0 : (F 0).re = 2 * Real.arctan d / π := by unfold F; rw [hp0, square_zero, angle_one]
  rw [← hF0]
  refine disk_mean_arc_le hF hbound hab hlen ?_
  intro t ht
  apply tendsto_at_set hlim _ (h t ht)
  filter_upwards [(lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with r hr hrr
  apply pm
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  exact hrr

open Polynomial Filter Metric Set Real Function

theorem slit_turn_bound {P : SlitTips} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (slitDomain P))
    (hb : BijOn f (slitDomain P) (ball 0 1)) (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    {w : ℂ} (hw : w ∈ P.tips) {a b : ℝ} (hab : a ≤ b) (hlen : b-a ≤ 1)
    (h : ∀ t ∈ Set.Ioo a b, ∀ V : Set ℂ, IsOpen V → radial w ⊆ V →
      ∀ᶠ r : ℝ in 𝓝[<] 1, Function.invFunOn f (slitDomain P) ((r : ℂ) * rayPoint t) ∈ V) :
    b - a ≤ singleMeasure w := by
  have hp := Real.two_pi_pos
  have he : b - a = (2 * π * b - 2 * π * a) / (2 * π) := by
    rw [← mul_sub, mul_div_cancel_left₀ _ hp.ne']
  rw [he]
  refine slit_interval_bound hf hb h0 hd hw (mul_le_mul_of_nonneg_left hab hp.le)
    (by rw [← mul_sub]; exact mul_le_of_le_one_right hp.le hlen) ?_
  intro t ht V ho hv
  have hmem : t / (2 * π) ∈ Ioo a b := by
    exact ⟨(lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact ht.1),
      (div_lt_iff₀ hp).mpr (by rw [mul_comm]; exact ht.2)⟩
  simpa only [rayPoint, mul_div_cancel₀ _ hp.ne'] using h _ hmem V ho hv

open Polynomial Filter Metric Set Real Function PolarMap

theorem slit_turn_bound_of_level {P : SlitTips} {f : ℂ → ℂ} (m : PolarMap (slitDomain P) f)
    {s a b : ℝ} (hs : ¬ Regular P s) (hab : a ≤ b) (hlen : b-a ≤ 1)
    (h : ∀ t ∈ Ioo a b, Tendsto (fun r => level (slitDomain P) f r t) (𝓝[<] 1) (𝓝 s)) :
    ∃ w ∈ P.tips, OnRay w s ∧ b-a ≤ singleMeasure w := by
  unfold Regular at hs
  push Not at hs
  obtain ⟨w, hw, hws, hmax⟩ := maximal_ray hs
  refine ⟨w, hw, hws, slit_turn_bound m.diff m.bij m.fixed m.ne hw hab hlen ?_⟩
  intro t ht V ho hv
  let z := fun r => point (slitDomain P) f r t
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Ioo 0 1 :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hz : ∀ᶠ r in 𝓝[<] 1, z r ∈ slitDomain P := hr.mono fun r hr => m.point_mem hr t
  have hn : Tendsto (fun r => ‖f (z r)‖) (𝓝[<] 1) (𝓝 1) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hr.mono fun r hr => (m.point_norm hr t).symm)
  refine slit_cluster_eventually m.diff m.bij hz hn ho ?_
  intro x hx l hl hne htx
  apply hv
  apply hmax x hx
  have ht' := (Complex.continuous_ofReal.continuousAt.tendsto.comp htx.norm).mul
    (rayPoint_cont.continuousAt.tendsto.comp ((h t ht).mono_left hl))
  exact tendsto_nhds_unique_of_eventuallyEq htx ht'
    ((hr.filter_mono hl).mono fun r hr => m.point_ray hr t)

end
end AnalyticTools

namespace AnalyticTools.PolarMap
open Set Metric Filter Function Real Polynomial
open scoped ComplexConjugate Topology
noncomputable section

variable {P : SlitTips} {f : ℂ → ℂ} (m : PolarMap (slitDomain P) f)
variable {A : AngularLabels P}

private theorem regular_between {a b : ℝ} (h : a < b) :
    ∃ x ∈ Ioo a b, Regular P x := by
  obtain ⟨x, hx, hr⟩ := (regular_dense P).inter_open_nonempty (Ioo a b) isOpen_Ioo
    (nonempty_Ioo.mpr h)
  exact ⟨x, hx, hr⟩

include m

theorem level_limit_at_jump
    (hl : ∀ t, IsLUB (boundaryAngle P f '' {s | Regular P s ∧ s < t}) (A.left t))
    (hr : ∀ t, IsGLB (boundaryAngle P f '' {s | Regular P s ∧ t < s}) (A.right t))
    {t u : ℝ} (hu : u ∈ Ioo (A.left t) (A.right t)) :
    Tendsto (fun r => level (slitDomain P) f r u) (𝓝[<] 1) (𝓝 t) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s, ⟨hs, hs'⟩, hreg⟩ := regular_between (P := P) ha
    have hlt : boundaryAngle P f s < u :=
      lt_of_le_of_lt ((hl t).1 ⟨s, ⟨hreg, hs'⟩, rfl⟩) hu.1
    filter_upwards [eventually_radius, (m.along_limit hreg).eventually (gt_mem_nhds hlt)] with r h h'
    exact hs.trans ((m.level_along h s) ▸ (m.level_strict h h') :
      s < level (slitDomain P) f r u)
  · intro a ha
    obtain ⟨s, ⟨hs, hs'⟩, hreg⟩ := regular_between (P := P) ha
    have hlt : u < boundaryAngle P f s :=
      lt_of_lt_of_le hu.2 ((hr t).1 ⟨s, ⟨hreg, hs⟩, rfl⟩)
    filter_upwards [eventually_radius, (m.along_limit hreg).eventually (lt_mem_nhds hlt)] with r h h'
    exact lt_trans (show level (slitDomain P) f r u < s by
      rw [← m.level_along h s]; exact m.level_strict h h') hs'

theorem lifted_landing
    (hl : ∀ t, IsLUB (boundaryAngle P f '' {s | Regular P s ∧ s < t}) (A.left t))
    (hr : ∀ t, IsGLB (boundaryAngle P f '' {s | Regular P s ∧ t < s}) (A.right t))
    {x : ℂ} (hx : ‖x‖ ≥ 1 ∨ x ∈ radialCuts P) {t : ℝ} (ht : OnRay x t)
    {V : Set ℂ} (ho : IsOpen V) (hv : ∀ u ∈ Icc (A.left t) (A.right t), rayPoint u ∈ V) :
    ∀ᶠ z in 𝓝[slitDomain P] x, f z ∈ V := by
  refine forward_landing m.diff m.bij hx ht ho hv ?_
  intro s hs hs'
  let u := fun z => s z + correction f z
  have hray : ∀ᶠ z in 𝓝[slitDomain P] x, OnRay (f z) (u z) := by
    filter_upwards [hs'] with z hz
    have he := onRay_mul hz (onRay_arg (dslope f 0 z))
    rw [m.eval_dslope] at he
    exact he
  refine ⟨u, hray, Eventually.of_forall (fun z => ?_), ?_⟩
  · unfold u correction
    rw [add_sub_cancel_left]
    exact turnArg_bound _
  intro l hle hn v hlim
  have hfront : x ∈ frontier (slitDomain P) := by
    have hne := hn.mono hle
    refine ⟨mem_closure_iff_nhdsWithin_neBot.mpr hne, ?_⟩
    intro hi
    have h := interior_subset hi
    exact hx.elim (fun h' => h'.not_gt (mem_ball_zero_iff.mp h.1)) h.2
  have hnorm := (disk_map_boundary m.isOpen m.diff m.bij hfront).mono_left hle
  have hmem : ∀ᶠ z in l, z ∈ slitDomain P := hle self_mem_nhdsWithin
  have htend : Tendsto (fun z => ‖f z‖) l (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnorm, hmem.mono fun _ h => mem_ball_zero_iff.mp (m.bij.mapsTo h)⟩
  have he : ∀ᶠ z in l, u z = alongLevel P f ‖f z‖ (s z) := by
    filter_upwards [hmem, hray.filter_mono hle, htend.eventually eventually_radius] with z hz hz' h
    apply (m.level_strict h).injective
    rw [m.level_along h]
    have hp : point (slitDomain P) f ‖f z‖ (u z) = z := by
      change f z = (‖f z‖ : ℂ) * rayPoint (u z) at hz'
      unfold point
      rw [← hz']
      exact m.bij.injOn.leftInvOn_invFunOn hz
    rw [level, hp]
    unfold u correction
    ring
  constructor
  · apply (hl t).2
    rintro _ ⟨a, ⟨ha, hat⟩, rfl⟩
    refine le_of_tendsto_of_tendsto ((m.along_limit ha).comp htend) hlim ?_
    filter_upwards [he, htend.eventually eventually_radius,
      (hs.mono_left hle).eventually (lt_mem_nhds hat)] with z hz h h'
    rw [hz]
    apply (m.level_strict h).le_iff_le.mp
    simp only [comp_apply, m.level_along h]
    exact le_of_lt h'
  · apply (hr t).2
    rintro _ ⟨a, ⟨ha, hat⟩, rfl⟩
    refine le_of_tendsto_of_tendsto hlim ((m.along_limit ha).comp htend) ?_
    filter_upwards [he, htend.eventually eventually_radius,
      (hs.mono_left hle).eventually (gt_mem_nhds hat)] with z hz h h'
    rw [hz]
    apply (m.level_strict h).le_iff_le.mp
    simp only [comp_apply, m.level_along h]
    exact le_of_lt h'

theorem analytic_labels :
    ∃ A : AngularLabels P,
      (∀ t, A.left t < A.right t → ∃ w ∈ P.tips, OnRay w t ∧
        A.right t - A.left t ≤ singleMeasure w) ∧
      ∀ x : ℂ, ‖x‖ ≥ 1 ∨ x ∈ radialCuts P → ∀ t, OnRay x t →
        ∀ V : Set ℂ, IsOpen V → (∀ u ∈ Icc (A.left t) (A.right t), rayPoint u ∈ V) →
          ∀ᶠ z in 𝓝[slitDomain P] x, f z ∈ V := by
  obtain ⟨A, hl, hr⟩ := complete_labels (P := P) (boundaryAngle P f)
    (fun _ _ => m.boundary_mono) (fun _ => m.boundary_cont)
    (fun _ => boundary_shift) (fun _ => m.boundary_reflect)
  refine ⟨A, ?_, fun _ hx _ ht _ ho hv => m.lifted_landing hl hr hx ht ho hv⟩
  intro t h
  have hs : ¬ Regular P t := fun ht => h.ne (A.noJump t ht)
  have hlen := A.mono (show t < t+1 by linarith)
  rw [A.shiftL] at hlen
  exact slit_turn_bound_of_level m hs h.le (by linarith) (fun _ => m.level_limit_at_jump hl hr)

end
end AnalyticTools.PolarMap

namespace AnalyticTools.AngularLabels
open Set
noncomputable section

variable {P : SlitTips} (A : AngularLabels P)

theorem right_reflect (t : ℝ) : A.right (1-t) = 1 - A.left t := by
  rw [show 1-t = -t+1 by ring, A.shiftR]
  have h := A.reflect (-t)
  rw [neg_neg] at h
  linarith

theorem left_reflect (t : ℝ) : A.left (1-t) = 1 - A.right t := by
  rw [show 1-t = -t+1 by ring, A.shiftL, A.reflect]; ring

theorem bounds (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    A.left 0 ≤ A.left t ∧ 0 ≤ A.right t ∧ A.right t ≤ A.left 0 + 1 := by
  have hz := A.reflect 0
  rw [neg_zero] at hz
  have hu := A.mono (show t < 0 + 1 by simpa using ht.2)
  rw [A.shiftL] at hu
  rcases ht.1.eq_or_lt with h | h
  · subst t; exact ⟨le_rfl, by linarith [A.ordered 0], hu⟩
  exact ⟨(A.ordered 0).trans (A.mono h),
    by linarith [A.ordered 0, A.mono h, A.ordered t], hu⟩

theorem translate (f : ℝ → ℝ) (hs : ∀ t, f (t+1) = f t + 1) (t : ℝ) (n : ℤ) :
    f (t+n) = f t + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hs, ih, add_assoc]
  | pred n ih =>
    push_cast
    have h := hs (t + ((-↑n : ℝ) - 1))
    rw [show t + ((-↑n : ℝ) - 1) + 1 = t + -↑n by ring] at h
    push_cast at ih
    linarith

end
end AnalyticTools.AngularLabels
