import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Order.CompletePartialOrder
import AnalyticTools.Capacity.Capacity
import AnalyticTools.SlitDisc.SlitMap

namespace AnalyticTools.Koebe
noncomputable section

def rot (w z : ℂ) := z / w * ‖w‖

def Q (D : ℝ) (z : ℂ) := (1 + z) ^ 2 - 4 * (D : ℂ) * z

def root (D : ℝ) (z : ℂ) := Complex.exp (Complex.log (Q D z) / 2)

def test (D : ℝ) (z : ℂ) := (1 + z + root D z) ^ 2 / (4 * (D : ℂ))

def middle (D : ℝ) (z : ℂ) := ‖1 + z‖ ^ 2 + ‖Q D z‖

def majorant (D : ℝ) (z : ℂ) :=
  (middle D z + Real.sqrt (middle D z ^ 2 - (4 * D * ‖z‖) ^ 2)) / (4 * D)

theorem majorant_continuous (D : ℝ) : Continuous (majorant D) := by
  unfold majorant middle Q
  fun_prop

theorem norm_rot {w : ℂ} (hw : w ≠ 0) (z : ℂ) : ‖rot w z‖ = ‖z‖ := by
  rw [rot, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]

theorem test_zero {D : ℝ} (hd : 0 < D) : ‖test D 0‖ = D⁻¹ := by
  have he : test D 0 = (D : ℂ)⁻¹ := by
    simp [test, root, Q]
    <;> field_simp
    <;> ring
  rw [he, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]

private theorem root_sq {D : ℝ} {z : ℂ} (hq : Q D z ∈ Complex.slitPlane) :
    root D z ^ 2 = Q D z := by
  rw [root, sq, ← Complex.exp_add, add_halves, Complex.exp_log (Complex.slitPlane_ne_zero hq)]

private theorem test_data {D : ℝ} (hd : 0 < D) {z : ℂ} (hq : Q D z ∈ Complex.slitPlane) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ‖test D z‖ = a / (4 * D) ∧
      a + b = 2 * middle D z ∧ a * b = (4 * D * ‖z‖) ^ 2 := by
  refine ⟨‖1 + z + root D z‖ ^ 2, ‖1 + z - root D z‖ ^ 2, by positivity, by positivity, ?_, ?_, ?_⟩
  · simp [test, norm_pow, abs_of_pos hd]
  · rw [parallelogram_law_with_norm ℂ, ← norm_pow (root D z), root_sq hq]
    rfl
  · rw [← mul_pow, ← norm_mul, ← sq_sub_sq, root_sq hq, Q, sub_sub_cancel]
    simp [abs_of_pos hd]

theorem test_majorant {D : ℝ} (hd : 0 < D) {z : ℂ} (hq : Q D z ∈ Complex.slitPlane) :
    ‖test D z‖ ≤ majorant D z := by
  obtain ⟨a, b, _, _, he, hl, hp⟩ := test_data hd hq
  rw [he, majorant, ← hp, show middle D z ^ 2 - a * b = (a - middle D z) ^ 2 by
    nlinarith [congrArg (fun x => a * x) hl], Real.sqrt_sq_eq_abs]
  exact div_le_div_of_nonneg_right (by linarith [le_abs_self (a - middle D z)]) (by positivity)

theorem test_bound {D : ℝ} (hd : 1 ≤ D) {z : ℂ} (hz : ‖z‖ < 1)
    (hq : Q D z ∈ Complex.slitPlane) : ‖test D z‖ ≤ 1 := by
  have hd0 := zero_lt_one.trans_le hd
  obtain ⟨a, b, ha, hb, he, hl, hp⟩ := test_data hd0 hq
  have hq' : ‖Q D z‖ ≤ ‖1 - z‖ ^ 2 + 4 * (D - 1) * ‖z‖ := by
    rw [show Q D z = (1 - z) ^ 2 - 4 * ((D - 1 : ℝ) : ℂ) * z by unfold Q; push_cast; ring]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_pow, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hd)]
    simp
  have hpara := parallelogram_law_with_norm ℂ (1 : ℂ) z
  rw [norm_one] at hpara
  unfold middle at hl
  have hu : a + b ≤ 4 * D * (1 + ‖z‖ ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg (1 - ‖z‖))]
  rw [he, div_le_one (by positivity)]
  by_contra! h
  have hb' : b < 4 * D := by nlinarith [mul_pos hd0 (sub_pos.mpr
    (pow_lt_one₀ (norm_nonneg z) hz (by decide : 2 ≠ 0)))]
  have hs := mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr hb')
  nlinarith [mul_le_mul_of_nonneg_left hu hd0.le]

end
end AnalyticTools.Koebe

namespace AnalyticTools
open Filter Metric
open scoped Topology
noncomputable section

namespace Koebe

variable {w : ℂ}

theorem scale_ge_one (w : ℂ) : 1 ≤ singleCapacity w :=
  one_le_pow₀ (Real.one_le_cosh _)

private theorem q_factor (hw : w ≠ 0) (x : ℝ) :
    (1 + x) ^ 2 - 4 * singleCapacity w * x = (1 - ‖w‖ * x) * (1 - x / ‖w‖) := by
  rw [singleCapacity_eq hw]
  have := norm_pos_iff.mpr hw
  field_simp
  ring

private theorem q_real (D x : ℝ) :
    Q D x = (((1 + x) ^ 2 - 4 * D * x : ℝ) : ℂ) := by
  unfold Q
  push_cast
  rfl

theorem q_slit (hw : 1 < ‖w‖) {z : ℂ} (hz : z ∈ singleDomain w) :
    Q (singleCapacity w) (rot w z) ∈ Complex.slitPlane := by
  have hw0 := zero_lt_one.trans hw
  have hw' := norm_pos_iff.mp hw0
  let u := rot w z
  have hu : ‖u‖ < 1 := by
    rw [show u = rot w z from rfl, norm_rot hw']
    simpa using hz.1
  have hr := (Complex.re_le_norm u).trans_lt hu
  by_cases him : u.im = 0
  · have he : u = (u.re : ℂ) := by apply Complex.ext <;> simp [him]
    have hlt : ‖w‖ * u.re < 1 := by
      by_contra! h
      apply hz.2
      refine ⟨u.re / ‖w‖, ⟨?_, (div_le_one hw0).mpr (hr.trans hw).le⟩, ?_⟩
      · rw [← one_div, div_le_div_iff₀ (by positivity) hw0]
        nlinarith [mul_le_mul_of_nonneg_left h hw0.le]
      · change ((u.re / ‖w‖ : ℝ) : ℂ) * w = z
        rw [Complex.ofReal_div, ← he]
        unfold u rot
        have hne : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
        field_simp
    change Q _ u ∈ _
    rw [he, q_real, Complex.ofReal_mem_slitPlane, q_factor hw']
    exact mul_pos (sub_pos.mpr hlt) (sub_pos.mpr ((div_lt_one hw0).mpr (hr.trans hw)))
  · apply Or.inr
    change (Q (singleCapacity w) u).im ≠ 0
    have hc := scale_ge_one w
    have he : (Q (singleCapacity w) u).im = u.im * (2 * (1 + u.re) - 4 * singleCapacity w) := by
      simp [Q, sq]
      <;> ring
    rw [he]
    exact mul_ne_zero him (by linarith)

theorem majorant_slit (hw : 1 < ‖w‖) {z : ℂ} (hz : z ∈ radial w) (hz' : ‖z‖ < 1) :
    majorant (singleCapacity w) (rot w z) = ‖z‖ := by
  have hw0 := zero_lt_one.trans hw
  have hw' := norm_pos_iff.mp hw0
  obtain ⟨t, ⟨ht, _⟩, rfl⟩ := hz
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ (‖w‖ ^ 2)⁻¹).trans ht
  have he : rot w ((t : ℂ) * w) = ((t * ‖w‖ : ℝ) : ℂ) := by
    rw [rot, mul_div_cancel_right₀ _ hw', Complex.ofReal_mul]
  have hn : ‖(t : ℂ) * w‖ = t * ‖w‖ := by simp [abs_of_nonneg ht0]
  rw [hn] at hz'
  have hmin : 1 ≤ t * ‖w‖ ^ 2 := by
    rw [← one_div, div_le_iff₀ (by positivity)] at ht
    exact ht
  have hq : (1 + t * ‖w‖) ^ 2 - 4 * singleCapacity w * (t * ‖w‖) ≤ 0 := by
    rw [q_factor hw']
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith)
      (sub_nonneg.mpr ((div_le_one hw0).mpr (hz'.trans hw).le))
  have hm : middle (singleCapacity w) (rot w ((t : ℂ) * w)) =
      4 * singleCapacity w * (t * ‖w‖) := by
    rw [middle, he, q_real, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_of_nonpos hq]
    ring
  have hd := zero_lt_one.trans_le (scale_ge_one w)
  rw [majorant, hm, norm_rot hw', hn, sub_self, Real.sqrt_zero, add_zero]
  field_simp

end Koebe

open Koebe

theorem singleBarrier_exists {w : ℂ} (hw : 1 < ‖w‖) : Nonempty (SingleBarrier w) := by
  have hw' := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hc := scale_ge_one w
  have hd := zero_lt_one.trans_le hc
  have hb (z : ℂ) (hz : z ∈ singleDomain w) : ‖test (singleCapacity w) (rot w z)‖ ≤ 1 :=
    test_bound hc (by rw [norm_rot hw']; simpa using hz.1) (q_slit hw hz)
  refine ⟨⟨fun z => test (singleCapacity w) (rot w z), ?_, ?_, hb, ?_⟩⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    have hq := q_slit hw hz
    have hdiff : DifferentiableAt ℂ (fun y => Q (singleCapacity w) (rot w y)) z := by
      unfold Q rot
      fun_prop
    have hlog := hdiff.clog hq
    have hrot : DifferentiableAt ℂ (rot w) z := by unfold rot; fun_prop
    unfold test root
    fun_prop (disch := assumption)
  · simpa [rot] using test_zero hd
  · intro x hx b hxb
    by_cases h : ‖x‖ < 1
    · have hrad : x ∈ radial w := by
        by_contra he
        exact hx.2 (by rw [(isOpen_singleDomain w).interior_eq]; exact ⟨by simpa using h, he⟩)
      have hcont : Continuous (fun z => majorant (singleCapacity w) (rot w z)) :=
        (majorant_continuous _).comp (by unfold rot; fun_prop)
      have he := (majorant_slit hw hrad h).trans_lt hxb
      filter_upwards [self_mem_nhdsWithin,
        (hcont.continuousAt.eventually (gt_mem_nhds he)).filter_mono nhdsWithin_le_nhds] with z hz hz'
      exact (test_majorant hd (q_slit hw hz)).trans_lt hz'
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hb z hz).trans_lt ((le_of_not_gt h).trans_lt hxb)

open Polynomial Filter Metric Set
open scoped Topology

theorem slit_product {P : SlitTips} (h : ∀ w ∈ P.tips, Nonempty (SingleBarrier w)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (slitDomain P) ∧
      ‖F 0‖ = ((P.tips).map singleCapacity).prod⁻¹ ∧
      ∀ x ∈ frontier (slitDomain P), ∀ b : ℝ, ‖x‖ < b →
        ∀ᶠ z in 𝓝[slitDomain P] x, ‖F z‖ < b := by
  obtain ⟨F, hd, he, hb, hf⟩ := barriers_product
    (fun _ hw => slitDomain_subset_singleDomain hw) h
  refine ⟨F, hd, he, ?_⟩
  intro x hx b hxb
  by_cases hball : ‖x‖ < 1
  · have hm : x ∈ radialCuts P := by
      by_contra hn
      exact hx.2 (subset_interior_iff_isOpen.mpr (isOpen_slitDomain P) ⟨mem_ball_zero_iff.mpr hball, hn⟩)
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hm
    have hfx : x ∈ frontier (singleDomain w) :=
      ⟨closure_mono (slitDomain_subset_singleDomain hw) hx.1,
        fun h' => (interior_subset h').2 hxw⟩
    exact hf w hw x hfx b hxb
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hb z hz).trans_lt ((le_of_not_gt hball).trans_lt hxb)

theorem slit_scale_le {P : SlitTips} (h : ∀ w ∈ P.tips, Nonempty (SingleBarrier w))
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (slitDomain P))
    (hb : ∀ z ∈ slitDomain P, ‖z * g z‖ ≤ 1) :
    ‖g 0‖ ≤ ((P.tips).map singleCapacity).prod := by
  obtain ⟨F, hd, he, hf⟩ := slit_product h
  have hh : ‖g 0 * F 0‖ ≤ 1 := by
    refine norm_le_of_boundary_eventually (isOpen_slitDomain P)
      ((isBounded_ball (x := (0 : ℂ)) (r := 1)).subset (show slitDomain P ⊆ ball 0 1 from fun _ hz => hz.1)) (hg.mul hd) ?_ (zero_mem_slitDomain P)
    intro x hx c hc
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx.2 (subset_interior_iff_isOpen.mpr (isOpen_slitDomain P) (zero_mem_slitDomain P))
    have hc' : 0 < c := zero_lt_one.trans hc
    obtain ⟨b, hb', hb''⟩ := exists_between (lt_mul_of_one_lt_left (norm_pos_iff.mpr hx0) hc)
    have ht : ∀ᶠ z in 𝓝 x, b < c * ‖z‖ :=
      (continuous_const.mul continuous_norm).continuousAt.eventually (lt_mem_nhds hb'')
    filter_upwards [self_mem_nhdsWithin, hf x hx b hb', ht.filter_mono nhdsWithin_le_nhds]
      with z hz hsmall hbig
    have hz0 : 0 < ‖z‖ := pos_of_mul_pos_right
      ((norm_nonneg x).trans_lt (hb'.trans hbig)) hc'.le
    apply lt_of_mul_lt_mul_left _ hz0.le
    rw [Pi.mul_apply, ← norm_mul, ← mul_assoc, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb z hz)).trans_lt
      ((hsmall.trans hbig).trans_eq (mul_comm _ _))
  have hp : 0 < ((P.tips).map singleCapacity).prod := by
    apply Multiset.prod_pos
    intro x hx
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hx
    exact pow_pos (Real.cosh_pos _) _
  rw [norm_mul, he, ← div_eq_mul_inv, div_le_one hp] at hh
  exact hh

theorem slit_scale_le_deriv {P : SlitTips} (h : ∀ w ∈ P.tips, Nonempty (SingleBarrier w))
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (slitDomain P))
    (hm : MapsTo f (slitDomain P) (ball 0 1)) (h0 : f 0 = 0) :
    ‖deriv f 0‖ ≤ ((P.tips).map singleCapacity).prod := by
  rw [← dslope_same]
  refine slit_scale_le h ((Complex.differentiableOn_dslope
    ((isOpen_slitDomain P).mem_nhds (zero_mem_slitDomain P))).mpr hf) ?_
  intro z hz
  have he : z * dslope f 0 z = f z := by simpa [h0] using sub_smul_dslope f 0 z
  rw [he]
  exact (mem_ball_zero_iff.mp (hm hz)).le

theorem slit_deriv_bound {P : SlitTips} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (slitDomain P))
    (hm : MapsTo f (slitDomain P) (ball 0 1)) (h0 : f 0 = 0) :
    ‖deriv f 0‖ ≤ ((P.tips).map singleCapacity).prod :=
  slit_scale_le_deriv (fun _ hw => singleBarrier_exists (P.norm_tip hw)) hf hm h0

open Filter Metric Set
open scoped Topology ComplexConjugate

theorem disk_map_compare {U : Set ℂ} (ho : IsOpen U) (hu : Bornology.IsBounded U)
    (hz : 0 ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hb : BijOn f U (ball 0 1)) (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hg0 : g 0 = 0)
    (hgb : ∀ z ∈ U, ‖g z‖ ≤ 1) {z : ℂ} (h : z ∈ U) : ‖g z‖ ≤ ‖f z‖ := by
  let q := dslope g 0 / dslope f 0
  have he (x : ℂ) : x * dslope f 0 x = f x := by simpa [h0] using sub_smul_dslope f 0 x
  have he' (x : ℂ) : x * dslope g 0 x = g x := by simpa [hg0] using sub_smul_dslope g 0 x
  have hn : ∀ x ∈ U, dslope f 0 x ≠ 0 := by
    intro x hx h'
    have hfx : f x = f 0 := by rw [← he, h', mul_zero, h0]
    obtain rfl := hb.injOn hx hz hfx
    exact hd ((dslope_same _ _).symm.trans h')
  have hq : DifferentiableOn ℂ q U :=
    ((Complex.differentiableOn_dslope (ho.mem_nhds hz)).mpr hg).div
      ((Complex.differentiableOn_dslope (ho.mem_nhds hz)).mpr hf) hn
  have hmul (x : ℂ) (hx : x ∈ U) : ‖q x‖ * ‖f x‖ = ‖g x‖ := by
    rw [← norm_mul, ← he, ← he', show q x = dslope g 0 x / dslope f 0 x from rfl,
      mul_left_comm, div_mul_cancel₀ _ (hn x hx)]
  have hq1 : ‖q z‖ ≤ 1 := by
    refine norm_le_of_boundary_eventually ho hu hq ?_ h
    intro x hx c hc
    have hc0 := zero_lt_one.trans hc
    have ht := (disk_map_boundary ho hf hb hx).eventually
      (lt_mem_nhds ((div_lt_one hc0).mpr hc))
    filter_upwards [self_mem_nhdsWithin, ht] with y hy hy'
    have hpos := (div_pos one_pos hc0).trans hy'
    apply lt_of_mul_lt_mul_right _ hpos.le
    rw [hmul y hy]
    exact (hgb y hy).trans_lt (((div_lt_iff₀ hc0).mp hy').trans_eq (mul_comm _ _))
  rw [← hmul z h]
  exact mul_le_of_le_one_left (norm_nonneg _) hq1

theorem disk_map_norm_ge {U : Set ℂ} (ho : IsOpen U) (hu : U ⊆ ball 0 1) (hz : 0 ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) {z : ℂ} (h : z ∈ U) : ‖z‖ ≤ ‖f z‖ :=
  disk_map_compare ho (isBounded_ball.subset hu) hz hf hb h0 hd (g := id)
    differentiableOn_id rfl (fun _ hw => (mem_ball_zero_iff.mp (hu hw)).le) h

private theorem disk_quotient_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖a - b‖ < ‖1 - conj b * a‖ := by
  have hpos := mul_pos
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg a) ha (by decide : (2 : ℕ) ≠ 0)))
    (sub_pos.mpr (pow_lt_one₀ (norm_nonneg b) hb (by decide : (2 : ℕ) ≠ 0)))
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.normSq_sub, one_mul, Complex.conj_re, mul_comm (conj b) a]
  simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, norm_one]
  nlinarith

theorem disk_deriv_bound {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hb : MapsTo f U (ball 0 1)) (hlo : ∀ z ∈ U, ‖z‖ ≤ ‖f z‖)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ = 1) (hr : 0 < r)
    (hu : ball x r ∩ ball 0 1 ⊆ U) {z : ℂ} (hz : z ∈ ball x (r / 2) ∩ ball 0 1) :
    ‖deriv f z‖ ≤ 2 := by
  have hzx : dist z x < r / 2 := hz.1
  have hz0 := mem_ball_zero_iff.mp hz.2
  have hR : 0 < 1 - ‖z‖ := sub_pos.mpr hz0
  have hRr : 1 - ‖z‖ < r / 2 := by
    have := norm_sub_norm_le x z
    rw [hx, ← dist_eq_norm, dist_comm] at this
    exact this.trans_lt hzx
  have hzu : ball z (1 - ‖z‖) ⊆ U := by
    intro w hw
    have hdz : dist w z < 1 - ‖z‖ := hw
    apply hu
    constructor
    · exact (dist_triangle w z x).trans_lt (by linarith)
    · apply mem_ball_zero_iff.mpr
      exact (norm_le_norm_sub_add w z).trans_lt (by rw [← dist_eq_norm]; linarith)
  have hzU := hzu (mem_ball_self hR)
  have hft := mem_ball_zero_iff.mp (hb hzU)
  let g (w : ℂ) := (f w - f z) / (1 - conj (f z) * f w)
  have hne (w : ℂ) (hw : w ∈ ball z (1 - ‖z‖)) : 1 - conj (f z) * f w ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (disk_quotient_lt (mem_ball_zero_iff.mp (hb (hzu hw))) hft))
  have hg : DifferentiableOn ℂ g (ball z (1 - ‖z‖)) := by
    have hf' := hf.mono hzu
    exact (hf'.sub_const _).div (differentiableOn_const _ |>.sub (hf'.const_mul _)) hne
  have hm : MapsTo g (ball z (1 - ‖z‖)) (closedBall (g z) 1) := by
    intro w hw
    rw [show g z = 0 by simp [g], mem_closedBall_zero_iff]
    unfold g
    rw [norm_div]
    exact ((div_lt_one (norm_pos_iff.mpr (hne w hw))).mpr
      (disk_quotient_lt (mem_ball_zero_iff.mp (hb (hzu hw))) hft)).le
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball hg hm hR
  have hd := (hf.mono hzu).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hne' := hne z (mem_ball_self hR)
  have he : deriv g z = deriv f z / (1 - conj (f z) * f z) := by
    have hden : DifferentiableAt ℂ (fun w => 1 - conj (f z) * f w) z := by fun_prop
    have hh := ((hd.hasDerivAt.sub_const (f z)).div hden.hasDerivAt hne').deriv
    refine hh.trans ?_
    simp only [sub_self, zero_mul, sub_zero]
    field_simp
  have hp : 0 < 1 - ‖f z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hft (by decide))
  rw [he, norm_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hp.le,
    div_le_div_iff₀ hp hR] at h
  apply le_of_mul_le_mul_right _ hR
  nlinarith [pow_le_pow_left₀ (norm_nonneg z) (hlo z hzU) 2, sq_nonneg (1 - ‖z‖)]

open Set Metric

theorem gap_extension {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hb : MapsTo f U (ball 0 1)) (hlo : ∀ z ∈ U, ‖z‖ ≤ ‖f z‖)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ = 1) (hr : 0 < r)
    (hu : ball x r ∩ ball 0 1 ⊆ U) :
    ∃ g : ℂ → ℂ, ContinuousOn g (ball x (r / 2) ∩ closedBall 0 1) ∧
      EqOn g f (ball x (r / 2) ∩ ball 0 1) ∧ ∀ z ∈ ball x (r / 2), ‖z‖ = 1 → ‖g z‖ = 1 := by
  let V := ball x (r / 2) ∩ ball (0 : ℂ) 1
  have hsub : V ⊆ U :=
    fun _ h => hu ⟨ball_subset_ball (half_le_self hr.le) h.1, h.2⟩
  have ho : IsOpen V := isOpen_ball.inter isOpen_ball
  have hconv : Convex ℝ V := (convex_ball _ _).inter (convex_ball _ _)
  have hl : LipschitzOnWith 2 f V := by
    refine hconv.lipschitzOnWith_of_nnNorm_deriv_le
      (fun z hz => (hf.mono hsub).differentiableAt (ho.mem_nhds hz)) ?_
    intro z hz
    exact_mod_cast disk_deriv_bound hf hb hlo hx hr hu hz
  obtain ⟨a, ha, hra⟩ := (Complex.reCLM.lipschitzWith.comp_lipschitzOnWith hl).extend_real
  obtain ⟨b, hb', hib⟩ := (Complex.imCLM.lipschitzWith.comp_lipschitzOnWith hl).extend_real
  let g := fun z => (a z : ℂ) + (b z : ℂ) * Complex.I
  have hg : Continuous g := (Complex.continuous_ofReal.comp ha.continuous).add
    ((Complex.continuous_ofReal.comp hb'.continuous).mul continuous_const)
  have he : EqOn g f V := by
    intro z hz
    unfold g
    rw [← hra hz, ← hib hz]
    exact Complex.re_add_im _
  refine ⟨g, hg.continuousOn, he, ?_⟩
  intro z hz hz1
  have hz' : z ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]
    exact hz1.le
  have hcl : z ∈ closure V := by
    rw [_root_.mem_closure_iff]
    intro W hW hw
    obtain ⟨w, ⟨h1, h2⟩, h3⟩ := _root_.mem_closure_iff.mp hz' (W ∩ ball x (r / 2))
      (hW.inter isOpen_ball) ⟨hw, hz⟩
    exact ⟨w, h1, h2, h3⟩
  have hbound : closure V ⊆ {w | ‖w‖ ≤ ‖g w‖ ∧ ‖g w‖ ≤ 1} := by
    apply closure_minimal
    · intro w hw
      change ‖w‖ ≤ ‖g w‖ ∧ ‖g w‖ ≤ 1
      rw [he hw]
      exact ⟨hlo w (hsub hw), (mem_ball_zero_iff.mp (hb (hsub hw))).le⟩
    exact (isClosed_le continuous_norm hg.norm).inter (isClosed_le hg.norm continuous_const)
  exact le_antisymm (hbound hcl).2 (hz1.ge.trans (hbound hcl).1)

open Complex MeasureTheory Metric Set
open scoped Topology Interval ComplexConjugate

theorem differentiable_across_real {U : Set ℂ} (ho : IsOpen U) {F : ℂ → ℂ}
    (hc : ContinuousOn F U) (hd : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ F z) :
    DifferentiableOn ℂ F U := by
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp ⟨?_, hc⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg, wedgeIntegral_add_wedgeIntegral_eq]
  have aux (a b : ℝ) (hab : [[a,b]] ⊆ [[z.im,w.im]]) (hn : 0 ∉ Ioo (min a b) (max a b)) :
      (∫ x : ℝ in z.re..w.re, F (x + a * I)) - (∫ x : ℝ in z.re..w.re, F (x + b * I)) +
        I • (∫ y : ℝ in a..b, F (w.re + y * I)) -
        I • (∫ y : ℝ in a..b, F (z.re + y * I)) = 0 := by
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      F ⟨z.re,a⟩ ⟨w.re,b⟩ (hc.mono ?_) ?_
    · exact fun p hp => hzw ⟨hp.1, hab hp.2⟩
    · intro p hp
      refine (hd p (hzw ⟨⟨hp.1.1.le, hp.1.2.le⟩, hab ⟨hp.2.1.le, hp.2.2.le⟩⟩) ?_).differentiableWithinAt
      exact fun he => hn (he ▸ hp.2)
  by_cases h : 0 ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have h0 : (0 : ℝ) ∈ [[z.im,w.im]] := ⟨h.1.le, h.2.le⟩
    have ha := aux z.im 0 (uIcc_subset_uIcc_left h0) (by simp; exact le_of_lt)
    have hb := aux 0 w.im (uIcc_subset_uIcc_right h0) (by simp; exact le_of_lt)
    have hi (x : ℝ) (hx : x ∈ [[z.re,w.re]]) (a b : ℝ) (hab : [[a,b]] ⊆ [[z.im,w.im]]) :
        IntervalIntegrable (fun y : ℝ => F (x + y * I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine hc.comp (f := fun y : ℝ => (x : ℂ) + y * I) (by fun_prop) ?_
      intro y hy
      apply hzw
      simpa [Rectangle, mem_reProdIm] using And.intro hx (hab hy)
    have he (x : ℝ) (hx : x ∈ [[z.re,w.re]]) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hi x hx _ _ (uIcc_subset_uIcc_left h0)) (hi x hx _ _ (uIcc_subset_uIcc_right h0))
    rw [← he w.re right_mem_uIcc, ← he z.re left_mem_uIcc, smul_add, smul_add]
    linear_combination (norm := ring) ha + hb
  · exact aux _ _ (Subset.refl _) h

open Complex Metric Set Filter

theorem reflect_half_disk {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hc : ContinuousOn g (ball 0 r ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → DifferentiableAt ℂ g z)
    (hb : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → g z = conj (g z)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ (∀ z, 0 ≤ z.im → G z = g z) ∧
      ∀ z ∈ ball (0 : ℂ) r, G z = conj (G (conj z)) := by
  let G := fun z : ℂ => if 0 ≤ z.im then g z else conj (g (conj z))
  have hm (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : conj z ∈ ball (0 : ℂ) r := by
    simpa [mem_ball] using hz
  have he (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) (hz0 : z.im = 0) : g z = conj (g (conj z)) := by
    rw [show conj z = z from Complex.conj_eq_iff_im.mpr hz0]
    exact hb z hz hz0
  have hGc : ContinuousOn G (ball 0 r) := by
    have hu : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const continuous_im
    have hl : closure {z : ℂ | ¬0 ≤ z.im} ⊆ {z | z.im ≤ 0} :=
      closure_minimal (fun _ hz => le_of_not_ge hz) (isClosed_le continuous_im continuous_const)
    apply ContinuousOn.if
    · intro z hz
      have hp : 0 ≤ z.im := (hu.closure_eq ▸ hz.2.1 : z ∈ {z : ℂ | 0 ≤ z.im})
      exact he z hz.1 (le_antisymm (hl (by rw [← frontier_compl] at hz; exact hz.2.1)) hp)
    · rw [hu.closure_eq]
      exact hc
    · refine continuous_conj.continuousOn.comp (hc.comp continuous_conj.continuousOn ?_)
        (mapsTo_univ _ _)
      intro z hz
      exact ⟨hm _ hz.1, by change 0 ≤ (conj z).im; rw [conj_im]; exact neg_nonneg.mpr (hl hz.2)⟩
  have hGd : DifferentiableOn ℂ G (ball 0 r) := by
    refine differentiable_across_real isOpen_ball hGc ?_
    intro z hz hne
    rcases lt_or_gt_of_ne hne with hn | hp
    · have h := (hd _ (hm _ hz) (by simpa using hn)).conj_conj
      rw [conj_conj] at h
      apply h.congr_of_eventuallyEq
      filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds hn)] with w hw
      exact if_neg (not_le.mpr hw)
    · apply (hd z hz hp).congr_of_eventuallyEq
      filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds hp)] with w hw
      exact if_pos (le_of_lt hw)
  refine ⟨G, hGd.analyticAt (ball_mem_nhds _ hr), fun _ hz => if_pos hz, ?_⟩
  intro z hz
  rcases lt_trichotomy z.im 0 with hn | heq | hp
  · simp [G, hn, hn.le, hn.not_ge]
  · simpa [G, heq] using he z hz heq
  · simp [G, hp, hp.le, hp.not_ge]

private def bend (x z : ℂ) := x * Complex.exp (z * I)
private def flat (x z : ℂ) := Complex.log (z / x) / I

private theorem flat_analytic {x : ℂ} (hx : x ≠ 0) : AnalyticAt ℂ (flat x) x := by
  have ha : AnalyticAt ℂ (fun z => z / x) x := analyticAt_id.div analyticAt_const hx
  have h : x / x ∈ slitPlane := by rw [div_self hx]; simp
  exact (ha.clog h).div analyticAt_const I_ne_zero

private theorem flat_conj {x z : ℂ} (hx : ‖x‖ = 1) (hz : z / x ∈ slitPlane) :
    flat x (conj z)⁻¹ = conj (flat x z) := by
  have he : (conj z)⁻¹ / x = (conj (z / x))⁻¹ := by
    rw [map_div₀, ← inv_eq_conj hx]
    simp [div_eq_mul_inv, mul_comm]
  have hs : conj (z / x) ∈ slitPlane := by
    simpa only [mem_slitPlane_iff, conj_re, conj_im, neg_ne_zero] using hz
  rw [flat, he, Complex.log_inv _ (slitPlane_arg_ne_pi hs),
    Complex.log_conj _ (slitPlane_arg_ne_pi hz), flat, map_div₀, conj_I, div_neg, neg_div]

private theorem norm_bend {x : ℂ} (hx : ‖x‖ = 1) (z : ℂ) :
    ‖bend x z‖ = Real.exp (-z.im) := by
  rw [bend, norm_mul, hx, one_mul, norm_exp_mul_I]

theorem joukowski_reflection {U : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hb : MapsTo f U (ball 0 1)) (hlo : ∀ z ∈ U, ‖z‖ ≤ ‖f z‖)
    {x : ℂ} {r : ℝ} (hx : ‖x‖ = 1) (hr : 0 < r)
    (hu : ball x r ∩ ball 0 1 ⊆ U) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧
      (∀ᶠ z in 𝓝 x, ‖z‖ < 1 → H z = f z + (f z)⁻¹) ∧
      (∀ᶠ z in 𝓝 x, H z = conj (H (conj z)⁻¹)) := by
  obtain ⟨g, hg, heq, hng⟩ := gap_extension hf hb hlo hx hr hu
  have hx0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hzero : bend x 0 = x := by simp [bend]
  have hdb : Differentiable ℂ (bend x) := by unfold bend; fun_prop
  have hmid : ∀ᶠ z in 𝓝 (0 : ℂ), bend x z ∈ ball x (r / 2) :=
    hdb.continuous.continuousAt (by rw [hzero]; exact ball_mem_nhds _ (half_pos hr))
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hmid
  have hbend (z : ℂ) (hz : z ∈ ball (0 : ℂ) s) : bend x z ∈ ball x (r / 2) := hsub hz
  let V := ball x (r / 2) ∩ ball (0 : ℂ) 1
  have hv : V ⊆ U := fun _ h => hu ⟨ball_subset_ball (half_le_self hr.le) h.1, h.2⟩
  have hvb (z : ℂ) (hz : z ∈ ball (0 : ℂ) s) (h : 0 < z.im) : bend x z ∈ V := by
    exact ⟨hbend z hz, by rw [mem_ball, dist_zero_right, norm_bend hx, Real.exp_lt_one_iff]; linarith⟩
  have hnz (z : ℂ) (hz : z ∈ ball (0 : ℂ) s) (h : 0 ≤ z.im) : g (bend x z) ≠ 0 := by
    apply norm_pos_iff.mp
    rcases h.eq_or_lt with h | h
    · rw [hng _ (hbend z hz) (by rw [norm_bend hx, ← h, neg_zero, Real.exp_zero])]
      exact zero_lt_one
    · rw [heq (hvb z hz h)]
      exact lt_of_lt_of_le (by rw [norm_bend hx]; positivity) (hlo _ (hv (hvb z hz h)))
  let j := fun z => g (bend x z) + (g (bend x z))⁻¹
  have hjc : ContinuousOn j (ball 0 s ∩ {z | 0 ≤ z.im}) := by
    have hc : ContinuousOn (fun z => g (bend x z)) (ball 0 s ∩ {z | 0 ≤ z.im}) := by
      apply hg.comp hdb.continuous.continuousOn
      intro z hz
      exact ⟨hbend z hz.1, by rw [mem_closedBall, dist_zero_right, norm_bend hx,
        Real.exp_le_one_iff]; exact neg_nonpos.mpr hz.2⟩
    exact hc.add (hc.inv₀ (fun z hz => hnz z hz.1 hz.2))
  have hjd (z : ℂ) (hz : z ∈ ball (0 : ℂ) s) (h : 0 < z.im) : DifferentiableAt ℂ j z := by
    have hgd := ((hf.mono hv).congr heq).differentiableAt
      ((isOpen_ball.inter isOpen_ball).mem_nhds (hvb z hz h))
    have hcd := hgd.comp z (hdb z)
    exact hcd.add (hcd.inv (hnz z hz h.le))
  have hjb (z : ℂ) (hz : z ∈ ball (0 : ℂ) s) (h : z.im = 0) : j z = conj (j z) := by
    have h1 := hng _ (hbend z hz) (by rw [norm_bend hx, h, neg_zero, Real.exp_zero])
    simp [j, inv_eq_conj h1, add_comm]
  obtain ⟨G, hG, hGe, hGs⟩ := reflect_half_disk hs hjc hjd hjb
  have hflat := flat_analytic hx0
  have hfx : flat x x = 0 := by simp [flat, hx0]
  have hne : ∀ᶠ z in 𝓝 x, z / x ∈ slitPlane :=
    (continuousAt_id.div_const x).eventually (isOpen_slitPlane.mem_nhds
      (show x / x ∈ slitPlane by rw [div_self hx0]; simp))
  refine ⟨G ∘ flat x, (show AnalyticAt ℂ G (flat x x) by rw [hfx]; exact hG).comp hflat, ?_, ?_⟩
  · filter_upwards [hne, ball_mem_nhds x (half_pos hr)] with z hz hz' h
    have hpos : 0 ≤ (flat x z).im := by
      rw [flat, div_I, neg_im, mul_I_im, log_re, norm_div, hx, div_one]
      exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) h.le)
    have hright : bend x (flat x z) = z := by
      rw [bend, flat, div_mul_cancel₀ _ I_ne_zero, Complex.exp_log (slitPlane_ne_zero hz),
        mul_div_cancel₀ _ hx0]
    rw [Function.comp_apply, hGe _ hpos]
    unfold j
    rw [hright, heq (show z ∈ V from ⟨hz', by simpa using h⟩)]
  · have hball : ∀ᶠ z in 𝓝 x, flat x z ∈ ball (0 : ℂ) s :=
      hflat.continuousAt (by rw [hfx]; exact ball_mem_nhds _ hs)
    filter_upwards [hne, hball] with z hz hz'
    simpa only [Function.comp_apply, flat_conj hx hz] using hGs _ hz'

end
end AnalyticTools

namespace AnalyticTools
open Polynomial Complex Metric Set Filter
open scoped Topology ComplexConjugate

theorem reflected_gap {P : SlitTips} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (slitDomain P))
    (hb : MapsTo f (slitDomain P) (ball 0 1)) (hlo : ∀ z ∈ slitDomain P, ‖z‖ ≤ ‖f z‖)
    (hc : ∀ z ∈ slitDomain P, f (conj z) = conj (f z)) {x : ℂ} (hx : ‖x‖ = 1)
    (hne : x ∉ radialCuts P) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧
      (∀ᶠ z in 𝓝 x, (‖z‖ < 1 → H z = f z + (f z)⁻¹) ∧
        (1 < ‖z‖ → H z = f z⁻¹ + (f z⁻¹)⁻¹)) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
    (radialCuts_compact P).isClosed.isOpen_compl x hne
  have hu : ball x r ∩ ball 0 1 ⊆ slitDomain P := fun _ h => ⟨h.2, hsub h.1⟩
  obtain ⟨H, ha, he, hs⟩ := joukowski_reflection hf hb hlo hx hr hu
  have ht : Tendsto (fun z : ℂ => (conj z)⁻¹) (𝓝 x) (𝓝 x) := by
    have hx0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    have h : ContinuousAt (fun z : ℂ => (conj z)⁻¹) x :=
      continuous_conj.continuousAt.inv₀ (by simpa using hx0)
    simpa only [← inv_eq_conj hx, inv_inv] using h.tendsto
  refine ⟨H, ha, ?_⟩
  filter_upwards [he, hs, ht.eventually he, ht (ball_mem_nhds x hr)] with z hz hs' h' hball
  refine ⟨hz, ?_⟩
  intro hn
  have hu' : ‖(conj z)⁻¹‖ < 1 := by rw [norm_inv, norm_conj]; exact inv_lt_one_of_one_lt₀ hn
  have hmem := hu (show (conj z)⁻¹ ∈ ball x r ∩ ball 0 1 from ⟨hball, by simpa using hu'⟩)
  rw [hs', h' hu', map_add, map_inv₀, ← hc _ hmem, map_inv₀, conj_conj]

end AnalyticTools

namespace AnalyticTools
open Set Metric Filter
open scoped Topology

noncomputable section

private theorem attained_of_local_domination {U : Set ℂ} (hu : U ⊆ ball 0 1)
    (hz : 0 ∈ U) (v : ℂ → ℝ)
    (h : ∀ x ∈ closure U, ∃ y ∈ U, ∀ᶠ z in 𝓝[U] x, v z ≤ v y) :
    ∃ y ∈ U, ∀ z ∈ U, v z ≤ v y := by
  have hc : IsCompact (closure U) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
      (closure_minimal (hu.trans ball_subset_closedBall) isClosed_closedBall)
  have he : ∃ y ∈ U, ∀ z ∈ closure U, z ∈ U → v z ≤ v y := by
    refine hc.induction_on (p := fun s => ∃ y ∈ U, ∀ z ∈ s, z ∈ U → v z ≤ v y)
      ⟨0, hz, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨y, hy, hv⟩
      exact ⟨y, hy, fun z hx => hv z (hst hx)⟩
    · rintro s t ⟨y, hy, hv⟩ ⟨w, hw, hwv⟩
      rcases le_total (v y) (v w) with hl | hl
      · refine ⟨w, hw, ?_⟩
        rintro z (hs | ht) h
        · exact (hv z hs h).trans hl
        · exact hwv z ht h
      · refine ⟨y, hy, ?_⟩
        rintro z (hs | ht) h
        · exact hv z hs h
        · exact (hwv z ht h).trans hl
    · intro x hx
      obtain ⟨y, hy, hv⟩ := h x hx
      exact ⟨{z | z ∈ U → v z ≤ v y},
        mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp hv), y, hy,
        fun _ h => h⟩
  obtain ⟨y, hy, hv⟩ := he
  exact ⟨y, hy, fun z h => hv z (subset_closure h) h⟩

private theorem reflected_domination {U : Set ℂ} {F G : ℂ → ℂ} {x : ℂ}
    (hx : x ∈ closure U) (hg : AnalyticAt ℂ G x)
    (he : ∀ᶠ z in 𝓝[U] x, G z = F z)
    (hr : ∀ᶠ z in 𝓝 x, ‖x‖ = 1 ∧
      (‖z‖ > 1 → z⁻¹ ∈ U ∧ ‖G z‖ = ‖F z⁻¹‖) ∧ (‖z‖ < 1 → z ∈ U)) :
    ∃ y ∈ U, ∀ᶠ z in 𝓝[U] x, ‖F z‖ ≤ ‖F y‖ := by
  by_cases hh : ∃ y ∈ U, ‖G x‖ < ‖F y‖
  · obtain ⟨y, hy, hlt⟩ := hh
    refine ⟨y, hy, ?_⟩
    filter_upwards [he, eventually_nhdsWithin_of_eventually_nhds
      (hg.continuousAt.norm.eventually (Iio_mem_nhds hlt))] with z heq hz
    rw [← heq]
    exact le_of_lt hz
  push Not at hh
  have haway : ∀ᶠ z in 𝓝 x, ‖z‖ ≠ 1 → ‖G z‖ ≤ ‖G x‖ := by
    filter_upwards [hr, eventually_nhdsWithin_iff.mp he] with z h heq hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · rw [heq (h.2.2 hl)]
      exact hh z (h.2.2 hl)
    · rw [(h.2.1 hl).2]
      exact hh _ (h.2.1 hl).1
  have hmax : IsLocalMax (norm ∘ G) x := by
    change ∀ᶠ z in 𝓝 x, ‖G z‖ ≤ ‖G x‖
    filter_upwards [haway.eventually_nhds, hg.eventually_analyticAt] with z hn ha
    by_cases hz : ‖z‖ = 1
    · have hcl : z ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]
        simpa using hz.le
      haveI : NeBot (𝓝[ball (0 : ℂ) 1] z) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      apply le_of_tendsto (ha.continuousAt.norm.continuousWithinAt
        (s := ball (0 : ℂ) 1))
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hn]
        with w hw hn'
      exact hn' (show ‖w‖ < 1 by simpa using hw).ne
    · exact hn.self_of_nhds hz
  have heq := Complex.norm_eventually_eq_of_isLocalMax
    (hg.eventually_analyticAt.mono fun _ h => h.differentiableAt) hmax
  haveI : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  obtain ⟨y, hy, hy', hy''⟩ := ((show ∀ᶠ z in 𝓝[U] x, z ∈ U from self_mem_nhdsWithin).and
    (he.and (eventually_nhdsWithin_of_eventually_nhds heq))).exists
  refine ⟨y, hy, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [← hy', hy'']
  exact hh _ hz

theorem mixed_max {U : Set ℂ} (ho : IsOpen U) (hu : U ⊆ Metric.ball 0 1)
    (hz : 0 ∈ U) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F U)
    (hc : ∃ V : Set ℂ, U ⊆ V ∧ IsOpen V ∧ IsPreconnected V ∧ DifferentiableOn ℂ F V)
    {B : ℝ} (hstrict : ∃ x ∈ frontier U, ∀ᶠ z in 𝓝[U] x, ‖F z‖ ≤ B)
    (h : ∀ x ∈ frontier U, (∀ᶠ z in 𝓝[U] x, ‖F z‖ ≤ B) ∨ ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G x ∧ (∀ᶠ z in 𝓝[U] x, G z = F z) ∧
      (∀ᶠ z in 𝓝 x, ‖x‖ = 1 ∧ (‖z‖ > 1 → z⁻¹ ∈ U ∧ ‖G z‖ = ‖F z⁻¹‖) ∧
        (‖z‖ < 1 → z ∈ U))) : ‖F 0‖ ≤ B := by
  by_contra! hB
  have hloc : ∀ x ∈ closure U, ∃ y ∈ U, ∀ᶠ z in 𝓝[U] x, ‖F z‖ ≤ ‖F y‖ := by
    intro x hx
    by_cases hx' : x ∈ U
    · by_cases hm : ∃ y ∈ U, ‖F x‖ < ‖F y‖
      · obtain ⟨y, hy, hxy⟩ := hm
        exact ⟨y, hy, (hf.continuousOn x hx').norm.eventually
          (Iic_mem_nhds hxy)⟩
      push Not at hm
      exact ⟨x, hx', eventually_mem_nhdsWithin.mono (fun _ hz => hm _ hz)⟩
    rcases h x ⟨hx, fun a => hx' (interior_subset a)⟩ with hb | ⟨G, hg, he, hr⟩
    · exact ⟨0, hz, hb.mono fun _ h => h.trans hB.le⟩
    exact reflected_domination hx hg he hr
  obtain ⟨y, hy, hm⟩ := attained_of_local_domination hu hz (norm ∘ F) hloc
  have hmax : IsLocalMax (norm ∘ F) y :=
    eventually_of_mem (ho.mem_nhds hy) (fun z hz => hm z hz)
  have heq := Complex.eventually_eq_of_isLocalMax_norm
    (eventually_of_mem (ho.mem_nhds hy) fun z h => hf.differentiableAt (ho.mem_nhds h)) hmax
  obtain ⟨V, hUV, hv, hvc, hfv⟩ := hc
  have he : EqOn F (fun _ => F y) V :=
    (hfv.analyticOnNhd hv).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hvc (hUV hy) heq
  obtain ⟨x, hx, hb⟩ := hstrict
  haveI : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp hx.1
  obtain ⟨z, hzu, hzb⟩ := ((show ∀ᶠ z in 𝓝[U] x, z ∈ U from self_mem_nhdsWithin).and hb).exists
  have hzy : F z = F 0 := (he (hUV hzu)).trans (he (hUV hz)).symm
  exact hB.not_ge (hzy ▸ hzb)

end
end AnalyticTools

namespace AnalyticTools
open Set Metric Filter
open scoped Topology

theorem mixed_collar {E V : Set ℂ} (hc : IsCompact E) (h0 : 0 ∉ E)
    (hi : ∀ z ∈ E, z⁻¹ ∈ E) (he : (E ∩ ball 0 1).Nonempty)
    (ho : IsOpen V) (hs : E ⊆ V) :
    ∃ U : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ U ⊆ ball 0 1 ∧ closure U ⊆ Eᶜ ∧
      (frontier U ∩ V).Nonempty ∧ ∀ x ∈ frontier U, x ∉ V → ‖x‖ = 1 ∧
        ∀ᶠ z in 𝓝 x, (1 < ‖z‖ → z⁻¹ ∈ U) ∧ (‖z‖ < 1 → z ∈ U) := by
  let T := {z : ℂ | z ≠ 0 ∧ z ∈ V ∧ z⁻¹ ∈ V}
  have ht : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact inter_mem (show {w : ℂ | w ≠ 0} ∈ 𝓝 z from continuousAt_id.eventually_ne hz.1)
      (inter_mem (ho.mem_nhds hz.2.1) ((continuousAt_id.inv₀ hz.1) (ho.mem_nhds hz.2.2)))
  have het : E ⊆ T := fun z hz => ⟨fun h => h0 (h ▸ hz), hs hz, hs (hi z hz)⟩
  obtain ⟨N, hn, hen, hnt⟩ := normal_exists_closure_subset hc.isClosed ht het
  let W := (closure N)ᶜ
  let U := W ∩ ball 0 1
  have hw : IsOpen W := isClosed_closure.isOpen_compl
  have hu : IsOpen U := hw.inter isOpen_ball
  have hzu : (0 : ℂ) ∈ U :=
    ⟨fun h => (hnt h).1 rfl, mem_ball_self zero_lt_one⟩
  have hsub : U ⊆ ball 0 1 := inter_subset_right
  have hd : closure U ⊆ Eᶜ := by
    have h : closure U ⊆ Nᶜ := closure_minimal
      (fun z hz hzn => hz.1 (subset_closure hzn)) hn.isClosed_compl
    exact h.trans (compl_subset_compl.mpr hen)
  have houter (x : ℂ) (hx : x ∈ frontier U) (hv : x ∉ V) :
      ‖x‖ = 1 ∧ ∀ᶠ z in 𝓝 x, (1 < ‖z‖ → z⁻¹ ∈ U) ∧ (‖z‖ < 1 → z ∈ U) := by
    have h1 : x ∈ W := fun h => hv (hnt h).2.1
    have h2 : x⁻¹ ∈ W := by
      intro h
      exact hv (by simpa using (hnt h).2.2)
    have hnorm : ‖x‖ = 1 := by
      have hh := closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall hx.1
      refine le_antisymm (by simpa using hh) (not_lt.mp ?_)
      intro h
      exact hx.2 (by rw [hu.interior_eq]; exact ⟨h1, by simpa using h⟩)
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    refine ⟨hnorm, ?_⟩
    filter_upwards [hw.mem_nhds h1, (continuousAt_id.inv₀ hx0) (hw.mem_nhds h2)] with z hz hi
    constructor
    · intro h
      exact ⟨hi, by simpa [mem_ball, norm_inv] using inv_lt_one_of_one_lt₀ h⟩
    · intro h
      exact ⟨hz, by simpa using h⟩
  refine ⟨U, hu, hzu, hsub, hd, ?_, houter⟩
  by_contra hn
  obtain ⟨z, hze, hzb⟩ := he
  have hb : ball (0 : ℂ) 1 ⊆ U := by
    refine isPreconnected_ball.subset_of_closure_inter_subset hu ⟨0, hsub hzu, hzu⟩ ?_
    rintro x ⟨hx, hxb⟩
    by_contra h
    have hfx : x ∈ frontier U := ⟨hx, fun a => h (interior_subset a)⟩
    have hv : x ∉ V := fun a => hn ⟨x, hfx, a⟩
    exact (show ‖x‖ < 1 by simpa using hxb).ne (houter x hfx hv).1
  exact hd (subset_closure (hb hzb)) hze

end AnalyticTools

namespace AnalyticTools
open Polynomial Filter Finset Metric Set
open scoped Topology
noncomputable section

def jouk (z : ℂ) : ℂ := z + z⁻¹

theorem jouk_inv (z : ℂ) : jouk z⁻¹ = jouk z := by simp [jouk, add_comm]

structure MixedDomain (E : Set ℂ) : Prop where
  compact : IsCompact E
  zero : 0 ∉ E
  inv : ∀ z ∈ E, z⁻¹ ∈ E
  meets : (E ∩ ball 0 1).Nonempty
  conn : IsPreconnected (ball 0 1 \ E)

namespace MixedDomain
variable {E : Set ℂ} (d : MixedDomain E)

include d in
theorem image_compact : IsCompact (jouk '' E) :=
  d.compact.image_of_continuousOn (continuousOn_id.add
    (continuousOn_id.inv₀ (fun _ hz h => d.zero (h ▸ hz))))

include d in
theorem avoids {z : ℂ} (hz : z ∉ E) (hz0 : z ≠ 0) : jouk z ∉ jouk '' E := by
  rintro ⟨w, hw, he⟩
  have hw0 : w ≠ 0 := fun h => d.zero (h ▸ hw)
  have he' : (w - z) * (w * z - 1) = 0 := by
    unfold jouk at he
    field_simp at he
    linear_combination he
  rcases mul_eq_zero.mp he' with h | h
  · exact hz (sub_eq_zero.mp h ▸ hw)
  · exact hz ((eq_inv_of_mul_eq_one_right (sub_eq_zero.mp h)).symm ▸ d.inv w hw)

include d in
theorem separate {U : Set ℂ} (hu : IsCompact U) (hne : U ⊆ Eᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ U, z ≠ 0 → ∀ y ∈ jouk '' E, δ ≤ ‖jouk z - y‖ := by
  let f (p : ℂ × ℂ) := ‖p.1 ^ 2 + 1 - p.1 * p.2‖ / (1 + ‖p.1‖)
  have hc : Continuous f := by unfold f; fun_prop (disch := intro x; positivity)
  by_cases hn : (U ×ˢ (jouk '' E)).Nonempty
  · obtain ⟨⟨z, y⟩, h, hm⟩ := (hu.prod d.image_compact).exists_isMinOn hn hc.continuousOn
    refine ⟨f (z,y), ?_, ?_⟩
    · change 0 < ‖z ^ 2 + 1 - z * y‖ / (1 + ‖z‖)
      refine div_pos (norm_pos_iff.mpr ?_) (by positivity)
      by_cases hz : z = 0
      · simp [hz]
      rw [show z ^ 2 + 1 - z * y = z * (jouk z - y) by unfold jouk; field_simp]
      exact mul_ne_zero hz (sub_ne_zero.mpr fun he => d.avoids (hne h.1) hz (he ▸ h.2))
    · intro w hw hw0 x hx
      refine le_trans (show f (z,y) ≤ f (w,x) from hm ⟨hw,hx⟩) ?_
      change ‖w ^ 2 + 1 - w * x‖ / (1 + ‖w‖) ≤ _
      rw [show w ^ 2 + 1 - w * x = w * (jouk w - x) by unfold jouk; field_simp,
        norm_mul, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (jouk w - x)]
  · exact ⟨1, zero_lt_one, fun w hw _ x hx => (hn ⟨(w,x), hw, hx⟩).elim⟩

structure Test (E : Set ℂ) (m : ℕ) (s : ℝ) where
  f : ℂ → ℂ
  diff : DifferentiableOn ℂ f (ball 0 1 \ E)
  zero : f 0 = 1
  small : ∀ x ∈ E, ∀ᶠ z in 𝓝[ball 0 1 \ E] x, ‖f z‖ ≤ (s * ‖z‖) ^ m
  reflect : ∀ x : ℂ, ‖x‖ = 1 → x ∉ E → ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧
    ∀ᶠ z in 𝓝 x, (‖z‖ < 1 → H z = f z / z ^ m) ∧
      (1 < ‖z‖ → H z = f z⁻¹ / (z⁻¹) ^ m)

include d in
set_option maxHeartbeats 650000 in
theorem capacity_of_test {m : ℕ} {s : ℝ} (hm : 0 < m) (hs : 0 ≤ s)
    (a : Test E m s) : CapacityLE (jouk '' E) s := by
  by_cases hi : (jouk '' E).Finite
  · exact capacityLE_finite hi hs
  let W := ball (0 : ℂ) 1 \ E
  let V := interior {z : ℂ | z ∈ W → ‖a.f z‖ ≤ (s * ‖z‖) ^ m}
  have hv : E ⊆ V := by
    intro x hx
    unfold V
    rw [mem_interior_iff_mem_nhds]
    exact eventually_nhdsWithin_iff.mp (a.small x hx)
  obtain ⟨U, ho, hz, hu, hc, hfront, hgap⟩ :=
    mixed_collar d.compact d.zero d.inv d.meets isOpen_interior hv
  have hUW : U ⊆ W := fun _ h => ⟨hu h, hc (subset_closure h)⟩
  obtain ⟨δ, hδ, hsep⟩ := d.separate (isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_ball.subset hu).closure) hc
  intro t ht
  by_contra hbad
  push Not at hbad
  have ht0 := hs.trans_lt ht
  obtain ⟨k, hn, hk⟩ := select_power hm hδ hs ht
  let n := m * k
  obtain ⟨v, hvi, hdist⟩ := fekete_bound d.image_compact hi ht0 hbad hn
  let q (z : ℂ) := ∏ i, (z ^ 2 + 1 - z * v i)
  have hq : Differentiable ℂ q := by unfold q; fun_prop
  have hfac (z : ℂ) (hz : z ≠ 0) (i : Fin n) :
      z ^ 2 + 1 - z * v i = z * (jouk z - v i) := by unfold jouk; field_simp
  have hne (z : ℂ) (hz : z ∉ E) : q z ≠ 0 := by
    by_cases hz0 : z = 0
    · simp [q, hz0]
    apply prod_ne_zero_iff.mpr
    intro i _
    rw [hfac z hz0 i]
    exact mul_ne_zero hz0 (sub_ne_zero.mpr fun he => d.avoids hz hz0 (he ▸ hvi i))
  let F (z : ℂ) := a.f z ^ k / q z
  have hF : DifferentiableOn ℂ F W :=
    (a.diff.pow k).div hq.differentiableOn fun z h => hne z h.2
  let B := n * s ^ n / (δ * t ^ (n - 1))
  have hB : B < 1 := (div_lt_one (by positivity)).mpr hk
  suffices hh : ‖F 0‖ ≤ B by
    have hu : F 0 = 1 := by simp [F, a.zero, q]
    rw [hu, norm_one] at hh
    exact hB.not_ge hh
  have bound (x : ℂ) (hx : x ∈ V) : ∀ᶠ z in 𝓝[U] x, ‖F z‖ ≤ B := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx), self_mem_nhdsWithin]
      with z hvz hzU
    have hz0 : z ≠ 0 := fun h => by
      have hh := (show z ∈ W → ‖a.f z‖ ≤ (s * ‖z‖) ^ m from interior_subset hvz) (hUW hzU)
      norm_num [h, a.zero, hm.ne'] at hh
    have hh := hdist (jouk z) δ hδ (hsep z (subset_closure hzU) hz0)
    have he : ‖q z‖ = ‖z‖ ^ n * ∏ i, ‖jouk z - v i‖ := by
      simp only [n, q, norm_prod, norm_pow, hfac z hz0, norm_mul, prod_mul_distrib, prod_const,
        card_univ, Fintype.card_fin]
    have hsmall : ‖a.f z‖ ≤ (s * ‖z‖) ^ m :=
      (show z ∈ W → _ from interior_subset hvz) (hUW hzU)
    unfold F B
    rw [norm_div, norm_pow, div_le_div_iff₀ (norm_pos_iff.mpr (hne z (hUW hzU).2))
      (by positivity), he]
    calc
      _ ≤ ((s * ‖z‖) ^ m) ^ k * ((n : ℝ) * ∏ i, ‖jouk z - v i‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hsmall k) hh
          (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul, mul_pow]; unfold n; ring
  obtain ⟨y, hy, hvy⟩ := hfront
  refine mixed_max ho hu hz (hF.mono hUW)
    ⟨W, hUW, isOpen_ball.sdiff d.compact.isClosed, d.conn, hF⟩ ⟨y, hy, bound y hvy⟩ ?_
  intro x hx
  by_cases hxv : x ∈ V
  · exact Or.inl (bound x hxv)
  right
  obtain ⟨hx1, he⟩ := hgap x hx hxv
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx1]; exact one_ne_zero)
  obtain ⟨H, hH, hr⟩ := a.reflect x hx1 (hc hx.1)
  let R (z : ℂ) := ∏ i, (jouk z - v i)
  have hR : AnalyticAt ℂ R x := by
    unfold R jouk
    fun_prop (disch := assumption)
  have hRn : R x ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    sub_ne_zero.mpr fun h => d.avoids (hc hx.1) hx0 (h ▸ hvi i)
  have heq (z : ℂ) (hz : z ≠ 0) :
      F z = (a.f z / z ^ m) ^ k / R z := by
    have heq' : q z = z ^ n * R z := by
      simp only [q, hfac z hz, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, R, n]
    unfold F
    rw [heq', div_pow, ← pow_mul, div_div]
  refine ⟨fun z => H z ^ k / R z, (hH.pow _).div hR hRn, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hr,
      mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne hx0)] with z hz h hz0
    rw [h.1 (by simpa [mem_ball] using hu hz), heq z hz0]
  · filter_upwards [he, hr, continuousAt_id.eventually_ne hx0] with z h h' hz0
    refine ⟨hx1, fun hgt => ⟨h.1 hgt, ?_⟩, h.2⟩
    rw [h'.2 hgt, heq z⁻¹ (inv_ne_zero hz0), show R z⁻¹ = R z by simp [R, jouk_inv]]

end MixedDomain

open Polynomial Filter Finset Metric Set
open scoped Topology ComplexConjugate

def LandsOn (P : SlitTips) (f : ℂ → ℂ) (E S : Set ℂ) : Prop :=
  ∀ x ∈ E, ∀ V : Set ℂ, IsOpen V → S ⊆ V → ∀ᶠ z in 𝓝[slitDomain P] x, f z ∈ V

variable {E S : Set ℂ} {P : SlitTips} {f : ℂ → ℂ}

theorem mixed_transfer (d : MixedDomain E) (hn : radialCuts P ⊆ E)
    (hu : ball 0 1 \ E = slitDomain P)
    (hf : DifferentiableOn ℂ f (slitDomain P)) (hb : BijOn f (slitDomain P) (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) (hc : ∀ z ∈ slitDomain P, f (conj z) = conj (f z))
    (hl : LandsOn P f E S) (hs : ∀ z ∈ S, ‖z‖ = 1) (hi : ∀ z ∈ S, z⁻¹ ∈ S)
    {r : ℝ} (hr : 0 ≤ r) (ht : CapacityLE S r) :
    CapacityLE (jouk '' E) (((P.tips).map singleCapacity).prod * r ^ 2) := by
  apply CapacityLE.mono (a := ‖deriv f 0‖ * r ^ 2) _ (Set.Subset.refl _)
    (mul_le_mul_of_nonneg_right (slit_deriv_bound hf hb.mapsTo h0) (sq_nonneg _))
  intro b hbr
  have hd0 := norm_pos_iff.mpr hd
  obtain ⟨s, hrs, hsb⟩ := exists_between (show r ^ 2 < b / ‖deriv f 0‖ by
    rw [lt_div_iff₀ hd0, mul_comm]; exact hbr)
  obtain ⟨p, hp, hm, hpS⟩ := capacityLE_joukowski_unit hs hi hr ht s hrs
  let V := interior {w : ℂ | ‖p.eval (jouk w)‖ < s ^ p.natDegree}
  have hVS : S ⊆ V := by
    intro w hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp ((hs _ hw).trans_ne one_ne_zero)
    have hcont : ContinuousAt (fun z => ‖p.eval (jouk z)‖) w :=
      (p.continuous.continuousAt.comp (continuousAt_id.add (continuousAt_id.inv₀ hw0))).norm
    exact mem_interior_iff_mem_nhds.mpr (hcont (gt_mem_nhds (hpS _ ⟨w, hw, rfl⟩)))
  let g := slitTest f
  let A (z : ℂ) := ∑ i ∈ Finset.range (p.natDegree + 1),
    p.coeff i * g z ^ i * z ^ (p.natDegree - i)
  have hg := slitTest_diff hf hb h0 hd
  have hA : DifferentiableOn ℂ A (slitDomain P) := by
    unfold A g
    fun_prop
  have hA0 : A 0 = ((deriv f 0)⁻¹) ^ p.natDegree := by
    unfold A g
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, hp.coeff_natDegree]
    · simp [slitTest_zero]
    · intro i hi
      rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne', mul_zero]
  have hne : A 0 ≠ 0 := by rw [hA0]; exact pow_ne_zero _ (inv_ne_zero hd)
  have he (z : ℂ) (hz : z ≠ 0) :
      A z = p.eval (jouk (f z)) * z ^ p.natDegree := by
    rw [show jouk (f z) = g z / z from (slitTest_div h0 hz).symm, eval_eq_sum_range, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_sub₀ z hz (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), div_pow]
    ring
  have htest (z : ℂ) (hz : z ≠ 0) :
      A z / A 0 / z ^ p.natDegree = p.eval (jouk (f z)) / A 0 := by
    rw [he z hz]
    field_simp
  have hs0 := (sq_nonneg r).trans_lt hrs
  refine d.capacity_of_test hm (mul_nonneg hd0.le hs0.le)
    ⟨fun z => A z / A 0, by rw [hu]; exact hA.div_const _, div_self hne, ?_, ?_⟩ b
    (by rw [mul_comm]; exact (lt_div_iff₀ hd0).mp hsb)
  · intro x hx
    rw [hu]
    have hx0 : x ≠ 0 := fun h => d.zero (h ▸ hx)
    filter_upwards [hl x hx V isOpen_interior hVS,
      mem_nhdsWithin_of_mem_nhds (continuousAt_id.eventually_ne hx0)] with z hz hz0
    have hsmall : ‖p.eval (jouk (f z))‖ < s ^ p.natDegree := interior_subset hz
    rw [norm_div, he z hz0, hA0, norm_mul, norm_pow, norm_pow, norm_inv, inv_pow, div_inv_eq_mul,
      mul_pow, mul_pow]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsmall.le
      (by positivity : 0 ≤ ‖z‖ ^ p.natDegree)) (by positivity : 0 ≤ ‖deriv f 0‖ ^ p.natDegree)).trans_eq (by ring)
  · intro x hx hxe
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
    obtain ⟨H, hH, hgap⟩ := reflected_gap hf hb.mapsTo
      (fun _ hz => disk_map_norm_ge (isOpen_slitDomain P) (fun _ h => h.1)
        (zero_mem_slitDomain P) hf hb h0 hd hz) hc hx (fun h => hxe (hn h))
    refine ⟨fun z => p.eval (H z) / A 0, ?_, ?_⟩
    · exact ((p.differentiable.analyticAt _).comp hH).div analyticAt_const hne
    · filter_upwards [hgap, continuousAt_id.eventually_ne hx0] with z h hz
      exact ⟨fun hlt => by rw [h.1 hlt, htest z hz]; rfl,
        fun hgt => by rw [h.2 hgt, htest z⁻¹ (inv_ne_zero hz)]; rfl⟩

end
end AnalyticTools
