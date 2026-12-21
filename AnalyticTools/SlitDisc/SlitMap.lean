import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Topology.Separation.CompletelyRegular
import AnalyticTools.SlitDisc.RadialCuts
import Std.Tactic.BVDecide.Normalize.Prop
import AnalyticTools.ThirdParty.DimitrovGraham.HoloRoot

namespace AnalyticTools
open Polynomial Filter Metric
open scoped Topology
noncomputable section

def singleDomain (w : ℂ) : Set ℂ := ball 0 1 \ radial w

theorem isOpen_singleDomain (w : ℂ) : IsOpen (singleDomain w) := by
  have hc : IsCompact (radial w) := isCompact_Icc.image (by fun_prop)
  exact isOpen_ball.sdiff hc.isClosed

structure SingleBarrier (w : ℂ) where
  f : ℂ → ℂ
  diff : DifferentiableOn ℂ f (singleDomain w)
  scale : ‖f 0‖ = (singleCapacity w)⁻¹
  bound : ∀ z ∈ singleDomain w, ‖f z‖ ≤ 1
  boundary : ∀ x ∈ frontier (singleDomain w), ∀ b : ℝ, ‖x‖ < b →
    ∀ᶠ z in 𝓝[singleDomain w] x, ‖f z‖ < b

def slitDomain (P : SlitTips) : Set ℂ := ball 0 1 \ radialCuts P

theorem isOpen_slitDomain (P : SlitTips) : IsOpen (slitDomain P) :=
  isOpen_ball.sdiff (radialCuts_compact P).isClosed

theorem zero_mem_slitDomain (P : SlitTips) : 0 ∈ slitDomain P :=
  ⟨mem_ball_self zero_lt_one, radialCuts_zero P⟩

theorem slitDomain_subset_singleDomain {P : SlitTips} {w : ℂ} (hw : w ∈ P.tips) :
    slitDomain P ⊆ singleDomain w :=
  fun _ hz => ⟨hz.1, fun h => hz.2 (Set.mem_iUnion₂.mpr ⟨w, hw, h⟩)⟩

open Polynomial Metric

theorem slitDomain_star (P : SlitTips) : StarConvex ℝ (0 : ℂ) (slitDomain P) := by
  intro z hz a b ha hb hab
  refine ⟨(convex_ball (0 : ℂ) 1) (mem_ball_self zero_lt_one) hz.1 ha hb hab, ?_⟩
  rw [smul_zero, zero_add]
  by_cases hb0 : b = 0
  · simpa [hb0] using radialCuts_zero P
  have hb' := lt_of_le_of_ne hb (Ne.symm hb0)
  intro h
  obtain ⟨w, hw, t, ht, he⟩ := Set.mem_iUnion₂.mp h
  have hw1 := P.norm_tip hw
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  have hz1 : ‖z‖ < 1 := by simpa [mem_ball] using hz.1
  have he' : ((t / b : ℝ) : ℂ) * w = z := by
    simp only [Complex.real_smul] at he
    rw [Complex.ofReal_div, div_mul_eq_mul_div, he, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr hb0)]
  refine hz.2 (Set.mem_iUnion₂.mpr ⟨w, hw, t / b, ⟨?_, ?_⟩, he'⟩)
  · exact ht.1.trans ((le_div_iff₀ hb').mpr (mul_le_of_le_one_right ht0 (by linarith)))
  · rw [← he', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg ht0 hb)] at hz1
    exact (le_mul_of_one_le_right (div_nonneg ht0 hb) hw1.le).trans hz1.le

theorem slitDomain_simplyConnected (P : SlitTips) : IsSimplyConnected (slitDomain P) := by
  have := (slitDomain_star P).contractibleSpace ⟨0, zero_mem_slitDomain P⟩
  exact inferInstanceAs (SimplyConnectedSpace (slitDomain P))

theorem slitDomain_conj {P : SlitTips} {z : ℂ} (hz : z ∈ slitDomain P) :
    star z ∈ slitDomain P := by
  refine ⟨by simpa [mem_ball] using hz.1, fun h => hz.2 ?_⟩
  have hc := radialCuts_conj h
  simpa using hc

open Polynomial Set Metric
variable {P : SlitTips} {f : ℂ → ℂ}

theorem slit_dslope_ne_zero (hb : BijOn f (slitDomain P) (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) {z : ℂ} (hz : z ∈ slitDomain P) :
    dslope f 0 z ≠ 0 := by
  by_cases hn : z = 0
  · simpa [hn] using hd
  rw [dslope_of_ne _ hn, slope_def_field, h0, sub_zero, sub_zero]
  exact div_ne_zero (fun he => hn (hb.injOn hz (zero_mem_slitDomain P)
    (he.trans h0.symm))) hn

def slitTest (f : ℂ → ℂ) (z : ℂ) := z * f z + (dslope f 0 z)⁻¹

theorem slitTest_diff (hf : DifferentiableOn ℂ f (slitDomain P))
    (hb : BijOn f (slitDomain P) (ball 0 1)) (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    DifferentiableOn ℂ (slitTest f) (slitDomain P) := by
  have hs := (Complex.differentiableOn_dslope
    ((isOpen_slitDomain P).mem_nhds (zero_mem_slitDomain P))).mpr hf
  exact (differentiableOn_id.mul hf).add (hs.inv (fun _ hz => slit_dslope_ne_zero hb h0 hd hz))

theorem slitTest_zero (f : ℂ → ℂ) : slitTest f 0 = (deriv f 0)⁻¹ := by
  simp [slitTest]

theorem slitTest_div (h0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    slitTest f z / z = f z + (f z)⁻¹ := by
  rw [slitTest, dslope_of_ne _ hz, slope_def_field, h0, sub_zero, sub_zero, inv_div,
    add_div, mul_div_cancel_left₀ _ hz, div_eq_mul_inv z, mul_div_cancel_left₀ _ hz]

open Metric Set Filter Complex
open scoped Topology

variable {U : Set ℂ}

theorem disk_normal_limit (ho : IsOpen U) {F : ℕ → ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) U) (hm : ∀ n, MapsTo (F n) U (ball 0 1))
    (p : Ultrafilter ℕ) :
    ∃ f : ℂ → ℂ, MapsTo f U (closedBall 0 1) ∧ TendstoLocallyUniformlyOn F f p U := by
  have hex (z : ℂ) (hz : z ∈ U) :
      ∃ w ∈ closedBall (0 : ℂ) 1, Tendsto (fun n => F n z) (p : Filter ℕ) (𝓝 w) := by
    apply (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds' (p.map fun n => F n z)
    exact (show ∀ᶠ n in (p : Filter ℕ), F n z ∈ closedBall (0 : ℂ) 1 from
      Eventually.of_forall fun n => ball_subset_closedBall (hm n hz))
  choose! f hf ht using hex
  refine ⟨f, fun z hz => hf z hz, Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho x hx
  have hdist (y : ℂ) (hy : y ∈ ball x r) (n : ℕ) :
      dist (F n y) (F n x) ≤ 2 / r * dist y x := by
    refine dist_le_div_mul_dist_of_mapsTo_ball ((hd n).mono hsub) ?_ hy
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle (F n z) 0 (F n x)).trans
      (by rw [dist_comm 0]; linarith [mem_ball.mp (hm n (hsub hz)), mem_ball.mp (hm n hx)]))
  let t := ball x r ∩ {y | 2 / r * dist y x < ε / 3}
  have ht' : t ∈ 𝓝 x := inter_mem (ball_mem_nhds x hr)
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp; positivity))
  refine ⟨t, mem_nhdsWithin_of_mem_nhds ht', ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (ht x hx) (ε / 3) (by positivity)] with n hn
  intro y hy
  have hlim : dist (f y) (f x) ≤ 2 / r * dist y x :=
    le_of_tendsto ((ht y (hsub hy.1)).dist (ht x hx)) (Eventually.of_forall (hdist y hy.1))
  have hs : 2 / r * dist y x < ε / 3 := hy.2
  have ha := dist_triangle (f y) (f x) (F n y)
  have hb := dist_triangle (f x) (F n x) (F n y)
  rw [dist_comm (f x) (F n x), dist_comm (F n x) (F n y)] at hb
  linarith [hdist y hy.1 n]

theorem injOn_disk_limit (ho : IsOpen U) (hc : IsPreconnected U) (hz : 0 ∈ U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {p : Filter ℕ} [p.NeBot]
    (hd : ∀ n, DifferentiableOn ℂ (F n) U) (hi : ∀ n, InjOn (F n) U)
    (ht : TendstoLocallyUniformlyOn F f p U) (hne : deriv f 0 ≠ 0) : InjOn f U := by
  intro x hx y hy he
  by_contra hxy
  have hf := ht.differentiableOn (Eventually.of_forall hd) ho
  have ha := hf.analyticOnNhd ho
  have hn : ∀ᶠ z in 𝓝[≠] x, f z ≠ f y := by
    rcases (ha x hx).eventually_eq_or_eventually_ne
      (analyticAt_const (v := f y)) with h | h
    · have hconst := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx h
      have hh : f =ᶠ[𝓝 (0:ℂ)] (fun _ => f y) :=
        Filter.eventually_of_mem (ho.mem_nhds hz) fun _ h => hconst h
      exact (hne (hh.deriv_eq.trans (deriv_const _ _))).elim
    · exact h
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp
    (((show ∀ᶠ z in 𝓝 x, z ∈ U from ho.mem_nhds hx).and
      (continuousAt_id.eventually_ne hxy)).and (eventually_nhdsWithin_iff.mp hn))
  have hs : sphere x r ⊆ U := fun _ hz => (h (sphere_subset_closedBall hz)).1.1
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere x r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (show ContinuousOn (fun z => dist (f z) (f y)) (sphere x r) by
      simp only [dist_eq_norm]
      exact ((hf.continuousOn.mono hs).sub continuousOn_const).norm)
  let δ := dist (f w) (f y)
  have hδ : 0 < δ := dist_pos.mpr ((h (sphere_subset_closedBall hw)).2 (by
    intro heq
    have := mem_sphere.mp hw
    rw [show w = x from heq, dist_self] at this
    exact hr.ne this))
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp ht _ hs
    (isCompact_sphere x r)
  have hlim := (ht.tendsto_at hx).dist (ht.tendsto_at hy)
  rw [he, dist_self] at hlim
  obtain ⟨n, hb, hy', hx'⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu (δ/4) (by positivity)).and
    (((ht.tendsto_at hy).eventually (ball_mem_nhds _ (show 0 < δ/4 by positivity))).and
      (hlim.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))))).exists
  have hnz (z : ℂ) (hz' : z ∈ closedBall x r) : F n z - F n y ≠ 0 :=
    sub_ne_zero.mpr fun hzy => (h hz').1.2 (hi n (h hz').1.1 hy hzy)
  have hi' : DifferentiableOn ℂ (fun z => (F n z - F n y)⁻¹) (closedBall x r) :=
    (((hd n).mono (fun _ h' => (h h').1.1)).sub_const _).inv hnz
  have hmax : ‖(F n x - F n y)⁻¹‖ ≤ (δ / 2)⁻¹ := by
    refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hi'.mono closure_ball_subset_closedBall).diffContOnCl ?_ (subset_closure (mem_ball_self hr))
    intro z hz'
    rw [frontier_ball x hr.ne'] at hz'
    rw [norm_inv, ← dist_eq_norm]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h₁ : δ ≤ dist (f z) (f y) := hmin hz'
    linarith [hb z hz', dist_triangle (f z) (F n z) (f y),
      dist_triangle (F n z) (F n y) (f y)]
  rw [norm_inv, ← dist_eq_norm] at hmax
  exact (not_le_of_gt (one_div_lt_one_div_of_lt
    (dist_pos.mpr (sub_ne_zero.mp (hnz x (mem_closedBall_self hr.le)))) hx'))
    (by simpa only [one_div] using hmax)

open Set Metric
open scoped ComplexConjugate Topology

private def diskShift (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

private theorem shift_ne {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 - conj a * z ≠ 0 := by
  simp only [mem_ball, dist_zero_right] at ha hz
  have ht : ‖conj a * z‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg z) ha.le).trans_lt hz
  exact sub_ne_zero.mpr (fun he => by rw [← he, norm_one] at ht; exact lt_irrefl _ ht)

private theorem shift_maps {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MapsTo (diskShift a) (ball 0 1) (ball 0 1) := by
  intro z hz
  have hn := shift_ne ha hz
  simp only [mem_ball, dist_zero_right] at ha hz ⊢
  rw [diskShift, norm_div, div_lt_one (norm_pos_iff.mpr hn)]
  have he : ‖1 - conj a * z‖^2 - ‖z-a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hp := mul_pos (show 0 < 1-‖a‖^2 by nlinarith [norm_nonneg a])
    (show 0 < 1-‖z‖^2 by nlinarith [norm_nonneg z])
  nlinarith [norm_nonneg (1 - conj a * z)]

private theorem shift_inj {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    InjOn (diskShift a) (ball 0 1) := by
  intro z hz w hw h
  rw [diskShift, diskShift, div_eq_div_iff (shift_ne ha hz) (shift_ne ha hw)] at h
  apply mul_right_cancel₀ (shift_ne ha ha)
  linear_combination h

private theorem shift_deriv {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (diskShift a) ((1 - conj a * a) / (1 - conj a * z)^2) z := by
  have h := ((hasDerivAt_id' z).sub_const a).div
    (((hasDerivAt_id' z).const_mul (conj a)).const_sub 1) (shift_ne ha hz)
  exact h.congr_deriv (by congr 1; ring)

private theorem shift_diff {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskShift a) (ball 0 1) :=
  fun _ hz => (shift_deriv ha hz).differentiableAt.differentiableWithinAt

private theorem shift_scale {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖1 - conj a * a‖ = 1 - ‖a‖^2 := by
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [mem_ball, dist_zero_right] at ha
  exact abs_of_nonneg (by nlinarith [norm_nonneg a])

private theorem improve_scale {r A B C : ℝ} (hr : 0 < r) (hr' : r < 1) (ha : 0 < A)
    (h1 : 2*r*B = (1-(r^2)^2)*A) (h2 : C*(1-r^2) = B) : A < C := by
  have h : 0 < 1-r^2 := by nlinarith
  have he : 2*r*C = (1+r^2)*A := by
    apply mul_right_cancel₀ h.ne'
    linear_combination h1 + 2*r*h2
  have hh := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne)) ha
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*r by positivity)
  linarith

theorem improve_embedding {U : Set ℂ} (ho : IsOpen U) (hc : IsSimplyConnected U) (hz : 0 ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hi : InjOn f U)
    (hm : MapsTo f U (ball 0 1)) (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    (hs : ¬ SurjOn f U (ball 0 1)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ InjOn g U ∧ MapsTo g U (ball 0 1) ∧
      g 0 = 0 ∧ ‖deriv f 0‖ < ‖deriv g 0‖ := by
  obtain ⟨a, ha, hmiss⟩ := Set.not_subset.mp hs
  have hn (z : ℂ) (h : z ∈ U) : (diskShift a ∘ f) z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (fun he => hmiss ⟨z, h, he⟩)) (shift_ne ha (hm h))
  obtain ⟨s, hsd, hsq⟩ := LeanEval.HoloRoot.exists_holo_sqrt ho hc
    ((shift_diff ha).comp hf hm) hn
  have hsi : InjOn s U := by
    intro z hz w hw he
    apply (shift_inj ha).comp hi hm hz hw
    rw [← hsq z hz, ← hsq w hw, he]
  have hsm : MapsTo s U (ball 0 1) := by
    intro z hz
    have hh := shift_maps ha (hm hz)
    change (diskShift a ∘ f) z ∈ ball (0 : ℂ) 1 at hh
    rw [← hsq z hz, mem_ball, dist_zero_right, norm_pow] at hh
    rw [mem_ball, dist_zero_right]
    nlinarith
  have hb := hsm hz
  refine ⟨diskShift (s 0) ∘ s, (shift_diff hb).comp hsd hsm,
    (shift_inj hb).comp hsi hsm, (shift_maps hb).comp hsm, by simp [diskShift], ?_⟩
  have hdz := (hsd.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hd0 := (hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have hg := (shift_deriv hb hb).comp 0 hdz
  have hp := (shift_deriv ha (hm hz)).comp 0 hd0
  have he : (fun z => s z ^ 2) =ᶠ[𝓝 0] diskShift a ∘ f :=
    Filter.eventually_of_mem (ho.mem_nhds hz) (fun z h => hsq z h)
  have he' := (hdz.pow 2).unique (hp.congr_of_eventuallyEq he)
  have ha' : ‖s 0‖^2 = ‖a‖ := by
    rw [← norm_pow, hsq 0 hz]
    simp [diskShift, h0]
  have hr : 0 < ‖s 0‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hn 0 hz (by rw [← hsq 0 hz, h]; norm_num)
  apply improve_scale (B := ‖deriv s 0‖) hr (by simpa using hb) (norm_pos_iff.mpr hd)
  · have hh := congrArg norm he'
    rw [h0] at hh
    simpa [norm_mul, shift_scale ha, ha'] using hh
  · rw [hg.deriv, norm_mul, norm_div, norm_pow, shift_scale hb]
    have hn' := norm_pos_iff.mpr (shift_ne hb hb)
    rw [shift_scale hb] at hn'
    field_simp

theorem exists_disk_map {U : Set ℂ} (ho : IsOpen U) (hc : IsSimplyConnected U)
    (hz : 0 ∈ U) (hu : U ⊆ ball 0 1) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ BijOn f U (ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 ≠ 0 := by
  let S := {t : ℝ | ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ InjOn f U ∧
    MapsTo f U (ball 0 1) ∧ f 0 = 0 ∧ ‖deriv f 0‖ = t}
  have h1 : (1 : ℝ) ∈ S := ⟨id, differentiableOn_id, injOn_id U, fun _ h => hu h, rfl, by simp⟩
  have hb : BddAbove S := by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp ho 0 hz
    refine ⟨1 / r, ?_⟩
    rintro t ⟨g, hg, -, hm, h0, rfl⟩
    apply norm_deriv_le_div_of_mapsTo_ball (hg.mono h) _ hr
    rw [h0]
    exact fun _ h' => ball_subset_closedBall (hm (h h'))
  obtain ⟨u, -, ht, hs⟩ := exists_seq_tendsto_sSup ⟨1, h1⟩ hb
  change ∀ n, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ InjOn f U ∧
    MapsTo f U (ball 0 1) ∧ f 0 = 0 ∧ ‖deriv f 0‖ = u n at hs
  choose F hd hi hm h0 he using hs
  let p := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨f, hf, hlim⟩ := disk_normal_limit ho hd hm p
  have hdiff := hlim.differentiableOn (Eventually.of_forall hd) ho
  have hz' : f 0 = 0 := tendsto_nhds_unique (hlim.tendsto_at hz)
    (by simp only [h0]; exact tendsto_const_nhds)
  have heq : ‖deriv f 0‖ = sSup S := by
    apply tendsto_nhds_unique ((hlim.deriv (Eventually.of_forall hd) ho).tendsto_at hz).norm
    simpa only [Function.comp_apply, he] using ht.mono_left (Ultrafilter.of_le atTop)
  have hn : deriv f 0 ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans_le ((le_csSup hb h1).trans_eq heq.symm))
  have hpc := hc.isPathConnected.isConnected.isPreconnected
  have hinj := injOn_disk_limit ho hpc hz hd hi hlim hn
  have hm' : MapsTo f U (ball 0 1) := by
    intro x hx
    by_contra h
    have hu' : 1 ≤ ‖f x‖ := by simpa [mem_ball] using h
    have hm' : IsMaxOn (norm ∘ f) U x := fun z hz => le_trans
      (by simpa [mem_closedBall] using hf hz : ‖f z‖ ≤ 1) hu'
    have h' : ‖f 0‖ = ‖f x‖ :=
      norm_eqOn_of_isPreconnected_of_isMaxOn hpc ho hdiff hx hm' hz
    rw [← h', hz', norm_zero] at hu'
    exact one_pos.not_ge hu'
  refine ⟨f, hdiff, ⟨hm', hinj, ?_⟩, hz', hn⟩
  by_contra hs'
  obtain ⟨g, hg, hgi, hgm, hg0, hgt⟩ :=
    improve_embedding ho hc hz hdiff hinj hm' hz' hn hs'
  rw [heq] at hgt
  exact hgt.not_ge (le_csSup hb (show ‖deriv g 0‖ ∈ S from ⟨g, hg, hgi, hgm, hg0, rfl⟩))

open Set Metric Filter

variable {U : Set ℂ} {f : ℂ → ℂ} {x d : ℂ}

def reflected (f : ℂ → ℂ) (z : ℂ) := conj (f (conj z))

theorem reflected_deriv (h : HasDerivAt f d (conj x)) :
    HasDerivAt (reflected f) (conj d) x := by
  have hc : Tendsto (starRingEnd ℂ) (𝓝[≠] x) (𝓝[≠] (conj x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_conj.continuousAt.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun he => hz ((starRingEnd ℂ).injective he)
  rw [hasDerivAt_iff_tendsto_slope]
  have ht := (Complex.continuous_conj.tendsto d).comp (h.tendsto_slope.comp hc)
  apply ht.congr'
  filter_upwards with z
  simp [Function.comp_def, slope_def_field, reflected]

theorem rotate_disk_map (ho : IsOpen U) (hz : 0 ∈ U)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ BijOn g U (ball 0 1) ∧ g 0 = 0 ∧
      deriv g 0 ≠ 0 ∧ deriv g 0 = (‖deriv g 0‖ : ℂ) := by
  let c : ℂ := (‖deriv f 0‖ : ℂ) / deriv f 0
  have hn : ‖c‖ = 1 := by
    unfold c
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hd)]
  have hc := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let g : ℂ → ℂ := fun z => c * f z
  have hg : deriv g 0 = (‖deriv f 0‖ : ℂ) := by
    rw [show deriv g 0 = c * deriv f 0 from
      ((hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt.const_mul c).deriv]
    exact div_mul_cancel₀ _ hd
  refine ⟨g, (differentiableOn_const _).mul hf, ⟨?_, ?_, ?_⟩, by simp [g, h0], ?_, ?_⟩
  · intro z hz'
    simpa [g, mem_ball, dist_zero_right, norm_mul, hn] using hb.mapsTo hz'
  · intro z hz' w hw' he
    exact hb.injOn hz' hw' (mul_left_cancel₀ hc he)
  · intro y hy
    have hm : y / c ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, norm_div, hn] using hy
    obtain ⟨z, hz', he⟩ := hb.surjOn hm
    exact ⟨z, hz', by rw [show g z = c * f z from rfl, he, mul_div_cancel₀ _ hc]⟩
  · rw [hg]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd)
  · rw [hg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

theorem reflected_disk_map (ho : IsOpen U) (hz : 0 ∈ U)
    (hs : ∀ z ∈ U, conj z ∈ U)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 = (‖deriv f 0‖ : ℂ)) :
    DifferentiableOn ℂ (reflected f) U ∧ MapsTo (reflected f) U (ball 0 1) ∧
    reflected f 0 = 0 ∧ deriv (reflected f) 0 = deriv f 0 := by
  have hd' (z : ℂ) (h : z ∈ U) :=
    reflected_deriv (x := z) (hf.differentiableAt (ho.mem_nhds (hs z h))).hasDerivAt
  refine ⟨fun z h => (hd' z h).differentiableAt.differentiableWithinAt, ?_,
    by simp [reflected, h0], ?_⟩
  · intro z h
    simpa [reflected, mem_ball, dist_zero_right] using hb.mapsTo (hs z h)
  · rw [(hd' 0 hz).deriv, map_zero, hd, Complex.conj_ofReal]

open Filter Metric Set Function

theorem inverse_continuous {U V : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U V) :
    ContinuousOn (invFunOn f U) V := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
  have ha := hf.analyticAt (ho.mem_nhds hx)
  have he : 𝓝 (f x) ≤ Filter.map f (𝓝 x) := by
    rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
    · have hne : ∀ᶠ z in 𝓝[≠] x, z ≠ x := self_mem_nhdsWithin
      have huu : ∀ᶠ z in 𝓝 x, z ∈ U := ho.mem_nhds hx
      obtain ⟨z, hz, hzU, hz'⟩ := (hne.and ((huu.and h).filter_mono nhdsWithin_le_nhds)).exists
      exact False.elim (hz (hb.injOn hzU hx hz'))
    · exact h
  apply ContinuousAt.continuousWithinAt
  unfold ContinuousAt
  rw [hb.injOn.leftInvOn_invFunOn hx]
  apply Tendsto.mono_left _ he
  rw [tendsto_map'_iff]
  exact tendsto_id.congr' (eventually_of_mem (ho.mem_nhds hx)
    (fun z hz => (hb.injOn.leftInvOn_invFunOn hz).symm))

theorem disk_map_boundary {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1)) {x : ℂ}
    (hx : x ∈ frontier U) : Tendsto (fun z => ‖f z‖) (𝓝[U] x) (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    let K := invFunOn f U '' closedBall 0 r
    have hs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
    have hc : IsCompact K :=
      (isCompact_closedBall _ _).image_of_continuousOn ((inverse_continuous ho hf hb).mono hs)
    have hxK : x ∉ K := by
      rintro ⟨y, hy, rfl⟩
      exact hx.2 (subset_interior_iff_isOpen.mpr ho (invFunOn_mem (hb.surjOn (hs hy))))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hc.isClosed.isOpen_compl.mem_nhds hxK)] with z hz hzK
    by_contra! h
    exact hzK ⟨f z, mem_closedBall_zero_iff.mpr h, hb.injOn.leftInvOn_invFunOn hz⟩
  · intro r hr
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (mem_ball_zero_iff.mp (hb.mapsTo hz)).trans hr

open Polynomial Filter Metric Set

theorem norm_le_of_boundary_eventually {U : Set ℂ} (ho : IsOpen U)
    (hu : Bornology.IsBounded U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {b : ℝ}
    (hb : ∀ x ∈ frontier U, ∀ c : ℝ, b < c → ∀ᶠ z in 𝓝[U] x, ‖f z‖ < c)
    {z : ℂ} (hz : z ∈ U) : ‖f z‖ ≤ b := by
  by_contra! h
  obtain ⟨c, hc, hcz⟩ := exists_between h
  let V := {x | x ∈ U ∧ c < ‖f x‖}
  have sub : V ⊆ U := fun _ h => h.1
  have hcU : closure V ⊆ U := by
    intro x hx
    by_contra hn
    have hfx : x ∈ frontier U := ⟨closure_mono sub hx, fun h => hn (interior_subset h)⟩
    have hsmall := (hb x hfx c hc).filter_mono (nhdsWithin_mono x sub)
    have : NeBot (𝓝[V] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
    obtain ⟨y, hy, hlt⟩ := ((show ∀ᶠ y in 𝓝[V] x, y ∈ V from self_mem_nhdsWithin).and hsmall).exists
    exact hlt.not_ge hy.2.le
  apply hcz.not_ge
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (hu.subset sub)
    (hf.mono hcU).diffContOnCl ?_ (subset_closure (show z ∈ V from ⟨hz, hcz⟩))
  intro x hx
  by_contra! hgt
  have hxU := hcU hx.1
  apply hx.2
  rw [mem_interior_iff_mem_nhds]
  exact inter_mem (ho.mem_nhds hxU)
    ((hf.continuousOn.continuousAt (ho.mem_nhds hxU)).norm.eventually (lt_mem_nhds hgt))

theorem barriers_product {m : Multiset ℂ} {U : Set ℂ}
    (hs : ∀ w ∈ m, U ⊆ singleDomain w) (h : ∀ w ∈ m, Nonempty (SingleBarrier w)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ ‖F 0‖ = (m.map singleCapacity).prod⁻¹ ∧
      (∀ z ∈ U, ‖F z‖ ≤ 1) ∧
      ∀ w ∈ m, ∀ x ∈ frontier (singleDomain w), ∀ b : ℝ, ‖x‖ < b →
        ∀ᶠ z in 𝓝[U] x, ‖F z‖ < b := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨fun _ => 1, differentiableOn_const _, by simp, by simp, by simp⟩
  | @cons w m ih =>
    obtain ⟨a⟩ := h w (Multiset.mem_cons_self _ _)
    have sw := hs w (Multiset.mem_cons_self _ _)
    obtain ⟨F, hd, he, hb, hf⟩ := ih
      (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      (fun z hz => h z (Multiset.mem_cons_of_mem hz))
    refine ⟨fun z => a.f z * F z, (a.diff.mono sw).mul hd, ?_, ?_, ?_⟩
    · simp [norm_mul, a.scale, he, mul_inv, mul_comm]
    · intro z hz
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (a.bound z (sw hz))).trans (hb z hz)
    intro w' hw' x hx b hxb
    rcases Multiset.mem_cons.mp hw' with rfl | hw
    · filter_upwards [self_mem_nhdsWithin, (a.boundary x hx b hxb).filter_mono
        (nhdsWithin_mono x sw)] with z hz hsmall
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hb z hz)).trans_lt hsmall
    · filter_upwards [self_mem_nhdsWithin, hf w' hw x hx b hxb] with z hz hsmall
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (a.bound z (sw hz))).trans_lt hsmall

variable {U : Set ℂ} {f g : ℂ → ℂ}

theorem disk_map_unique (ho : IsOpen U) (hc : IsPreconnected U) (hz : 0 ∈ U)
    (hu : U ⊆ ball 0 1)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0)
    (hg : DifferentiableOn ℂ g U) (hm : MapsTo g U (ball 0 1))
    (hg0 : g 0 = 0) (he : deriv g 0 = deriv f 0) : EqOn g f U := by
  let q := fun z => dslope g 0 z / dslope f 0 z
  have hn {z : ℂ} (h : z ∈ U) (hne : z ≠ 0) : f z ≠ 0 :=
    fun h' => hne (hb.injOn h hz (h'.trans h0.symm))
  have hq : DifferentiableOn ℂ q U := by
    refine ((Complex.differentiableOn_dslope (ho.mem_nhds hz)).mpr hg).div
      ((Complex.differentiableOn_dslope (ho.mem_nhds hz)).mpr hf) ?_
    intro z h
    by_cases hne : z = 0
    · simpa [hne] using hd
    rw [dslope_of_ne _ hne, slope_def_field, h0, sub_zero, sub_zero]
    exact div_ne_zero (hn h hne) hne
  have hq0 : q 0 = 1 := by simp [q, he, hd]
  have hqz (z : ℂ) (hne : z ≠ 0) : q z = g z / f z := by
    simp only [q, dslope_of_ne _ hne, slope_def_field, h0, hg0, sub_zero]
    exact div_div_div_cancel_right₀ hne _ _
  have hmax : IsMaxOn (norm ∘ q) U 0 := by
    intro z h
    change ‖q z‖ ≤ ‖q 0‖
    rw [hq0, norm_one]
    refine norm_le_of_boundary_eventually ho (isBounded_ball.subset hu) hq ?_ h
    intro x hx c hc'
    have hc0 := one_pos.trans hc'
    have hlim := disk_map_boundary ho hf hb hx
    have hh := hlim.eventually (Ioi_mem_nhds (inv_lt_one_of_one_lt₀ hc'))
    filter_upwards [hh, self_mem_nhdsWithin] with w hw hwU
    change c⁻¹ < ‖f w‖ at hw
    have hw0 : w ≠ 0 := by
      intro he'
      rw [he', h0, norm_zero] at hw
      exact (inv_pos.mpr hc0).not_gt hw
    rw [hqz w hw0, norm_div, div_lt_iff₀ (norm_pos_iff.mpr (hn hwU hw0))]
    have hgw := hm hwU
    rw [mem_ball, dist_zero_right] at hgw
    exact hgw.trans ((inv_lt_iff_one_lt_mul₀' hc0).mp hw)
  have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc ho hq hz hmax
  intro z h
  by_cases hne : z = 0
  · rw [hne, hg0, h0]
  have h' : q z = q 0 := heq h
  rw [hqz z hne, hq0] at h'
  exact (div_eq_one_iff_eq (hn h hne)).mp h'

theorem normalize_disk_map (ho : IsOpen U) (hc : IsPreconnected U) (hz : 0 ∈ U)
    (hu : U ⊆ ball 0 1) (hs : ∀ z ∈ U, conj z ∈ U)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U (ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ BijOn g U (ball 0 1) ∧ g 0 = 0 ∧
      deriv g 0 ≠ 0 ∧ deriv g 0 = (‖deriv g 0‖ : ℂ) ∧ ∀ z ∈ U, g (conj z) = conj (g z) := by
  obtain ⟨g, hg, hb', hg0, hn, hr⟩ := rotate_disk_map ho hz hf hb h0 hd
  refine ⟨g, hg, hb', hg0, hn, hr, ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := reflected_disk_map ho hz hs hg hb' hg0 hr
  have he := disk_map_unique ho hc hz hu hg hb' hg0 hn h₁ h₂ h₃ h₄
  intro z h
  simpa [reflected] using congrArg (starRingEnd ℂ) (he h)

open Polynomial Set Metric Filter

theorem exists_slit_map (P : SlitTips) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (slitDomain P) ∧ BijOn f (slitDomain P) (ball 0 1) ∧
      f 0 = 0 ∧ deriv f 0 ≠ 0 ∧ deriv f 0 = (‖deriv f 0‖ : ℂ) ∧
      ∀ z ∈ slitDomain P, f (conj z) = conj (f z) := by
  have ho := isOpen_slitDomain P
  have hc := slitDomain_simplyConnected P
  have hz := zero_mem_slitDomain P
  have hu : slitDomain P ⊆ ball 0 1 := fun _ h => h.1
  obtain ⟨f, hf, hb, h0, hd⟩ := exists_disk_map ho hc hz hu
  exact normalize_disk_map ho hc.isPathConnected.isConnected.isPreconnected hz hu
    (fun _ h => slitDomain_conj h) hf hb h0 hd

variable {P : SlitTips} {f : ℂ → ℂ}

end
end AnalyticTools
