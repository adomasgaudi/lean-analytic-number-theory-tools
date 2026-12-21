import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace CertCheck.CircleGrid

def scale : ℤ := 281474976710656

noncomputable def point (a : ℤ) : ℝ := (a : ℝ) / (scale : ℝ)

theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
theorem point_mono {a b : ℤ} (h : a ≤ b) : point a ≤ point b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le
theorem le_of_point_le {a b : ℤ} (h : point a ≤ point b) : a ≤ b := by
  exact_mod_cast (div_le_div_iff_of_pos_right scale_pos).mp h
@[simp] theorem point_add (a b : ℤ) : point (a + b) = point a + point b := by
  simp [point, add_div]
@[simp] theorem point_neg (a : ℤ) : point (-a) = -point a := by
  simp [point, neg_div]
@[simp] theorem point_int (a : ℤ) : point (a * scale) = a := by
  simp [point, Int.cast_mul, mul_div_cancel_right₀ _ scale_pos.ne']
@[simp] theorem point_zero : point 0 = 0 := by simp [point]

structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Box.Holds (b : Box) (x : ℝ) : Prop := point b.lo ≤ x ∧ x ≤ point b.hi

def Box.at (x : ℤ) : Box := ⟨x, x⟩
def Box.ofInt (x : ℤ) : Box := Box.at (x * scale)
def Box.add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Box.neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩
def Box.sub (a b : Box) : Box := a.add b.neg
def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

def Box.mul (a b : Box) : Box :=
  let p := a.lo * b.lo
  let q := a.lo * b.hi
  let r := a.hi * b.lo
  let s := a.hi * b.hi
  ⟨min (min p q) (min r s) / scale, ceilDiv (max (max p q) (max r s)) scale⟩

def invPoint (a : ℤ) : Box := ⟨scale ^ 2 / a, ceilDiv (scale ^ 2) a⟩

theorem floor_le (a b : ℤ) (hb : 0 < b) : ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / b :=
  (le_div_iff₀ (by exact_mod_cast hb)).2 (by exact_mod_cast Int.ediv_mul_le a hb.ne')

theorem le_ceilDiv (a b : ℤ) (hb : 0 < b) : (a : ℝ) / b ≤ (ceilDiv a b : ℤ) := by
  simpa [ceilDiv, neg_div] using neg_le_neg (floor_le (-a) b hb)

theorem at_holds (a : ℤ) : (Box.at a).Holds (point a) := ⟨le_rfl, le_rfl⟩
theorem int_holds (a : ℤ) : (Box.ofInt a).Holds a := by
  simpa [Box.ofInt] using at_holds (a * scale)

theorem add_holds {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.add b).Holds (x + y) := by
  simpa [Box.add, Box.Holds] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem neg_holds {a : Box} {x : ℝ} (hx : a.Holds x) : a.neg.Holds (-x) := by
  simpa [Box.neg, Box.Holds] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem sub_holds {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.sub b).Holds (x - y) := add_holds hx (neg_holds hy)

theorem mul_holds {a b : Box} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y) :
    (a.mul b).Holds (x * y) := by
  have e (u v : ℤ) : ((u * v : ℤ) : ℝ) / scale / scale = point u * point v := by
    push_cast; simp only [point]; ring
  have lo (m : ℤ) : point (m / scale) ≤ (m : ℝ) / scale / scale :=
    div_le_div_of_nonneg_right (floor_le m scale (by decide)) scale_pos.le
  have hi (m : ℤ) : (m : ℝ) / scale / scale ≤ point (ceilDiv m scale) :=
    div_le_div_of_nonneg_right (le_ceilDiv m scale (by decide)) scale_pos.le
  have mono : Monotone fun z : ℤ => (z : ℝ) / scale / scale := fun _ _ h =>
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le) scale_pos.le
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  simp only [Box.mul, Box.Holds]
  constructor
  · refine (lo _).trans ?_
    rcases le_total 0 y with hy0 | hy0 <;> rcases le_total 0 (point a.lo) with ha | ha <;>
      rcases le_total 0 (point a.hi) with hb | hb
    all_goals first
      | exact (mono (min_le_left _ _ |>.trans (min_le_left _ _))).trans (by dsimp only; rw [e]; nlinarith)
      | exact (mono (min_le_left _ _ |>.trans (min_le_right _ _))).trans (by dsimp only; rw [e]; nlinarith)
      | exact (mono (min_le_right _ _ |>.trans (min_le_left _ _))).trans (by dsimp only; rw [e]; nlinarith)
      | exact (mono (min_le_right _ _ |>.trans (min_le_right _ _))).trans (by dsimp only; rw [e]; nlinarith)
  · refine le_trans ?_ (hi _)
    rcases le_total 0 y with hy0 | hy0 <;> rcases le_total 0 (point a.lo) with ha | ha <;>
      rcases le_total 0 (point a.hi) with hb | hb
    all_goals first
      | exact (by dsimp only; rw [e]; nlinarith : _ ≤ _).trans (mono (le_max_left _ _ |>.trans (le_max_left _ _)))
      | exact (by dsimp only; rw [e]; nlinarith : _ ≤ _).trans (mono (le_max_right _ _ |>.trans (le_max_left _ _)))
      | exact (by dsimp only; rw [e]; nlinarith : _ ≤ _).trans (mono (le_max_left _ _ |>.trans (le_max_right _ _)))
      | exact (by dsimp only; rw [e]; nlinarith : _ ≤ _).trans (mono (le_max_right _ _ |>.trans (le_max_right _ _)))

theorem inv_holds {a : ℤ} (ha : 0 < a) : (invPoint a).Holds (point a)⁻¹ := by
  simp only [Box.Holds, invPoint, point]
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [show ((a : ℝ) / scale)⁻¹ = ((scale ^ 2 : ℤ) : ℝ) / a / scale by push_cast; field_simp]
  exact ⟨div_le_div_of_nonneg_right (floor_le _ _ ha) scale_pos.le,
    div_le_div_of_nonneg_right (le_ceilDiv _ _ ha) scale_pos.le⟩

structure Ops (A : Type) where
  int : ℤ → A
  add : A → A → A
  neg : A → A
  mul : A → A → A

def hornerStep {A : Type} (o : Ops A) (s xx : A) (p : A × A) (k : ℤ) : A × A :=
  (o.add (o.int k) (o.neg (o.mul s p.2)), o.add p.1 (o.mul xx p.2))

def horner {A : Type} (o : Ops A) (s xx : A) : List ℤ → A × A :=
  List.foldl (hornerStep o s xx) (o.int 0, o.int 0)

def sqEval {A : Type} (o : Ops A) (s x : A) (ks : List ℤ) : A :=
  let xx := o.mul (o.int 2) x
  let (a, b) := horner o s xx ks
  o.add (o.add (o.mul a a) (o.mul xx (o.mul a b))) (o.mul s (o.mul b b))

theorem sqEval_rel {A B : Type} (o : Ops A) (p : Ops B) (rel : A → B → Prop)
    (hi : ∀ k, rel (o.int k) (p.int k))
    (ha : ∀ {a b u v}, rel a u → rel b v → rel (o.add a b) (p.add u v))
    (hn : ∀ {a u}, rel a u → rel (o.neg a) (p.neg u))
    (hm : ∀ {a b u v}, rel a u → rel b v → rel (o.mul a b) (p.mul u v))
    {s x t y} (hs : rel s t) (hx : rel x y) (ks : List ℤ) :
    rel (sqEval o s x ks) (sqEval p t y ks) := by
  let xx := o.mul (o.int 2) x
  let yy := p.mul (p.int 2) y
  have hh : rel xx yy := hm (hi _) hx
  have hfold (cs : List ℤ) (ab : A × A) (uv : B × B)
      (h₁ : rel ab.1 uv.1) (h₂ : rel ab.2 uv.2) :
      let a := cs.foldl (hornerStep o s xx) ab
      let b := cs.foldl (hornerStep p t yy) uv
      rel a.1 b.1 ∧ rel a.2 b.2 := by
    induction cs generalizing ab uv with
    | nil => exact ⟨h₁, h₂⟩
    | cons k ks ih =>
      exact ih _ _ (ha (hi k) (hn (hm hs h₂))) (ha h₁ (hm hh h₂))
  obtain ⟨hu, hv⟩ := hfold ks (o.int 0, o.int 0) (p.int 0, p.int 0) (hi 0) (hi 0)
  exact ha (ha (hm hu hu) (hm hh (hm hu hv))) (hm hs (hm hv hv))

noncomputable def realOps : Ops ℝ := ⟨Int.cast, (· + ·), Neg.neg, (· * ·)⟩

noncomputable def realPairOps : Ops (ℝ × ℝ) :=
  ⟨fun k => (k, k), fun a b => (a.1 + b.1, a.2 + b.2),
    fun a => (-a.1, -a.2), fun a b => (a.1 * b.1, a.2 * b.2)⟩

theorem pairSq (s x : ℝ × ℝ) (ks : List ℤ) :
    sqEval realPairOps s x ks =
      (sqEval realOps s.1 x.1 ks, sqEval realOps s.2 x.2 ks) := by
  ext
  · exact sqEval_rel realPairOps realOps (fun a b => a.1 = b) (fun _ => rfl)
      (by rintro _ _ _ _ rfl rfl; rfl) (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl) rfl rfl ks
  · exact sqEval_rel realPairOps realOps (fun a b => a.2 = b) (fun _ => rfl)
      (by rintro _ _ _ _ rfl rfl; rfl) (by rintro _ _ rfl; rfl) (by rintro _ _ _ _ rfl rfl; rfl) rfl rfl ks

structure Jet where
  base : Box
  current : Box
  slope : Box

def jetOps : Ops Jet :=
  ⟨fun k => ⟨Box.ofInt k, Box.ofInt k, Box.ofInt 0⟩,
   fun a b => ⟨a.base.add b.base, a.current.add b.current, a.slope.add b.slope⟩,
   fun a => ⟨a.base.neg, a.current.neg, a.slope.neg⟩,
   fun a b => ⟨a.base.mul b.base, a.current.mul b.current,
     (a.slope.mul b.current).add (a.base.mul b.slope)⟩⟩

def Jet.Holds (d : ℝ) (q : Jet) (v : ℝ × ℝ) : Prop :=
  q.base.Holds v.1 ∧ q.current.Holds v.2 ∧
    ∃ a : ℝ, q.slope.Holds a ∧ v.2 = v.1 + a * d

theorem jetSq {d : ℝ} {S X : Jet} {s x : ℝ × ℝ} (hs : S.Holds d s) (hx : X.Holds d x)
    (ks : List ℤ) : (sqEval jetOps S X ks).Holds d
      (sqEval realOps s.1 x.1 ks, sqEval realOps s.2 x.2 ks) := by
  rw [← pairSq]
  refine sqEval_rel jetOps realPairOps (Jet.Holds d) ?_ ?_ ?_ ?_ hs hx ks
  · exact fun k => ⟨int_holds _, int_holds _, 0, int_holds 0, by simp [realPairOps]⟩
  · rintro a b u v ⟨h₁, h₂, p, hp, he⟩ ⟨g₁, g₂, q, hq, ge⟩
    exact ⟨add_holds h₁ g₁, add_holds h₂ g₂, p + q, add_holds hp hq, by dsimp [realPairOps]; rw [he, ge]; ring⟩
  · rintro a u ⟨h₁, h₂, p, hp, he⟩
    exact ⟨neg_holds h₁, neg_holds h₂, -p, neg_holds hp, by dsimp [realPairOps]; rw [he]; ring⟩
  · rintro a b u v ⟨h₁, h₂, p, hp, he⟩ ⟨g₁, g₂, q, hq, ge⟩
    exact ⟨mul_holds h₁ g₁, mul_holds h₂ g₂, p * v.2 + u.1 * q,
      add_holds (mul_holds hp g₂) (mul_holds h₁ hq), by dsimp [realPairOps]; rw [he, ge]; ring⟩

def mantissaLog (m : ℚ) : ℚ :=
  let t := (m - 1) / (m + 1)
  2 * (t + t^3/3 + t^5/5 + t^7/7 + t^9/9 + t^11/11 + t^13/13 +
    t^15 / (1 - t^2))

theorem mantissaLog_sound {m : ℚ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ (mantissaLog m : ℝ) := by
  have h₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set t : ℝ := ((m : ℝ) - 1) / ((m : ℝ) + 1) with ht
  have hh := Real.log_div_le_sum_range_add (div_nonneg (by linarith) (by linarith) : 0 ≤ t)
    ((div_lt_one (by linarith)).2 (by linarith)) 7
  rw [show (1 + t) / (1 - t) = (m : ℝ) by rw [ht]; field_simp; ring] at hh
  norm_num [Finset.sum_range_succ] at hh
  unfold mantissaLog
  push_cast
  change Real.log (m : ℝ) ≤
    2 * (t + t^3/3 + t^5/5 + t^7/7 + t^9/9 + t^11/11 + t^13/13 +
      t^15 / (1 - t^2))
  linarith only [hh]

def ratLog (a : ℤ) : ℚ :=
  let e : ℤ := (a.toNat.log2 : ℤ) - 48
  let u : ℚ := (a : ℚ) / (scale : ℚ)
  let m := u / (2 : ℚ) ^ e
  if 1 ≤ m then
    mantissaLog m + e * (if 0 ≤ e then 6931471808/10000000000 else 6931471803/10000000000)
  else u - 1

def upLog (a : ℤ) : ℤ := ⌈ratLog a * (scale : ℚ)⌉

theorem upLog_sound {a : ℤ} (ha : 0 < a) : Real.log (point a) ≤ point (upLog a) := by
  have hp : 0 < point a := div_pos (by exact_mod_cast ha) scale_pos
  suffices h : Real.log (point a) ≤ (ratLog a : ℝ) from h.trans ((le_div_iff₀ scale_pos).2 (by
    have := Int.le_ceil (ratLog a * (scale : ℚ)); exact_mod_cast this))
  unfold ratLog
  dsimp only
  split_ifs with hm he <;> push_cast
  rotate_left 2
  · exact Real.log_le_sub_one_of_pos hp
  all_goals
    have hb := mantissaLog_sound hm
    push_cast at hb
    rw [Real.log_div (show (a : ℝ) / scale ≠ 0 from hp.ne') (by positivity), Real.log_zpow,
      show (a : ℝ) / scale = point a from rfl] at hb
  · have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show (0 : ℝ) ≤ ((a.toNat.log2 : ℤ) - 48 : ℤ) by exact_mod_cast he)
    push_cast at this hb; linarith
  · have := mul_le_mul_of_nonpos_left Real.log_two_gt_d9.le
      (show (((a.toNat.log2 : ℤ) - 48 : ℤ) : ℝ) ≤ 0 by exact_mod_cast le_of_not_ge he)
    push_cast at this hb; linarith

structure Aff where
  top : ℤ
  slope : Box

def Aff.Holds (d : ℝ) (a : Aff) (x : ℝ) : Prop :=
  ∃ k : ℝ, a.slope.Holds k ∧ x ≤ point a.top + k * d

def Aff.zero : Aff := ⟨0, Box.at 0⟩
def Aff.add (a b : Aff) : Aff := ⟨a.top + b.top, a.slope.add b.slope⟩
def Aff.weight (k : ℕ) (a : Aff) : Aff := ⟨(k : ℤ) * a.top, (Box.ofInt k).mul a.slope⟩
def Aff.finish (d : Box) (a : Aff) : ℤ := a.top + (a.slope.mul d).hi

theorem aff_zero (d : ℝ) : Aff.zero.Holds d 0 := ⟨0, by simpa [Aff.zero] using at_holds 0, by simp [Aff.zero]⟩

theorem aff_add {a b : Aff} {d x y : ℝ} (ha : a.Holds d x) (hb : b.Holds d y) :
    (a.add b).Holds d (x + y) := by
  obtain ⟨u, hu, h₁⟩ := ha
  obtain ⟨v, hv, h₂⟩ := hb
  exact ⟨u + v, add_holds hu hv, by simp only [Aff.add, point_add]; linarith⟩

theorem aff_weight (k : ℕ) {a : Aff} {d x : ℝ} (ha : a.Holds d x) :
    (a.weight k).Holds d ((k : ℝ) * x) := by
  obtain ⟨u, hu, h₁⟩ := ha
  refine ⟨(k : ℝ) * u, mul_holds (int_holds (k : ℤ)) hu, ?_⟩
  simp only [Aff.weight, point, Int.cast_mul, Int.cast_natCast] at *
  convert mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k) using 1
  ring

theorem aff_finish {a : Aff} {D : Box} {d x : ℝ} (hd : D.Holds d) (ha : a.Holds d x) :
    x ≤ point (a.finish D) := by
  obtain ⟨k, hk, h⟩ := ha
  simpa [Aff.finish] using h.trans (add_le_add_right (mul_holds hk hd).2 (point a.top))

def logAff (centered : Bool) (q : Jet) : Aff :=
  let a := max 1 (if centered then q.base.hi else q.current.hi)
  ⟨upLog a, if centered then q.slope.mul (invPoint a) else Box.at 0⟩

theorem log_aff_bound {q : Jet} {d : ℝ} {v : ℝ × ℝ} (h : q.Holds d v)
    (hv : 0 < v.2) (centered : Bool) : (logAff centered q).Holds d (Real.log v.2) := by
  cases centered
  · let a := max 1 q.current.hi
    have ha : 0 < a := lt_of_lt_of_le Int.zero_lt_one (le_max_left ..)
    have hab : v.2 ≤ point a := h.2.1.2.trans (point_mono (le_max_right ..))
    refine ⟨0, ?_, ?_⟩
    · simpa [logAff] using at_holds 0
    · simpa [logAff, a] using (Real.log_le_log hv hab).trans (upLog_sound ha)
  · let a := max 1 q.base.hi
    have ha : 0 < a := lt_of_lt_of_le Int.zero_lt_one (le_max_left ..)
    have hp : 0 < point a := div_pos (by exact_mod_cast ha) scale_pos
    have hab : v.1 ≤ point a := h.1.2.trans (point_mono (le_max_right ..))
    obtain ⟨p, hp', he⟩ := h.2.2
    refine ⟨p * (point a)⁻¹, mul_holds hp' (inv_holds ha), ?_⟩
    have ht := Real.log_le_sub_one_of_pos (div_pos hv hp)
    rw [Real.log_div hv.ne' hp.ne'] at ht
    have hdiff : v.2 / point a - 1 ≤ (p * (point a)⁻¹) * d := by
      rw [he, add_div, div_eq_mul_inv (p * d)]
      linarith [show p * d * (point a)⁻¹ = p * (point a)⁻¹ * d by ring, (div_le_one hp).2 hab]
    change Real.log v.2 ≤ point (upLog a) + _
    linarith [upLog_sound ha]

def midpoint (X : Box) : ℤ := (X.lo + X.hi) / 2

end CertCheck.CircleGrid
