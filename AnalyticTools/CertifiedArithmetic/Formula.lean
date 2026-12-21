import AnalyticTools.CertifiedArithmetic.PolyValue
import AnalyticTools.RealAnalysis.Sinhc

open AnalyticTools CertCheck CertCheck.CircleGrid

namespace CertCheck

open AnalyticTools CertCheck.CircleGrid

def Box.inv (b : Box) : Box := ⟨(invPoint b.hi).lo, (invPoint b.lo).hi⟩

theorem box_inv {b : Box} {x : ℝ} (h : b.Holds x) (hb : 0 < b.lo) :
    (Box.inv b).Holds x⁻¹ := by
  have hp : 0 < point b.lo := div_pos (by exact_mod_cast hb) scale_pos
  have hx := hp.trans_le h.1
  have hu : 0 < b.hi := hb.trans_le (le_of_point_le (h.1.trans h.2))
  exact ⟨(inv_holds hu).1.trans (inv_anti₀ hx h.2),
    (inv_anti₀ hp h.1).trans (inv_holds hb).2⟩

theorem point_pos {a : ℤ} (h : 0 < a) : 0 < point a :=
  div_pos (by exact_mod_cast h) scale_pos

def Box.invSigned (a : Box) : Option Box :=
  if 0 < a.lo then some (Box.inv a)
  else if a.hi < 0 then some (Box.inv a.neg).neg
  else none

theorem invSigned_sound {a b : Box} {x : ℝ} (ha : a.Holds x)
    (h : Box.invSigned a = some b) : b.Holds x⁻¹ := by
  unfold Box.invSigned at h
  split at h
  · rcases Option.some.inj h with rfl
    exact box_inv ha (by assumption)
  · split at h
    · rcases Option.some.inj h with rfl
      simpa only [inv_neg, neg_neg] using neg_holds (box_inv (neg_holds ha) (by simp [Box.neg]; omega))
    · contradiction

def Box.maxZero (a : Box) : Box := ⟨max 0 a.lo, max 0 a.hi⟩

theorem maxZero_sound {a : Box} {x : ℝ} (ha : a.Holds x) :
    (Box.maxZero a).Holds (max 0 x) := by
  have hm (i : ℤ) : point (max 0 i) = max 0 (point i) := by
    rcases le_total 0 i with h | h
    · simp [max_eq_right h, max_eq_right (by simpa using point_mono h)]
    · simp [max_eq_left h, max_eq_left (by simpa using point_mono h)]
  exact ⟨by simpa only [Box.maxZero, hm] using max_le_max le_rfl ha.1,
    by simpa only [Box.maxZero, hm] using max_le_max le_rfl ha.2⟩

def qbox (a : ℚ) : Box := ⟨⌊a * (scale : ℚ)⌋, ⌈a * (scale : ℚ)⌉⟩

theorem qbox_sound (a : ℚ) : (qbox a).Holds (a : ℝ) := by
  unfold Box.Holds qbox point
  have h := Int.floor_le (a * (scale : ℚ))
  have h' := Int.le_ceil (a * (scale : ℚ))
  exact ⟨(div_le_iff₀ scale_pos).mpr (by exact_mod_cast h),
    (le_div_iff₀ scale_pos).mpr (by exact_mod_cast h')⟩

def expRatSum (x : ℚ) : ℚ :=
  (List.range 12 |>.map (fun j => x^j / (j.factorial : ℚ))).sum

def expSmall (x : ℚ) : Box :=
  let v := expRatSum x
  let e := (13 / (479001600 * 12) : ℚ) * |x|^12
  ⟨(qbox (v - e)).lo, (qbox (v + e)).hi⟩

theorem expSmall_sound {x : ℚ} (h : |x| ≤ 1) : (expSmall x).Holds (Real.exp (x : ℝ)) := by
  have h' : |(x : ℝ)| ≤ 1 := by exact_mod_cast h
  have hs := exp_sum_bounds h'
  have he : (expRatSum x : ℝ) = expSum (x : ℝ) := by
    norm_num [expRatSum, expSum, List.range_succ, Finset.sum_range_succ, Nat.factorial]
    ring
  have hl := (qbox_sound (expRatSum x - (13 / (479001600 * 12) : ℚ) * |x|^12)).1
  have hu := (qbox_sound (expRatSum x + (13 / (479001600 * 12) : ℚ) * |x|^12)).2
  push_cast at hl hu
  rw [he] at hl hu
  exact ⟨hl.trans hs.1, hs.2.trans hu⟩

def expPoint (fuel : ℕ) (x : ℚ) : Option Box :=
  if |x| ≤ 1 then some (expSmall x)
  else match fuel with
  | 0 => none
  | k + 1 => (expPoint k (x / 2)).map (fun a => a.mul a)

theorem expPoint_sound {n : ℕ} {x : ℚ} {b : Box} (h : expPoint n x = some b) :
    b.Holds (Real.exp (x : ℝ)) := by
  induction n generalizing x b with
  | zero => unfold expPoint at h; split_ifs at h with hs <;> cases h; exact expSmall_sound hs
  | succ n ih =>
    unfold expPoint at h; split_ifs at h with hs
    · cases h; exact expSmall_sound hs
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [show (x : ℝ) = 2 * ((x / 2 : ℚ) : ℝ) by push_cast; ring]
      exact exp_two_box (ih ha)

def Box.exp (a : Box) : Option Box := do
  let lo ← expPoint 16 ((a.lo : ℚ) / (scale : ℚ))
  let hi ← expPoint 16 ((a.hi : ℚ) / (scale : ℚ))
  return ⟨lo.lo, hi.hi⟩

theorem expBox_sound {a b : Box} {x : ℝ} (ha : a.Holds x) (h : Box.exp a = some b) :
    b.Holds (Real.exp x) := by
  unfold Box.exp at h
  cases h₁ : expPoint 16 ((a.lo : ℚ) / (scale : ℚ)) <;> simp [h₁] at h
  rename_i A
  cases h₂ : expPoint 16 ((a.hi : ℚ) / (scale : ℚ)) <;> simp [h₂] at h
  rename_i B
  subst b
  have hl := (expPoint_sound h₁).1
  have hu := (expPoint_sound h₂).2
  push_cast at hl hu
  exact ⟨hl.trans (Real.exp_le_exp.mpr ha.1), (Real.exp_le_exp.mpr ha.2).trans hu⟩

def Box.log (a : Box) : Option Box :=
  if 0 < a.lo then some ⟨-upLog ((Box.inv a).hi), upLog a.hi⟩ else none

theorem logBox_sound {a b : Box} {x : ℝ} (ha : a.Holds x) (h : Box.log a = some b) :
    b.Holds (Real.log x) := by
  unfold Box.log at h
  split at h
  · rename_i hpos
    rcases Option.some.inj h with rfl
    have hx : 0 < x := (point_pos hpos).trans_le ha.1
    have hi := box_inv ha hpos
    have hu : 0 < a.hi := hpos.trans_le (le_of_point_le (ha.1.trans ha.2))
    have hi' : 0 < (Box.inv a).hi := by
      by_contra! hle
      have hh := hi.2.trans (point_mono hle)
      rw [point_zero] at hh
      exact (not_le_of_gt (inv_pos.mpr hx)) hh
    refine ⟨?_, (Real.log_le_log hx ha.2).trans (upLog_sound hu)⟩
    have hl := (Real.log_le_log (inv_pos.mpr hx) hi.2).trans (upLog_sound hi')
    simpa [Real.log_inv] using neg_le_neg hl
  · contradiction

def Box.sinh (a : Box) : Option Box := do
  let e ← Box.exp a
  let f ← Box.exp a.neg
  return (e.sub f).mul (qbox (1 / 2))

theorem sinhBox_sound {a b : Box} {x : ℝ} (ha : a.Holds x) (h : Box.sinh a = some b) :
    b.Holds (Real.sinh x) := by
  unfold Box.sinh at h
  cases he : Box.exp a <;> simp [he] at h
  cases hf : Box.exp a.neg <;> simp [hf] at h
  subst b
  rw [Real.sinh_eq, div_eq_mul_inv]
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, one_div, Rat.cast_inv] using
    mul_holds (sub_holds (expBox_sound ha he) (expBox_sound (neg_holds ha) hf)) (qbox_sound (1 / 2))

def sinhcPoint (i : ℤ) : Option Box := do
  let b ← Box.sinh (Box.at i)
  return b.mul (invPoint i)

theorem sinhcPoint_sound {i : ℤ} {b : Box} (hi : 0 < i)
    (h : sinhcPoint i = some b) : b.Holds (AnalyticTools.sinhc (point i)) := by
  unfold sinhcPoint at h
  cases he : Box.sinh (Box.at i) <;> simp [he] at h
  subst b
  rw [AnalyticTools.sinhc, if_neg (point_pos hi).ne', div_eq_mul_inv]
  exact mul_holds (sinhBox_sound (at_holds _) he) (inv_holds hi)

def Box.sinhcPos (a : Box) : Option Box := do
  if 0 < a.lo then
    let l ← sinhcPoint a.lo
    let u ← sinhcPoint a.hi
    return ⟨l.lo, u.hi⟩
  else none

theorem sinhcBox_sound {a b : Box} {x : ℝ} (ha : a.Holds x) (h : Box.sinhcPos a = some b) :
    b.Holds (AnalyticTools.sinhc x) := by
  unfold Box.sinhcPos at h
  split at h
  · rename_i hpos
    cases hl : sinhcPoint a.lo <;> simp [hl] at h
    cases hu : sinhcPoint a.hi <;> simp [hu] at h
    subst b
    have hu' := hpos.trans_le (le_of_point_le (ha.1.trans ha.2))
    have hx := (point_pos hpos).trans_le ha.1
    exact ⟨(sinhcPoint_sound hpos hl).1.trans (AnalyticTools.sinhc_mono_of_pos (point_pos hpos) ha.1),
      (AnalyticTools.sinhc_mono_of_pos hx ha.2).trans (sinhcPoint_sound hu' hu).2⟩
  · contradiction

inductive Formula where
  | u | y
  | const (a : ℚ)
  | add (a b : Formula)
  | neg (a : Formula)
  | mul (a b : Formula)
  | inv (a : Formula)
  | exp (a : Formula)
  | sinhc (a : Formula)
  | log (a : Formula)
  | pos (a : Formula)

noncomputable def Formula.value (u y : ℝ) : Formula → ℝ
  | .u => u
  | .y => y
  | .const a => a
  | .add a b => a.value u y + b.value u y
  | .neg a => -a.value u y
  | .mul a b => a.value u y * b.value u y
  | .inv a => (a.value u y)⁻¹
  | .exp a => Real.exp (a.value u y)
  | .sinhc a => AnalyticTools.sinhc (a.value u y)
  | .log a => Real.log (a.value u y)
  | .pos a => max 0 (a.value u y)

def Formula.bounds (U Y : Box) : Formula → Option Box
  | .u => some U
  | .y => some Y
  | .const a => some (qbox a)
  | .add a b => do return (← a.bounds U Y).add (← b.bounds U Y)
  | .neg a => do return (← a.bounds U Y).neg
  | .mul a b => do return (← a.bounds U Y).mul (← b.bounds U Y)
  | .inv a => do Box.invSigned (← a.bounds U Y)
  | .exp a => do Box.exp (← a.bounds U Y)
  | .sinhc a => do Box.sinhcPos (← a.bounds U Y)
  | .log a => do Box.log (← a.bounds U Y)
  | .pos a => do return Box.maxZero (← a.bounds U Y)

theorem Formula.bounds_sound {U Y B : Box} {u y : ℝ} (hu : U.Holds u) (hy : Y.Holds y)
    (f : Formula) (h : f.bounds U Y = some B) : B.Holds (f.value u y) := by
  induction f generalizing B <;> simp only [Formula.bounds, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at h
  case u => exact h ▸ hu
  case y => exact h ▸ hy
  case const a => exact h ▸ qbox_sound a
  case add a b ia ib => obtain ⟨A, hA, B', hB, rfl⟩ := h; exact add_holds (ia hA) (ib hB)
  case neg a ia => obtain ⟨A, hA, rfl⟩ := h; exact neg_holds (ia hA)
  case mul a b ia ib => obtain ⟨A, hA, B', hB, rfl⟩ := h; exact mul_holds (ia hA) (ib hB)
  case inv a ia => obtain ⟨A, hA, h⟩ := h; exact invSigned_sound (ia hA) h
  case exp a ia => obtain ⟨A, hA, h⟩ := h; exact expBox_sound (ia hA) h
  case sinhc a ia => obtain ⟨A, hA, h⟩ := h; exact sinhcBox_sound (ia hA) h
  case log a ia => obtain ⟨A, hA, h⟩ := h; exact logBox_sound (ia hA) h
  case pos a ia => obtain ⟨A, hA, rfl⟩ := h; exact maxZero_sound (ia hA)

def Formula.positive (f : Formula) (U Y : Box) : Bool :=
  ((f.bounds U Y).map (fun b => decide (0 < b.lo))).getD false

theorem Formula.positive_sound {U Y : Box} {u y : ℝ} (hu : U.Holds u) (hy : Y.Holds y)
    (f : Formula) (h : f.positive U Y = true) : 0 < f.value u y := by
  cases he : f.bounds U Y with
  | none => simp [Formula.positive, he] at h
  | some B =>
    have hp : 0 < B.lo := by simpa [Formula.positive, he] using h
    exact (point_pos hp).trans_le (f.bounds_sound hu hy he).1

namespace Formula

instance instAdd_belowCertScalar : Add Formula := ⟨.add⟩
instance instNeg_belowCertScalar : Neg Formula := ⟨.neg⟩
instance instSub_belowCertScalar : Sub Formula := ⟨fun a b => .add a (.neg b)⟩
instance instMul_belowCertScalar : Mul Formula := ⟨.mul⟩
instance instDiv_belowCertScalar : Div Formula := ⟨fun a b => .mul a (.inv b)⟩
instance instOfNat_belowCertScalar (n : ℕ) : OfNat Formula n := ⟨.const n⟩

def sq (a : Formula) : Formula := a * a
def cube (a : Formula) : Formula := a * a * a
def sinh (a : Formula) : Formula := (.exp a - .exp (-a)) / 2
def cosh (a : Formula) : Formula := (.exp a + .exp (-a)) / 2
def Fsum (fs : List Formula) : Formula := fs.foldr (·+·) 0

variable {u y : ℝ}

@[simp] theorem value_add (a b : Formula) : (a + b).value u y = a.value u y + b.value u y := rfl

@[simp] theorem value_neg (a : Formula) : (-a).value u y = -a.value u y := rfl

@[simp] theorem value_sub (a b : Formula) : (a - b).value u y = a.value u y - b.value u y := rfl

@[simp] theorem value_mul (a b : Formula) : (a * b).value u y = a.value u y * b.value u y := rfl

@[simp] theorem value_div (a b : Formula) : (a / b).value u y = a.value u y / b.value u y := rfl

@[simp] theorem value_nat (n : ℕ) : (OfNat.ofNat n : Formula).value u y = n := by
  simp [OfNat.ofNat, Formula.value]

@[simp] theorem value_sq (a : Formula) : a.sq.value u y = a.value u y ^ 2 := by simp [sq, pow_two]

@[simp] theorem value_cube (a : Formula) : a.cube.value u y = a.value u y ^ 3 := by simp [cube, pow_succ]

@[simp] theorem value_sinh (a : Formula) : a.sinh.value u y = Real.sinh (a.value u y) := by
  simp [sinh, Real.sinh_eq, Formula.value]

@[simp] theorem value_cosh (a : Formula) : a.cosh.value u y = Real.cosh (a.value u y) := by
  simp [cosh, Real.cosh_eq, Formula.value]

@[simp] theorem value_Fsum (fs : List Formula) :
    (Fsum fs).value u y = (fs.map (value u y)).sum := by
  induction fs with
  | nil => change ((0 : ℚ) : ℝ) = 0; norm_num
  | cons a fs ih => simpa [Fsum] using congrArg (a.value u y + ·) ih

end Formula

def qspan (l r : ℚ) : Box := ⟨(qbox l).lo, (qbox r).hi⟩

theorem qspan_holds {l r : ℚ} {v : ℝ} (hl : (l : ℝ) ≤ v) (hr : v ≤ (r : ℝ)) :
    (qspan l r).Holds v :=
  ⟨(qbox_sound l).1.trans hl, hr.trans (qbox_sound r).2⟩

def PositiveU (f : Formula) (l r : ℚ) : Prop :=
  ∀ u : ℝ, (l : ℝ) ≤ u → u ≤ (r : ℝ) → 0 < f.value u 0

def PositiveY (f : Formula) (l r : ℚ) : Prop :=
  ∀ y : ℝ, (l : ℝ) ≤ y → y ≤ (r : ℝ) → 0 < f.value 0 y

theorem positiveU_leaf {f : Formula} {l r : ℚ}
    (h : f.positive (qspan l r) (qbox 0) = true) : PositiveU f l r :=
  fun _ hl hr => Formula.positive_sound (qspan_holds hl hr) (by simpa using qbox_sound 0) f h

theorem positiveY_leaf {f : Formula} {l r : ℚ}
    (h : f.positive (qbox 0) (qspan l r) = true) : PositiveY f l r :=
  fun _ hl hr => Formula.positive_sound (by simpa using qbox_sound 0) (qspan_holds hl hr) f h

theorem positiveU_split {f : Formula} {l m r : ℚ}
    (hl : PositiveU f l m) (hr : PositiveU f m r) : PositiveU f l r := by
  intro u h₁ h₂
  rcases le_total u (m : ℝ) with h | h
  · exact hl u h₁ h
  · exact hr u h h₂

theorem positiveY_split {f : Formula} {l m r : ℚ}
    (hl : PositiveY f l m) (hr : PositiveY f m r) : PositiveY f l r := by
  intro y h₁ h₂
  rcases le_total y (m : ℝ) with h | h
  · exact hl y h₁ h
  · exact hr y h h₂

end CertCheck
