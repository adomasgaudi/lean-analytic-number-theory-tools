import AnalyticTools.CertifiedArithmetic.Bisect

open AnalyticTools CertCheck CertCheck.CircleGrid

namespace CertCheck.Wide

open Bisect Formula AnalyticTools CertCheck.CircleGrid

def hasY : Formula → Bool
  | .u => false
  | .y => true
  | .const _ => false
  | .add a b => hasY a || hasY b
  | .neg a => hasY a
  | .mul a b => hasY a || hasY b
  | .inv a => hasY a
  | .exp a => hasY a
  | .sinhc a => hasY a
  | .log a => hasY a
  | .pos a => hasY a

def dOK : Formula → Bool
  | .add a b => dOK a && dOK b
  | .neg a => dOK a
  | .mul a b => dOK a && dOK b
  | .inv a => dOK a
  | .exp a => dOK a
  | .log a => dOK a
  | .sinhc a => !hasY a
  | .pos a => !hasY a
  | _ => true

def dY : Formula → Formula
  | .y => .const 1
  | .add a b => if !hasY a then dY b else if !hasY b then dY a else .add (dY a) (dY b)
  | .neg a => .neg (dY a)
  | .mul a b =>
    if !hasY a then .mul a (dY b) else if !hasY b then .mul (dY a) b
    else .add (.mul (dY a) b) (.mul a (dY b))
  | .inv a => .neg (.mul (dY a) (.inv (.mul a a)))
  | .exp a => .mul (dY a) (.exp a)
  | .log a => .mul (dY a) (.inv a)
  | _ => .const 0

private theorem noY_value {f : Formula} (h : hasY f = false) (u y y' : ℝ) :
    f.value u y = f.value u y' := by
  induction f with
  | u => rfl
  | y => simp [hasY] at h
  | const => rfl
  | add a b ia ib =>
    simp only [hasY, Bool.or_eq_false_iff] at h
    simp only [Formula.value, ia h.1, ib h.2]
  | neg a ia => simp only [hasY] at h; simp only [Formula.value, ia h]
  | mul a b ia ib =>
    simp only [hasY, Bool.or_eq_false_iff] at h
    simp only [Formula.value, ia h.1, ib h.2]
  | inv a ia => simp only [hasY] at h; simp only [Formula.value, ia h]
  | exp a ia => simp only [hasY] at h; simp only [Formula.value, ia h]
  | sinhc a ia => simp only [hasY] at h; simp only [Formula.value, ia h]
  | log a ia => simp only [hasY] at h; simp only [Formula.value, ia h]
  | pos a ia => simp only [hasY] at h; simp only [Formula.value, ia h]

private theorem noY_hasDeriv {f : Formula} (h : hasY f = false) (u y : ℝ) :
    HasDerivAt (fun t => f.value u t) 0 y := by
  have e : (fun t => f.value u t) = fun _ => f.value u y := funext fun t => noY_value h u t y
  rw [e]
  exact hasDerivAt_const _ _

private theorem invSigned_ne {M B : Box} {x : ℝ} (hx : M.Holds x) (h : Box.invSigned M = some B) :
    x ≠ 0 := by
  unfold Box.invSigned at h
  split at h
  · rename_i hp
    exact ((point_pos hp).trans_le hx.1).ne'
  · split at h
    · rename_i hn
      have hneg : point M.hi < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hn) scale_pos
      exact (hx.2.trans_lt hneg).ne
    · contradiction

section
variable {U Y : Box}

private theorem bounds_add {p q : Formula} {D : Box} (h : (Formula.add p q).bounds U Y = some D) :
    (∃ P, p.bounds U Y = some P) ∧ ∃ Q, q.bounds U Y = some Q := by
  cases hp : p.bounds U Y <;> cases hq : q.bounds U Y <;> simp [Formula.bounds, hp, hq] at h ⊢

private theorem bounds_mul {p q : Formula} {D : Box} (h : (Formula.mul p q).bounds U Y = some D) :
    (∃ P, p.bounds U Y = some P) ∧ ∃ Q, q.bounds U Y = some Q := by
  cases hp : p.bounds U Y <;> cases hq : q.bounds U Y <;> simp [Formula.bounds, hp, hq] at h ⊢

private theorem bounds_neg {p : Formula} {D : Box} (h : (Formula.neg p).bounds U Y = some D) :
    ∃ P, p.bounds U Y = some P := by
  cases hp : p.bounds U Y <;> simp [Formula.bounds, hp] at h ⊢

private theorem bounds_inv {p : Formula} {D : Box} (h : (Formula.inv p).bounds U Y = some D) :
    ∃ P, p.bounds U Y = some P ∧ Box.invSigned P = some D := by
  cases hp : p.bounds U Y <;> simp [Formula.bounds, hp] at h ⊢
  exact h
end

theorem dY_hasDeriv {U Y : Box} {u y : ℝ} (hu : U.Holds u) (hy : Y.Holds y) (f : Formula) :
    ∀ {D : Box}, dOK f = true → hasY f = true → (dY f).bounds U Y = some D →
      HasDerivAt (fun t => f.value u t) ((dY f).value u y) y := by
  induction f with
  | u => intro _ _ h; simp [hasY] at h
  | const => intro _ _ h; simp [hasY] at h
  | y =>
    intro _ _ _ _
    show HasDerivAt (fun t => t) (((1 : ℚ) : ℝ)) y
    simpa using hasDerivAt_id' y
  | add a b ia ib =>
    intro D hok hY hD
    simp only [dOK, Bool.and_eq_true] at hok
    cases ha : hasY a <;> cases hb : hasY b
    · simp [hasY, ha, hb] at hY
    · have e : dY (.add a b) = dY b := by simp [dY, ha]
      rw [e] at hD ⊢
      exact ((noY_hasDeriv ha u y).add (ib hok.2 hb hD)).congr_deriv (zero_add _)
    · have e : dY (.add a b) = dY a := by simp [dY, ha, hb]
      rw [e] at hD ⊢
      exact ((ia hok.1 ha hD).add (noY_hasDeriv hb u y)).congr_deriv (add_zero _)
    · have e : dY (.add a b) = .add (dY a) (dY b) := by simp [dY, ha, hb]
      rw [e] at hD ⊢
      obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := bounds_add hD
      exact (ia hok.1 ha hA).add (ib hok.2 hb hB)
  | neg a ia =>
    intro D hok hY hD
    simp only [dOK] at hok
    simp only [hasY] at hY
    obtain ⟨_, hA⟩ := bounds_neg hD
    exact (ia hok hY hA).neg
  | mul a b ia ib =>
    intro D hok hY hD
    simp only [dOK, Bool.and_eq_true] at hok
    cases ha : hasY a <;> cases hb : hasY b
    · simp [hasY, ha, hb] at hY
    · have e : dY (.mul a b) = .mul a (dY b) := by simp [dY, ha]
      rw [e] at hD ⊢
      obtain ⟨_, ⟨_, hB⟩⟩ := bounds_mul hD
      exact ((noY_hasDeriv ha u y).mul (ib hok.2 hb hB)).congr_deriv
        (by simp only [Formula.value]; ring)
    · have e : dY (.mul a b) = .mul (dY a) b := by simp [dY, ha, hb]
      rw [e] at hD ⊢
      obtain ⟨⟨_, hA⟩, _⟩ := bounds_mul hD
      exact ((ia hok.1 ha hA).mul (noY_hasDeriv hb u y)).congr_deriv
        (by simp only [Formula.value]; ring)
    · have e : dY (.mul a b) = .add (.mul (dY a) b) (.mul a (dY b)) := by simp [dY, ha, hb]
      rw [e] at hD ⊢
      obtain ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ := bounds_add hD
      obtain ⟨⟨_, hA⟩, _⟩ := bounds_mul h₁
      obtain ⟨_, ⟨_, hB⟩⟩ := bounds_mul h₂
      exact ((ia hok.1 ha hA).mul (ib hok.2 hb hB)).congr_deriv (by simp only [Formula.value])
  | inv a ia =>
    intro D hok hY hD
    simp only [dOK] at hok
    simp only [hasY] at hY
    obtain ⟨_, hM⟩ := bounds_neg hD
    obtain ⟨⟨_, hA⟩, ⟨_, hI⟩⟩ := bounds_mul hM
    obtain ⟨S, hS, hinv⟩ := bounds_inv hI
    have hne : a.value u y * a.value u y ≠ 0 :=
      invSigned_ne (Formula.bounds_sound hu hy (.mul a a) hS) hinv
    have hne' : a.value u y ≠ 0 := fun h0 => hne (by rw [h0, zero_mul])
    exact ((ia hok hY hA).inv hne').congr_deriv (by simp only [dY, Formula.value]; rw [pow_two, div_eq_mul_inv, neg_mul])
  | exp a ia =>
    intro D hok hY hD
    simp only [dOK] at hok
    simp only [hasY] at hY
    obtain ⟨⟨_, hA⟩, _⟩ := bounds_mul hD
    exact ((ia hok hY hA).exp).congr_deriv (by simp only [dY, Formula.value]; ring)
  | sinhc a _ =>
    intro D hok hY _
    simp only [dOK, Bool.not_eq_true'] at hok
    simp only [hasY] at hY
    rw [hok] at hY
    cases hY
  | log a ia =>
    intro D hok hY hD
    simp only [dOK] at hok
    simp only [hasY] at hY
    obtain ⟨⟨_, hA⟩, ⟨_, hI⟩⟩ := bounds_mul hD
    obtain ⟨S, hS, hinv⟩ := bounds_inv hI
    have hne : a.value u y ≠ 0 := invSigned_ne (Formula.bounds_sound hu hy a hS) hinv
    exact ((ia hok hY hA).log hne).congr_deriv (by simp only [dY, Formula.value]; rw [div_eq_mul_inv])
  | pos a _ =>
    intro D hok hY _
    simp only [dOK, Bool.not_eq_true'] at hok
    simp only [hasY] at hY
    rw [hok] at hY
    cases hY

def mvtLower (G D : Box) (yL y0 yR : ℚ) : ℚ :=
  (G.lo : ℚ) / (scale : ℚ) - max 0 (-(D.lo : ℚ) / (scale : ℚ)) * (yR - y0) -
    max 0 ((D.hi : ℚ) / (scale : ℚ)) * (y0 - yL)

def mvtOK (f : Formula) (U : Box) (yL yR : ℚ) : Bool :=
  match f.bounds U (qspan (Bisect.midpoint yL yR) (Bisect.midpoint yL yR)), (dY f).bounds U (qspan yL yR) with
  | some G, some D => decide (0 < mvtLower G D yL (Bisect.midpoint yL yR) yR)
  | _, _ => false

theorem mvt_sound {f : Formula} {U : Box} {yL yR : ℚ} (hok : dOK f = true)
    (hY : hasY f = true) (h : mvtOK f U yL yR = true) {u y : ℝ} (hu : U.Holds u)
    (hl : (yL : ℝ) ≤ y) (hr : y ≤ (yR : ℝ)) : 0 < f.value u y := by
  unfold mvtOK at h
  cases hG : f.bounds U (qspan (Bisect.midpoint yL yR) (Bisect.midpoint yL yR)) with
  | none => rw [hG] at h; cases h
  | some G =>
  cases hD : (dY f).bounds U (qspan yL yR) with
  | none => rw [hG, hD] at h; cases h
  | some D =>
  rw [hG, hD] at h
  have hq := of_decide_eq_true h
  set y0 : ℚ := Bisect.midpoint yL yR with hy0
  have hLR : (yL : ℝ) ≤ yR := hl.trans hr
  have h0 : (y0 : ℝ) = ((yL : ℝ) + yR) / 2 := by rw [hy0, Bisect.midpoint]; push_cast; ring
  have hL0 : (yL : ℝ) ≤ y0 := by rw [h0]; linarith
  have h0R : (y0 : ℝ) ≤ yR := by rw [h0]; linarith
  let φ := fun t => f.value u t
  have hφ0 : point G.lo ≤ φ y0 :=
    (Formula.bounds_sound hu (qspan_holds le_rfl le_rfl) f hG).1
  have key : ∀ t : ℝ, (yL : ℝ) ≤ t → t ≤ yR →
      HasDerivAt φ ((dY f).value u t) t ∧ D.Holds ((dY f).value u t) := fun t h₁ h₂ =>
    ⟨dY_hasDeriv hu (qspan_holds h₁ h₂) f hok hY hD,
      Formula.bounds_sound hu (qspan_holds h₁ h₂) _ hD⟩
  have mv : ∀ p q : ℝ, (yL : ℝ) ≤ p → p < q → q ≤ yR →
      ∃ d, D.Holds d ∧ φ q - φ p = d * (q - p) := by
    intro p q hp hpq hq
    obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope φ (fun t => (dY f).value u t) hpq
      (fun t ht => (key t (hp.trans ht.1) (ht.2.trans hq)).1.continuousAt.continuousWithinAt)
      (fun t ht => (key t (hp.trans ht.1.le) (ht.2.le.trans hq)).1)
    refine ⟨_, (key c (hp.trans hc.1.le) (hc.2.le.trans hq)).2, ?_⟩
    rw [he]
    field_simp [(sub_pos.mpr hpq).ne']
  set m₁ : ℝ := max 0 (-point D.lo) with hm₁
  set m₂ : ℝ := max 0 (point D.hi) with hm₂
  have hpos : 0 < point G.lo - m₁ * ((yR : ℝ) - y0) - m₂ * ((y0 : ℝ) - yL) := by
    have hc : (0 : ℝ) < ((mvtLower G D yL y0 yR : ℚ) : ℝ) := by exact_mod_cast hq
    simpa [mvtLower, point, hm₁, hm₂, neg_div] using hc
  have hm₁0 : 0 ≤ m₁ := le_max_left _ _
  have hm₂0 : 0 ≤ m₂ := le_max_left _ _
  have t₁ : 0 ≤ m₁ * ((yR : ℝ) - y0) := mul_nonneg hm₁0 (by linarith)
  have t₂ : 0 ≤ m₂ * ((y0 : ℝ) - yL) := mul_nonneg hm₂0 (by linarith)
  show 0 < φ y
  rcases lt_trichotomy y y0 with hlt | heq | hgt
  · obtain ⟨d, hd, he⟩ := mv y y0 hl hlt h0R
    have hdm : d ≤ m₂ := hd.2.trans (le_max_right _ _)
    have : d * ((y0 : ℝ) - y) ≤ m₂ * ((y0 : ℝ) - yL) :=
      (mul_le_mul_of_nonneg_right hdm (by linarith)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hm₂0)
    linarith
  · rw [heq]; linarith
  · obtain ⟨d, hd, he⟩ := mv y0 y hL0 hgt hr
    have hdm : -m₁ ≤ d := by
      have := le_max_right 0 (-point D.lo)
      linarith [hd.1]
    have : -(m₁ * ((yR : ℝ) - y0)) ≤ d * (y - y0) := by
      have h₁ : -m₁ * (y - y0) ≤ d * (y - y0) := mul_le_mul_of_nonneg_right hdm (by linarith)
      have h₂ : m₁ * (y - y0) ≤ m₁ * ((yR : ℝ) - y0) := mul_le_mul_of_nonneg_left (by linarith) hm₁0
      linarith
    linarith

end CertCheck.Wide
