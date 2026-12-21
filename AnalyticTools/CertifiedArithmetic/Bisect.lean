import AnalyticTools.CertifiedArithmetic.Formula

/-! Positivity of a formula on an interval, checked over an encoded bisection tree. -/

namespace CertCheck.Bisect

open Formula CircleGrid

inductive Tree where
  | leaf
  | splitU (left right : Tree)
  | splitY (left right : Tree)

def decode (data : String) : Option Tree := do
  let stack ← data.toList.foldlM (fun stack token =>
    match token, stack with
    | '.', _ => some (Tree.leaf :: stack)
    | 'u', right :: left :: rest => some (Tree.splitU left right :: rest)
    | 'y', right :: left :: rest => some (Tree.splitY left right :: rest)
    | _, _ => none) []
  match stack with
  | [tree] => some tree
  | _ => none

theorem of_decode {P : Prop} {d : String} {f : Tree → Bool} (hf : ∀ t, f t = true → P)
    (h : (match decode d with | some t => f t | none => false) = true) : P := by
  split at h
  · exact hf _ h
  · cases h

def midpoint (lo hi : ℚ) : ℚ := (lo + hi) / 2

def checkU (f : Formula) (lo hi : ℚ) : Tree → Bool
  | .leaf => f.positive (qspan lo hi) (qbox 0)
  | .splitU left right =>
    checkU f lo (midpoint lo hi) left && checkU f (midpoint lo hi) hi right
  | .splitY .. => false

theorem checkU_sound (f : Formula) (lo hi : ℚ) (tree : Tree)
    (h : checkU f lo hi tree = true) : PositiveU f lo hi := by
  induction tree generalizing lo hi with
  | leaf => exact positiveU_leaf (by simpa only [checkU] using h)
  | splitU left right ihL ihR =>
    simp only [checkU, Bool.and_eq_true] at h
    exact positiveU_split (ihL _ _ h.1) (ihR _ _ h.2)
  | splitY => simp [checkU] at h

def uGroupOK (f : Formula) (lo hi : ℚ) (data : String) : Bool :=
  match decode data with
  | some tree => checkU f lo hi tree
  | none => false

theorem uGroup_sound (f : Formula) (lo hi : ℚ) (data : String)
    (h : uGroupOK f lo hi data = true) : PositiveU f lo hi :=
  of_decode (checkU_sound f lo hi) h

def checkY (f : Formula) (lo hi : ℚ) : Tree → Bool
  | .leaf => f.positive (qbox 0) (qspan lo hi)
  | .splitY l r => checkY f lo (midpoint lo hi) l && checkY f (midpoint lo hi) hi r
  | .splitU .. => false

theorem checkY_sound (f : Formula) (lo hi : ℚ) (t : Tree) (h : checkY f lo hi t = true) :
    PositiveY f lo hi := by
  induction t generalizing lo hi with
  | leaf => exact positiveY_leaf (by simpa only [checkY] using h)
  | splitY l r ihL ihR =>
    simp only [checkY, Bool.and_eq_true] at h
    exact positiveY_split (ihL _ _ h.1) (ihR _ _ h.2)
  | splitU => simp [checkY] at h

def yGroupOK (f : Formula) (lo hi : ℚ) (data : String) : Bool :=
  match decode data with
  | some t => checkY f lo hi t
  | none => false

theorem yGroup_sound (f : Formula) (lo hi : ℚ) (data : String) (h : yGroupOK f lo hi data = true) :
    PositiveY f lo hi := by
  unfold yGroupOK at h
  cases hd : decode data with
  | none => rw [hd] at h; cases h
  | some t => rw [hd] at h; exact checkY_sound f lo hi t h

end CertCheck.Bisect
