import Lean
import AnalyticTools.CertifiedArithmetic.CosinePowers
import AnalyticTools.CertifiedArithmetic.RationalExp
import AnalyticTools.CertifiedArithmetic.LogModel
import AnalyticTools.CertifiedArithmetic.CosineData
import AnalyticTools.CertifiedArithmetic.Gen

/-! Partition search for upper bounds of weighted logarithms on a circle, and its source printer. -/

namespace CertCheck

open Lean Elab Term Meta CircleGrid

unsafe def evalRatsUnsafe (s : String) : TermElabM (List ℚ) := do
  evalTerm (List ℚ) (mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``Rat)) (← parseTerm s)

instance : Inhabited (TermElabM (List ℚ)) := ⟨throwError "unreachable"⟩

@[implemented_by evalRatsUnsafe]
opaque evalRats (s : String) : TermElabM (List ℚ)

theorem cells_nil (H : TK.FixedPoly) (W : TK.Weights) (T : TK.Signed) : TK.cellsOK H W T [] = true := rfl

theorem cells_cons {H : TK.FixedPoly} {W : TK.Weights} {T : TK.Signed} {c : TK.Cell} {cs : List TK.Cell}
    (h : TK.cellsOK H W T [c] = true) (t : TK.cellsOK H W T cs = true) :
    TK.cellsOK H W T (c :: cs) = true := by
  simp only [TK.cellsOK, List.all_cons, List.all_nil, Bool.and_true] at h t ⊢
  rw [h, t]; rfl

theorem box_ok (x : ℚ) (lo hi : ℤ)
    (h : (decide (|x / RatExp.expN x| ≤ 1) && decide ((RatExp.expBox x).lo = lo) &&
      decide ((RatExp.expBox x).hi = hi)) = true) :
    (⟨lo, hi⟩ : Box).Holds (Real.exp x) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hx, hl⟩, hh⟩ := h
  have := RatExp.expBox_holds x hx
  unfold Box.Holds at this ⊢
  rw [hl, hh] at this
  exact this

theorem target_ok (c : ℚ) (N : ℕ) (h : decide ((N : ℚ) ≤ 200000000 * c * 2 ^ 112) = true) :
    ((TK.Signed.pos N).val : ℝ) / Taylor.unit ≤ 200000000 * (c : ℝ) := by
  have h' := of_decide_eq_true h
  have hc : ((N : ℚ) : ℝ) ≤ ((200000000 * c * 2 ^ 112 : ℚ) : ℝ) := by exact_mod_cast h'
  push_cast at hc
  simp only [TK.Signed.val, Taylor.unit]
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

theorem all_nil {α : Type} (P : α → Prop) : ∀ x ∈ ([] : List α), P x := by simp

theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := List.forall_mem_cons.mpr ⟨h, t⟩

def toSigned (a : Int) : TK.Signed := if 0 ≤ a then .pos a.toNat else .neg a.natAbs

def signedSrc : TK.Signed → String
  | .pos n => s!".pos {n}"
  | .neg n => s!".neg {n}"

def toFixed (p : Taylor.FixedPoly) : TK.FixedPoly := p.map fun (a, e) => (toSigned a, e.toNat)

def fixedSrc (p : TK.FixedPoly) : String :=
  "[" ++ ", ".intercalate (p.map fun (a, e) => s!"({signedSrc a}, {e})") ++ "]"

def weightsSrc (ws : TK.Weights) : String :=
  "[" ++ ",\n  ".intercalate (ws.map fun (p, w) => s!"({fixedSrc p}, {w})") ++ "]"

def offset (l : Int) : Int :=
  (((0x9E3779B97F4A7C15 * ((l % 2^64).toNat + 1)) % 2^59) ||| 2^59 ||| 1 : Nat)

partial def tkSplit (ok : Int → Int → Bool) (l u : Int) : Nat → Option (List (Int × Int))
  | 0 => if ok l u then some [(l, u)] else none
  | d + 1 =>
    if ok l u then some [(l, u)] else do
      let m := (l + u) / 2 + offset l
      let a ← tkSplit ok l m d
      let b ← tkSplit ok m u d
      pure (a ++ b)

def capPlan (gs : List Int) (ws : CertCheck.Weights) (lo hi : Int) (N : Nat) (depth : Nat) : String :=
  let n := ws.foldl (fun m pw => max m pw.1.length) gs.length
  let P := TK.radiusPowers (Taylor.radiusBall ⟨lo, hi⟩) n
  let H := toFixed (TK.harmonicData P gs)
  let W : TK.Weights := ws.map fun pw => let q := TKSplit.oneWeight P pw; (toFixed q.1, q.2)
  let T : TK.Signed := .pos N
  let ok l u := TK.cellsOK H W T [(toSigned l, toSigned u)]
  match tkSplit ok (-Taylor.unit) Taylor.unit depth with
  | none => "FAIL"
  | some cells =>
    s!"{n}@@@{fixedSrc H}@@@{weightsSrc W}@@@" ++
      ";".intercalate (cells.map fun (l, u) => s!"({signedSrc (toSigned l)}, {signedSrc (toSigned u)})")

unsafe def evalStrExprUnsafe (e : Expr) : MetaM String := evalExpr String (Lean.mkConst ``String) e

@[implemented_by evalStrExprUnsafe]
opaque evalStrExpr (e : Expr) : MetaM String

def setOpts : String := "set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n"

end CertCheck
