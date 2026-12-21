import Lean
import Mathlib.Data.Rat.Defs

namespace CertCheck

open Lean Elab Command Term Meta

def runCommands (cmds : Array String) : CommandElabM Unit := do
  for s in cmds do
    match Parser.runParserCategory (← getEnv) `command s "<generated>" with
    | .ok stx => elabCommand stx
    | .error e => throwError "generated command does not parse: {e}\n{s}"

instance : Inhabited (TermElabM (ℚ → ℚ → ℚ → ℚ → Bool)) := ⟨throwError "unreachable"⟩
instance : Inhabited (TermElabM String) := ⟨throwError "unreachable"⟩

def parseTerm (s : String) : TermElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `term s "<generated>" with
  | .ok stx => pure stx
  | .error e => throwError "generated term does not parse: {e}\n{s}"

unsafe def evalTest4Unsafe (s : String) : TermElabM (ℚ → ℚ → ℚ → ℚ → Bool) := do
  let q := Lean.mkConst ``Rat
  let ty ← mkArrow q (← mkArrow q (← mkArrow q (← mkArrow q (Lean.mkConst ``Bool))))
  evalTerm (ℚ → ℚ → ℚ → ℚ → Bool) ty (← parseTerm s)

@[implemented_by evalTest4Unsafe]
opaque evalTest4 (s : String) : TermElabM (ℚ → ℚ → ℚ → ℚ → Bool)

unsafe def evalStringUnsafe (s : String) : TermElabM String := do
  evalTerm String (Lean.mkConst ``String) (← parseTerm s)

@[implemented_by evalStringUnsafe]
opaque evalString (s : String) : TermElabM String

def ratLit (q : ℚ) : String :=
  if q.den = 1 then s!"({q.num} : ℚ)" else s!"({q.num} / {q.den} : ℚ)"

abbrev End := ℚ × String

def lit (q : ℚ) : End := (q, ratLit q)

def mid (a b : End) : End := lit ((a.1 + b.1) / 2)

inductive Shape where
  | leaf
  | node (c : Char) (l r : Shape)
  deriving Inhabited

def Shape.cells : Shape → Nat
  | .leaf => 1
  | .node _ l r => l.cells + r.cells

def Shape.code : Shape → String
  | .leaf => "."
  | .node c l r => l.code ++ r.code ++ c.toString

partial def search1 (ok : ℚ → ℚ → Bool) (c : Char) (lo hi : ℚ) : Nat → Except String Shape
  | 0 => if ok lo hi then .ok .leaf else .error s!"unresolved [{lo}, {hi}]"
  | d + 1 =>
    if ok lo hi then .ok .leaf else do
      let m := (lo + hi) / 2
      let l ← search1 ok c lo m d
      let r ← search1 ok c m hi d
      pure (.node c l r)

partial def search2 (ok : ℚ → ℚ → ℚ → ℚ → Bool) (uL uR yL yR : ℚ) : Nat → Except String Shape
  | 0 => if ok uL uR yL yR then .ok .leaf else .error s!"unresolved strip box {uL} {uR} {yL} {yR}"
  | d + 1 =>
    if ok uL uR yL yR then .ok .leaf else do
      let um := (uL + uR) / 2
      if ok um um yL yR then
        pure (.node 'u' (← search2 ok uL um yL yR d) (← search2 ok um uR yL yR d))
      else
        let ym := (yL + yR) / 2
        pure (.node 'y' (← search2 ok uL uR yL ym d) (← search2 ok uL uR ym yR d))

structure Box4 where
  uL : End
  uR : End
  yL : End
  yR : End

partial def cut (limit : Nat) (uLemma yLemma : String) (name : Nat → String) :
    Shape → Box4 → StateM (Array (Box4 × String)) String
  | s, b => do
    if s.cells ≤ limit then
      let k := (← get).size
      modify (·.push (b, s.code))
      return name k
    match s with
    | .leaf => unreachable!
    | .node c l r =>
      if c == 'u' then
        let m := mid b.uL b.uR
        let tl ← cut limit uLemma yLemma name l { b with uR := m }
        let tr ← cut limit uLemma yLemma name r { b with uL := m }
        return s!"({uLemma} {tl} {tr})"
      else
        let m := mid b.yL b.yR
        let tl ← cut limit uLemma yLemma name l { b with yR := m }
        let tr ← cut limit uLemma yLemma name r { b with yL := m }
        return s!"({yLemma} {tl} {tr})"

def twoDigits (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

end CertCheck
