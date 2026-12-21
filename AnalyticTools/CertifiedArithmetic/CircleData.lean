import AnalyticTools.CertifiedArithmetic.Interval
import AnalyticTools.CertifiedArithmetic.TaylorCompute

namespace CertCheck.Taylor

abbrev Ball := Int × Int
def ballOne : Ball := (unit, 0)
def ballAdd (a b : Ball) : Ball := (a.1 + b.1, a.2 + b.2)
def ballScale (a : Ball) (k : Int) : Ball := (k * a.1, absInt k * a.2)

def ballMul (a b : Ball) : Ball :=
  (a.1 * b.1 / unit, ceilDiv (a.2 * absInt b.1 + b.2 * absInt a.1 + a.2 * b.2) unit + 6)
def ballPow (a : Ball) : Nat → Ball
  | 0 => ballOne
  | n + 1 => ballMul (ballPow a n) a

def polyAdd {A : Type} (add : A → A → A) : List A → List A → List A
  | [], bs => bs
  | as, [] => as
  | a::as, b::bs => add a b :: polyAdd add as bs

def chebPair : Nat → List Int × List Int
  | 0 => ([1], [0, 1])
  | n + 1 =>
    let (a, b) := chebPair n
    (b, polyAdd (· + ·) (0 :: b.map (2*·)) (a.map (-·)))

def cheb (n : Nat) : List Int := (chebPair n).1

def harmonicsTerms (r : Ball) (k : Nat) : List Int → List (Ball × Nat)
  | [] => []
  | a :: as => (ballScale (ballPow r k) a, k) :: harmonicsTerms r (k + 1) as

def gram (ts : List (Ball × Nat)) : List (Ball × Nat) :=
  ts.flatMap fun (a, i) => ts.map fun (b, j) => (ballMul a b, (i - j) + (j - i))

def cosinePoly (ts : List (Ball × Nat)) : FixedPoly :=
  ts.foldr (fun (b, k) ps =>
    let midpoint := (cheb k).map (ballScale (b.1, 0))
    polyAdd ballAdd (polyAdd ballAdd midpoint [(0, b.2)]) ps) []

def harmonicData (r : Ball) (gs : List Int) : FixedPoly :=
  (cosinePoly (harmonicsTerms r 0 gs)).reverse

def normData (r : Ball) (p : List Int) : FixedPoly :=
  (cosinePoly (gram (harmonicsTerms r 0 p))).reverse
def weightData (r : Ball) (ws : List (List Int × Nat)) : List (FixedPoly × Nat) :=
  ws.map fun (p, w) => (normData r p, w)

def covers (l : Int) : List (Int × Int) → Bool
  | [] => decide (l = unit)
  | (a, b) :: cs => decide (l = a) && (decide (a ≤ b) && covers b cs)

noncomputable def Ball.Holds (a : Ball) (y : ℝ) : Prop :=
  |y - (a.1 : ℝ) / unit| ≤ (a.2 : ℝ) / unit

open CircleGrid in

def radiusBall (R : Box) : Ball :=
  ((R.lo + R.hi) * 2^63, (R.hi - R.lo) * 2^63)

open CircleGrid in

theorem radiusBall_holds {R : Box} {r : ℝ} (h : R.Holds r) : Ball.Holds (radiusBall R) r := by
  have hl := h.1
  have hu := h.2
  norm_num [point, scale] at hl hu
  norm_num [Ball.Holds, radiusBall, unit, abs_le]
  constructor <;> linarith only [hl, hu]

end Taylor

namespace TK

def FixedPoly.val (p : FixedPoly) : Taylor.FixedPoly :=
  p.map fun (a, e) => (a.val, e)

def weightsVal (ws : Weights) : List (Taylor.FixedPoly × Nat) :=
  ws.map fun (p, w) => (p.val, w)

def cellsVal (cs : List Cell) : List (Int × Int) :=
  cs.map fun (l, u) => (l.val, u.val)

theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by cases n <;> rfl

end CertCheck.TK
