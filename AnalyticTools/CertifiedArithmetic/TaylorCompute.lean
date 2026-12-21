namespace CertCheck

abbrev Weights := List (List Int × Nat)

namespace Taylor

def ceilDiv (a b : Int) : Int := -((-a) / b)

def unit : Int := 2^112
def absInt (x : Int) : Int := x.natAbs

abbrev FixedPoly := List (Int × Int)

def searchLog2 (w lo : Nat) : Nat → Nat
  | 0 => lo
  | n + 1 =>
    let mid := lo + 2^n
    searchLog2 w (if 2^mid ≤ w then mid else lo) n

def fastLog2 (w : Nat) : Nat :=
  if w = 0 then 0 else if w < 2^256 then searchLog2 w 0 8 else w.log2

end Taylor
end CertCheck

namespace CertCheck.TK

def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  Nat.casesOn n (k 0) (fun n => k (Nat.succ n))

inductive Signed where
  | pos (magnitude : Nat)
  | neg (magnitude : Nat)

namespace Signed

def val : Signed → Int
  | .pos n => (n : Int)
  | .neg n => -(n : Int)

def positivePart : Signed → Nat
  | .pos n => n
  | .neg _ => 0

def force {α : Type} (x : Signed) (k : Signed → α) : α :=
  match x with
  | .pos n => withNat n (fun n => k (.pos n))
  | .neg n => withNat n (fun n => k (.neg n))

def diff (a b : Nat) : Signed :=
  cond (Nat.ble b a) (.pos (Nat.sub a b)) (.neg (Nat.sub b a))

def add : Signed → Signed → Signed
  | .pos a, .pos b => .pos (Nat.add a b)
  | .neg a, .neg b => .neg (Nat.add a b)
  | .pos a, .neg b | .neg b, .pos a => diff a b

def flip : Signed → Signed
  | .pos a => .neg a
  | .neg a => .pos a

def mul : Signed → Signed → Signed
  | .pos a, .pos b | .neg a, .neg b => .pos (Nat.mul a b)
  | .pos a, .neg b | .neg a, .pos b => .neg (Nat.mul a b)

def times (n : Nat) : Signed → Signed
  | .pos a => .pos (Nat.mul a n)
  | .neg a => .neg (Nat.mul a n)

def le : Signed → Signed → Bool
  | .pos a, .pos b => Nat.ble a b
  | .neg a, .neg b => Nat.ble b a
  | .neg _, .pos _ => true
  | .pos a, .neg b => Nat.beq (Nat.add a b) 0

def ceilNat (n d : Nat) : Nat := Nat.div (Nat.add n (Nat.sub d 1)) d

def floor (d : Nat) : Signed → Signed
  | .pos a => .pos (Nat.div a d)
  | .neg a => .neg (ceilNat a d)

def ceil (d : Nat) : Signed → Signed
  | .pos a => .pos (ceilNat a d)
  | .neg a => .neg (Nat.div a d)

end Signed

def unit : Nat := 5192296858534827628530496329220096
def zero : Signed := .pos 0
def absolute : Signed → Nat
  | .pos n | .neg n => n

structure Coeffs where
  c0 : Signed
  c1 : Signed
  c2 : Signed
  c3 : Signed
  c4 : Signed
  c5 : Signed

def Coeffs.constant (x : Signed) : Coeffs := ⟨x, zero, zero, zero, zero, zero⟩
def Coeffs.map (f : Signed → Signed) (p : Coeffs) : Coeffs :=
  ⟨f p.c0, f p.c1, f p.c2, f p.c3, f p.c4, f p.c5⟩
def Coeffs.add (p q : Coeffs) : Coeffs :=
  ⟨p.c0.add q.c0, p.c1.add q.c1, p.c2.add q.c2, p.c3.add q.c3, p.c4.add q.c4, p.c5.add q.c5⟩
def Coeffs.size (p : Coeffs) : Nat :=
  absolute p.c0 + absolute p.c1 + absolute p.c2 + absolute p.c3 + absolute p.c4 + absolute p.c5

def Coeffs.low (p q : Coeffs) : Coeffs :=
  ⟨p.c0.mul q.c0,
   (p.c0.mul q.c1).add (p.c1.mul q.c0),
   ((p.c0.mul q.c2).add (p.c1.mul q.c1)).add (p.c2.mul q.c0),
   (((p.c0.mul q.c3).add (p.c1.mul q.c2)).add (p.c2.mul q.c1)).add (p.c3.mul q.c0),
   ((((p.c0.mul q.c4).add (p.c1.mul q.c3)).add (p.c2.mul q.c2)).add (p.c3.mul q.c1)).add (p.c4.mul q.c0),
   (((((p.c0.mul q.c5).add (p.c1.mul q.c4)).add (p.c2.mul q.c3)).add (p.c3.mul q.c2)).add (p.c4.mul q.c1)).add (p.c5.mul q.c0)⟩

def Coeffs.high (p q : Coeffs) : Coeffs :=
  ⟨((((p.c1.mul q.c5).add (p.c2.mul q.c4)).add (p.c3.mul q.c3)).add (p.c4.mul q.c2)).add (p.c5.mul q.c1),
   (((p.c2.mul q.c5).add (p.c3.mul q.c4)).add (p.c4.mul q.c3)).add (p.c5.mul q.c2),
   ((p.c3.mul q.c5).add (p.c4.mul q.c4)).add (p.c5.mul q.c3),
   (p.c4.mul q.c5).add (p.c5.mul q.c4), p.c5.mul q.c5, zero⟩

structure Model where
  coeff : Coeffs
  err : Nat

def Model.force {α : Type} (m : Model) (k : Model → α) : α :=
  m.coeff.c0.force fun c0 => m.coeff.c1.force fun c1 => m.coeff.c2.force fun c2 =>
  m.coeff.c3.force fun c3 => m.coeff.c4.force fun c4 => m.coeff.c5.force fun c5 =>
  withNat m.err fun err => k ⟨⟨c0, c1, c2, c3, c4, c5⟩, err⟩

def Model.point (a : Signed) : Model := ⟨Coeffs.constant a, 0⟩
def Model.add (a b : Model) : Model := ⟨a.coeff.add b.coeff, a.err + b.err⟩
def Model.scale (a : Model) (k : Signed) : Model :=
  ⟨a.coeff.map (k.mul ·), absolute k * a.err⟩
def Model.div (a : Model) (d : Nat) : Model :=
  ⟨a.coeff.map (·.floor d), Signed.ceilNat a.err d + 6⟩

def Model.mul (a b : Model) : Model :=
  let err := (a.coeff.high b.coeff).size + a.err * b.coeff.size + b.err * a.coeff.size + a.err * b.err
  ⟨(a.coeff.low b.coeff).map (·.floor unit), Signed.ceilNat err unit + 6⟩

def Model.mag (a : Model) : Nat := a.coeff.size + a.err

def Model.upper (a : Model) : Signed :=
  let p := a.coeff
  p.c0.add (.pos (absolute p.c1 + p.c2.positivePart + absolute p.c3 +
    p.c4.positivePart + absolute p.c5 + a.err))

def Model.linear (a : Model) (c h : Signed) : Model :=
  let p := a.coeff
  ⟨⟨(c.mul p.c0).floor unit, ((c.mul p.c1).add (h.mul p.c0)).floor unit,
    ((c.mul p.c2).add (h.mul p.c1)).floor unit, ((c.mul p.c3).add (h.mul p.c2)).floor unit,
    ((c.mul p.c4).add (h.mul p.c3)).floor unit, ((c.mul p.c5).add (h.mul p.c4)).floor unit⟩,
    Signed.ceilNat (absolute (h.mul p.c5) + a.err * (absolute c + absolute h)) unit + 6⟩

abbrev FixedPoly := List (Signed × Nat)
abbrev Weights := List (FixedPoly × Nat)

abbrev Cell := Signed × Signed

def translated (p : FixedPoly) (c h : Signed) : Model :=
  p.foldl (fun m (a, e) => ((m.linear c h).add ⟨Coeffs.constant a, e⟩).force id)
    (Model.point zero)

def logNumerator (a b b2 : Nat) : Nat × Nat :=
  withNat (a * a) fun a2 =>
  withNat (b2 * b2) fun b4 =>
  withNat (b4 * b2) fun b6 =>
  withNat (b4 * b4) fun b8 =>
  withNat (b8 * b2) fun b10 =>
  withNat (b8 * b4) fun b12 =>
  withNat (b8 * b6) fun b14 =>
  let series := a * (45045 * b14 + a2 * (15015 * b12 + a2 * (9009 * b10 + a2 * (6435 * b8 +
    a2 * (5005 * b6 + a2 * (4095 * b4 + a2 * (3465 * b2)))))))
  let gap := b2 - a2
  (2 * (series * gap + 45045 * a^15 * b2), 45045 * (b14 * b) * gap)

def logRound (w k p : Nat) : Signed :=
  withNat (w - p) fun a =>
  withNat (w + p) fun b =>
  withNat (b * b) fun b2 =>
  let (num, den) := logNumerator a b b2
  let c := if Nat.ble 112 k then 6931471808 else 6931471803
  ((.pos (10000000000 * num) : Signed).add ((Signed.diff k 112).times (c * den))).times unit
    |>.ceil (10000000000 * den)

def logUpper (w : Nat) : Signed :=
  withNat (Taylor.fastLog2 w) fun k => withNat (2^k) fun p => logRound w k p

def logPoly (m : Model) : Model :=
  (m.mul m).force fun s =>
  (s.mul m).force fun t =>
  (t.mul m).force fun u =>
  (u.mul m).force fun v =>
  (((m.add ((s.div 2).scale (.neg 1))).add (t.div 3)).add ((u.div 4).scale (.neg 1))).add (v.div 5)

def logModel (m : Model) : Model :=
  withNat m.coeff.c0.positivePart fun a =>
  if Nat.beq a 0 then Model.point (logUpper (max 1 m.upper.positivePart)) else
    (((m.scale (.pos unit)).div a).add (Model.point (.neg unit))).force fun eta =>
    withNat eta.mag fun rho =>
    if Nat.ble (rho * 4) unit then
      let p := (Model.point (logUpper a)).add (logPoly eta)
      ⟨p.coeff, p.err + Signed.ceilNat (2 * rho^6) (unit^5)⟩
    else Model.point (logUpper (max 1 m.upper.positivePart))

def estimate (harmonic : FixedPoly) (weights : Weights) (c h : Signed) : Signed :=
  (weights.foldl (fun m (p, w) =>
    (m.add ((logModel (translated p c h)).scale (.pos w))).force id)
    (translated harmonic c h)).upper

def cellsOK (harmonic : FixedPoly) (weights : Weights) (target : Signed) (cells : List Cell) : Bool :=
  cells.all fun (l, u) =>
    l.le u && ((l.add u).floor 2).force (fun c =>
      (u.add c.flip).force (fun h => (estimate harmonic weights c h).le target))

end CertCheck.TK
