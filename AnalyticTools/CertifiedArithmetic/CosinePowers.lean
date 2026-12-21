import AnalyticTools.CertifiedArithmetic.CircleData

namespace CertCheck.TK

private def forceInt {α : Type} (x : Int) (f : Int → α) : α :=
  match x with
  | .ofNat n => withNat n (fun n => f (.ofNat n))
  | .negSucc n => withNat n (fun n => f (.negSucc n))

def powersFrom (r a : Taylor.Ball) : Nat → List Taylor.Ball
  | 0 => []
  | n + 1 =>
    a :: (let next := Taylor.ballMul a r
          forceInt next.1 fun c => forceInt next.2 fun e => powersFrom r (c, e) n)

def radiusPowers (r : Taylor.Ball) (n : Nat) : List Taylor.Ball :=
  powersFrom r Taylor.ballOne n

def terms (k : Nat) : List Taylor.Ball → List Int → List (Taylor.Ball × Nat)
  | a :: as, c :: cs => (Taylor.ballScale a c, k) :: terms (k + 1) as cs
  | _, _ => []

def harmonicData (powers : List Taylor.Ball) (gs : List Int) : Taylor.FixedPoly :=
  (Taylor.cosinePoly (terms 0 powers gs)).reverse

def weightData (powers : List Taylor.Ball) (ws : CertCheck.Weights) : List (Taylor.FixedPoly × Nat) :=
  ws.map fun (p, w) => ((Taylor.cosinePoly (Taylor.gram (terms 0 powers p))).reverse, w)

def weightsFit (n : Nat) (ws : CertCheck.Weights) : Bool :=
  ws.all fun (p, _) => Nat.ble p.length n

private theorem forceInt_eq {α : Type} (x : Int) (f : Int → α) : forceInt x f = f x := by
  cases x <;> simp [forceInt, withNat_eq]

private theorem terms_eq (r : Taylor.Ball) (k n : Nat) (p : List Int) (h : p.length ≤ n) :
    terms k (powersFrom r (Taylor.ballPow r k) n) p = Taylor.harmonicsTerms r k p := by
  induction p generalizing k n with
  | nil => cases n <;> rfl
  | cons c cs ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    simp only [powersFrom, forceInt_eq, terms, Taylor.harmonicsTerms]
    exact congrArg _ (ih (k + 1) n (by simpa using h))

theorem harmonicData_eq (r : Taylor.Ball) (n : Nat) (gs : List Int) (h : gs.length ≤ n) :
    harmonicData (radiusPowers r n) gs = Taylor.harmonicData r gs :=
  congrArg (fun ts => (Taylor.cosinePoly ts).reverse) (terms_eq r 0 n gs h)

theorem weightData_eq (r : Taylor.Ball) (n : Nat) (ws : CertCheck.Weights)
    (h : weightsFit n ws = true) :
    weightData (radiusPowers r n) ws = Taylor.weightData r ws :=
  List.map_congr_left fun ⟨p, w⟩ hp => congrArg (fun ts => ((Taylor.cosinePoly (Taylor.gram ts)).reverse, w))
    (terms_eq r 0 n p (Nat.ble_eq.mp (List.all_eq_true.mp h _ hp)))

end CertCheck.TK

namespace CertCheck.TKSplit

open CertCheck.Taylor

def oneWeight (powers : List Taylor.Ball) (pw : List Int × Nat) : Taylor.FixedPoly × Nat :=
  ((Taylor.cosinePoly (Taylor.gram (TK.terms 0 powers pw.1))).reverse, pw.2)

def weightAt (powers : List Taylor.Ball) (ws : CertCheck.Weights) (tws : TK.Weights)
    (j : Nat) : Bool :=
  match ws[j]?, tws[j]? with
  | some pw, some q => decide (oneWeight powers pw = (q.1.val, q.2))
  | _, _ => false

theorem forall_lt_zero {P : Nat → Prop} : ∀ j < 0, P j := fun _ h => absurd h (Nat.not_lt_zero _)

theorem forall_lt_succ {P : Nat → Prop} {n : Nat} (h : ∀ j < n, P j) (hn : P n) :
    ∀ j < n + 1, P j := fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) (· ▸ hn)

theorem weightData_of_each (powers : List Taylor.Ball) (ws : CertCheck.Weights)
    (tws : TK.Weights) (n : Nat) (hlen : ws.length = n ∧ tws.length = n)
    (h : ∀ j < n, weightAt powers ws tws j = true) :
    TK.weightData powers ws = TK.weightsVal tws := by
  apply List.ext_getElem (by simp [TK.weightData, TK.weightsVal, hlen])
  intro j h1 h2
  have := h j (by simpa [TK.weightData, hlen] using h1)
  simp only [weightAt, List.getElem?_eq_getElem (by simpa [TK.weightData] using h1),
    List.getElem?_eq_getElem (by simpa [TK.weightsVal] using h2), decide_eq_true_eq] at this
  simp [TK.weightData, TK.weightsVal, ← this, oneWeight]

end CertCheck.TKSplit
