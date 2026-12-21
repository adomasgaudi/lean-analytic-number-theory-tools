import Lean
import AnalyticTools.CertifiedArithmetic.IrreducibleCheck

/-! Irreducibility over ℤ from factorisations modulo primes, one Frobenius step per declaration. -/

namespace CertCheck

open Lean Meta Polynomial

def IrrFacts (p : List ℤ) : Prop :=
  (Schur.poly p).IsPrimitive ∧ Irreducible ((Schur.poly p).map (algebraMap ℤ ℚ))

def irrHead (as : List ℤ) : Bool :=
  as.getD (as.length - 1) 0 != 0 && decide (0 < as.length - 1) && primOK as

def irrTail (as : List ℤ) (cs : List ModCert) : Bool :=
  (List.range' 1 ((as.length - 1) / 2)).all fun k =>
    cs.any fun m => decide (k ∉ degreeSums (m.fs.map (·.length - 1)))

def modRest (as : List ℤ) (m : ModCert) : Bool :=
  (m.unit : ZMod m.q) != 0 && (as.getD (as.length - 1) 0 : ZMod m.q) != 0 &&
    FiniteFactors.equal (as.map (Int.castRingHom (ZMod m.q)))
      (FiniteFactors.mul [(m.unit : ZMod m.q)] (FiniteFactors.product m.factors))

def FactorIrr (q : ℕ) (f : List (ZMod q)) : Prop :=
  f.getD (f.length - 1) 0 ≠ 0 ∧ Irreducible (FiniteFactors.poly f)

def stepsOK (q : ℕ) (f : List (ZMod q)) (ss : List (FiniteFactors.Step q)) : Bool :=
  f.getD (f.length - 1) 0 != 0 &&
    if f.length = 2 then f.getD 1 0 == 1 else
      decide (0 < f.length - 1) && decide (ss.length = f.length - 1) &&
        FiniteFactors.checkSteps q (f.length - 1) 0 f [0, 1] ss

theorem factor_of_steps (q : ℕ) (hq : Nat.Prime q) (f : List (ZMod q)) (ss : List (FiniteFactors.Step q))
    (h : stepsOK q f ss = true) : FactorIrr q f := by
  haveI : Fact q.Prime := ⟨hq⟩
  simp only [stepsOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, ?_⟩
  split at h
  · rename_i hl
    match f, hl with
    | [a, b], _ =>
      have hb : b = 1 := by simpa using h.2
      subst hb
      exact FiniteFactors.irreducible_linear a
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact FiniteFactors.irreducible_of_steps f h.1 h.2.1.1 _ h.2.1.2 h.2.2

theorem pattern_of (as : List ℤ) (m : ModCert) (hl : as.getD (as.length - 1) 0 ≠ 0)
    (hp : Nat.Prime m.q) (h : modRest as m = true) (n : ℕ) (hn : m.fs.length = n)
    (hf : ∀ i < n, FactorIrr m.q (m.factors.getD i [])) :
    ModDegreePattern (Schur.poly as) (m.fs.map (·.length - 1)) := by
  haveI : Fact m.q.Prime := ⟨hp⟩
  simp only [modRest, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hall : ∀ f ∈ m.factors, FactorIrr m.q f := by
    intro f hf'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
    have hlen : m.factors.length = n := by simp [ModCert.factors, hn]
    have := hf i (hlen ▸ hi)
    rwa [List.getD_eq_getElem _ _ hi] at this
  have := FiniteFactors.checked_pattern as (m.unit : ZMod m.q) m.factors hl h.1.2 h.1.1 hall h.2
  simpa [ModCert.factors, List.map_map, Function.comp_def] using this

theorem irr_of_patterns (as : List ℤ) (cs : List ModCert) (h₁ : irrHead as = true)
    (n : ℕ) (hn : cs.length = n)
    (h₂ : ∀ j < n, as.getD (as.length - 1) 0 ≠ 0 →
      ModDegreePattern (Schur.poly as) ((cs.getD j ⟨2, 1, []⟩).fs.map (·.length - 1)))
    (h₃ : irrTail as cs = true) : IrrFacts as := by
  simp only [irrHead, irrTail, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true] at h₁ h₃
  obtain ⟨⟨hl, hd⟩, hp⟩ := h₁
  have hp' := primOK_sound hp
  have hdeg := Schur.degree_poly hl
  refine ⟨hp', irreducible_of_no_small_factor hp' (by rw [hdeg]; omega) ?_⟩
  intro a b hab hpos hsmall
  rw [hdeg] at hsmall
  obtain ⟨m, hmc, hnot⟩ := h₃ a.natDegree (List.mem_range'_1.mpr ⟨hpos, by omega⟩)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmc
  have := h₂ j (hn ▸ hj) hl
  rw [List.getD_eq_getElem _ _ hj] at this
  exact hnot (this a b hab)

def zmodSrc {q : ℕ} (xs : List (ZMod q)) : String :=
  "[" ++ ", ".intercalate (xs.map fun x => toString x.val) ++ "]"

open FiniteFactors in
def stepOK (p d i : ℕ) (f a : List (ZMod p)) (s : Step p) : Bool :=
  equal (pow a p) (add (mul f s.quo) s.rem) &&
    (if i + 1 ∣ d ∧ i + 1 ≠ d then equal (add (mul s.left f) (mul s.right (add s.rem [0, -1]))) [1]
     else true)

open FiniteFactors in
theorem steps_cons {p d i : ℕ} {f a : List (ZMod p)} {s : Step p} {ss : List (Step p)}
    (h : stepOK p d i f a s = true) (t : checkSteps p d (i + 1) f s.rem ss = true) :
    checkSteps p d i f a (s :: ss) = true := by
  simp only [stepOK, Bool.and_eq_true] at h
  simp only [checkSteps, Bool.and_eq_true]
  exact ⟨h, t⟩

open FiniteFactors in
theorem steps_nil {p d i : ℕ} {f a : List (ZMod p)} (h : equal a [0, 1] = true) :
    checkSteps p d i f a [] = true := h

theorem factor_of_split (q : ℕ) (hq : Nat.Prime q) (f : List (ZMod q)) (ss : List (FiniteFactors.Step q))
    (h : (f.getD (f.length - 1) 0 != 0 && decide (f.length ≠ 2) && decide (0 < f.length - 1) &&
      decide (ss.length = f.length - 1)) = true)
    (hc : FiniteFactors.checkSteps q (f.length - 1) 0 f [0, 1] ss = true) : FactorIrr q f := by
  apply factor_of_steps q hq f ss
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [stepsOK, h.1.1.1, h.1.1.2, if_false, h.1.2, h.2, hc, decide_true, Bool.and_self]

def stepParts (q : ℕ) (f : List (ZMod q)) : String :=
  let ss := genSteps f (f.length - 1) (f.length - 1) 0 [0, 1]
  let ins := ([0, 1] : List (ZMod q)) :: ss.map (·.rem)
  ";".intercalate ((ss.zip ins).map fun (s, a) =>
    s!"{zmodSrc a}|⟨{zmodSrc s.rem}, {zmodSrc s.quo}, {zmodSrc s.left}, {zmodSrc s.right}⟩")

def stepsSrc (q : ℕ) (f : List (ZMod q)) : String :=
  let ss := genSteps f (f.length - 1) (f.length - 1) 0 [0, 1]
  "[" ++ ",\n  ".intercalate (ss.map fun s =>
    s!"⟨{zmodSrc s.rem}, {zmodSrc s.quo}, {zmodSrc s.left}, {zmodSrc s.right}⟩") ++ "]"

partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.cons 3 then
    return e.appFn!.appArg! :: (← listElems e.appArg!)
  else if e.isAppOfArity ``List.nil 1 then return []
  else throwError "not a list literal: {e}"

def constValue (c : Name) : MetaM Expr := do
  let some (.defnInfo d) := (← getEnv).find? c | throwError "{c} is not a definition"
  return d.value

def natLit (e : Expr) : MetaM Nat := do
  match (← instantiateMVars e).nat? with
  | some n => return n
  | none => match e.rawNatLit? with
    | some n => return n
    | none => throwError "not a numeral: {e}"

end CertCheck
