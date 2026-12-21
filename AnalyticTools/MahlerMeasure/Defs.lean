import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace AnalyticTools

open Polynomial

noncomputable section

theorem exists_plastic : ∃ θ : ℝ, θ ^ 3 = θ + 1 := by
  obtain ⟨θ, -, h⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    (f := fun t : ℝ => t ^ 3 - t - 1) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc _ _ by norm_num)
  exact ⟨θ, by linarith [show θ ^ 3 - θ - 1 = 0 from h]⟩

def plastic : ℝ := exists_plastic.choose

abbrev rts (P : ℤ[X]) : Multiset ℂ := P.aroots ℂ

def house (P : ℤ[X]) : ℝ := sSup ((fun β : ℂ => ‖β‖) '' {β | β ∈ rts P})

structure Admissible (P : ℤ[X]) : Prop where
  monic : P.Monic
  irred : Irreducible P
  coeff0 : P.coeff 0 ≠ 0
  noncyc : ∀ n : ℕ, P ≠ cyclotomic n ℤ

def Reciprocal (P : ℤ[X]) : Prop := P.reverse = P ∨ P.reverse = -P

abbrev insideRoots (P : ℤ[X]) : Multiset ℂ := (rts P).filter (fun β => ‖β‖ < 1)

abbrev outsideRoots (P : ℤ[X]) : Multiset ℂ := (rts P).filter (fun β => 1 < ‖β‖)

def kIn (P : ℤ[X]) : ℕ := Multiset.card (insideRoots P)

def logMahler (P : ℤ[X]) : ℝ := ((outsideRoots P).map (fun β => Real.log ‖β‖)).sum

structure NonReciprocalUnit (P : ℤ[X]) : Prop where
  admissible : Admissible P
  unit : IsUnit (P.coeff 0)
  notReciprocal : ¬ Reciprocal P

end

end AnalyticTools
