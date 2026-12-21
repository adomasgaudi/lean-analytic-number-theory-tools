-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

open Finset Matrix

namespace LeanEval.HankelTransform

noncomputable def hankelC (a : ℕ → ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => a (i + j)

noncomputable def coeffMat (p : ℕ → Polynomial ℂ) (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => (p i).coeff j

theorem coeffMat_lower {p : ℕ → Polynomial ℂ} (hdeg : ∀ i, (p i).natDegree = i) {k : ℕ}
    (i j : Fin k) (hij : i < j) : coeffMat p k i j = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  rw [hdeg]
  exact_mod_cast hij

theorem coeffMat_diag {p : ℕ → Polynomial ℂ} (hmonic : ∀ i, (p i).Monic)
    (hdeg : ∀ i, (p i).natDegree = i) {k : ℕ} (i : Fin k) : coeffMat p k i i = 1 := by
  have := hmonic (i : ℕ)
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg] at this
  exact this

theorem det_coeffMat {p : ℕ → Polynomial ℂ} (hmonic : ∀ i, (p i).Monic)
    (hdeg : ∀ i, (p i).natDegree = i) (k : ℕ) : (coeffMat p k).det = 1 := by
  rw [Matrix.det_of_lowerTriangular _ (coeffMat_lower hdeg)]
  refine Finset.prod_eq_one fun i _ => coeffMat_diag hmonic hdeg i

theorem det_conj (a : ℕ → ℂ) {p : ℕ → Polynomial ℂ} (hmonic : ∀ i, (p i).Monic)
    (hdeg : ∀ i, (p i).natDegree = i) (k : ℕ) :
    (coeffMat p k * hankelC a k * (coeffMat p k)ᵀ).det = (hankelC a k).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_coeffMat hmonic hdeg k, one_mul, mul_one]

theorem conj_apply (a : ℕ → ℂ) (p : ℕ → Polynomial ℂ) (k : ℕ) (i j : Fin k) :
    (coeffMat p k * hankelC a k * (coeffMat p k)ᵀ) i j
      = ∑ m : Fin k, ∑ l : Fin k, (p i).coeff l * ((p j).coeff m * a (l + m)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coeffMat, hankelC, Matrix.of_apply,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

end LeanEval.HankelTransform
