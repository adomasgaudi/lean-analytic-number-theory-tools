-- Vendored from github.com/mlgraham/lean-eval-dimitrov-submission, commit 661e66a9, Apache License 2.0 (see LICENSE). Modified: import paths and Lean 4.36 port fixes.
import AnalyticTools.ThirdParty.DimitrovGraham.Kronecker

open Matrix

namespace LeanEval.IntegerHankel

def hankelZ (a : ℕ → ℤ) (k : ℕ) : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => a (i + j)

theorem hankelQ_eq_map (a : ℕ → ℤ) (k : ℕ) :
    Submission.hankel (fun n => ((a n : ℚ))) k = (hankelZ a k).map (fun z : ℤ => (z : ℚ)) := by
  ext i j
  simp [Submission.hankel, hankelZ]

theorem det_hankelQ (a : ℕ → ℤ) (k : ℕ) :
    (Submission.hankel (fun n => ((a n : ℚ))) k).det = ((hankelZ a k).det : ℚ) := by
  rw [hankelQ_eq_map]
  simpa using (RingHom.map_det (Int.castRingHom ℚ) (hankelZ a k)).symm

theorem one_le_abs_det {a : ℕ → ℤ} {k : ℕ} (h : (hankelZ a k).det ≠ 0) :
    1 ≤ |(hankelZ a k).det| :=
  Int.one_le_abs (by simpa using h)

theorem recurrence_or_one_le_det (a : ℕ → ℤ) :
    (∃ r, ∃ c : Fin r → ℚ, ∀ n, ((a (n + r) : ℚ)) = ∑ t : Fin r, c t * ((a (n + t) : ℚ)))
      ∨ ∀ k₀ : ℕ, ∃ k, k₀ ≤ k ∧ 1 ≤ |(hankelZ a k).det| := by
  classical
  by_cases hall : ∀ k₀ : ℕ, ∃ k, k₀ ≤ k ∧ (hankelZ a k).det ≠ 0
  · refine Or.inr fun k₀ => ?_
    obtain ⟨k, hk, hne⟩ := hall k₀
    exact ⟨k, hk, one_le_abs_det hne⟩
  · push_neg at hall
    obtain ⟨k₀, hk₀⟩ := hall
    refine Or.inl ?_
    have hQ : ∀ k, k₀ ≤ k → (Submission.hankel (fun n => ((a n : ℚ))) k).det = 0 := by
      intro k hk
      rw [det_hankelQ]
      exact_mod_cast congrArg (fun z : ℤ => (z : ℚ)) (hk₀ k hk)
    obtain ⟨r, -, c, hc⟩ :=
      Submission.exists_recurrence_of_hankel_det_eventually (fun n => ((a n : ℚ))) k₀ hQ
    exact ⟨r, c, hc⟩

end LeanEval.IntegerHankel
