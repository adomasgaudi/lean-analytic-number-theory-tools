import AnalyticTools.CertifiedArithmetic.Interval
import AnalyticTools.CertifiedArithmetic.SchurCohnTest

/-! Evaluation of integer coefficient lists and a rational enclosure of `exp` on `[-1, 1]`. -/

namespace CertCheck

open CircleGrid

noncomputable def polyValue (ks : List ℤ) (z : ℂ) : ℂ :=
  Polynomial.aeval z (Schur.poly ks)

noncomputable def expSum (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 12, x ^ j / (j.factorial : ℝ)

theorem exp_sum_bounds {x : ℝ} (hx : |x| ≤ 1) :
    expSum x - (13 / (479001600 * 12) : ℝ) * |x| ^ 12 ≤ Real.exp x ∧
    Real.exp x ≤ expSum x + (13 / (479001600 * 12) : ℝ) * |x| ^ 12 := by
  have := abs_le.mp (Real.exp_bound hx (n := 12) (by decide))
  norm_num [Nat.factorial] at this
  unfold expSum
  constructor <;> linarith only [this.1, this.2]

theorem exp_two_box {A : Box} {x : ℝ} (hx : A.Holds (Real.exp x)) :
    (A.mul A).Holds (Real.exp (2 * x)) := by
  rw [two_mul, Real.exp_add]
  exact mul_holds hx hx

end CertCheck
