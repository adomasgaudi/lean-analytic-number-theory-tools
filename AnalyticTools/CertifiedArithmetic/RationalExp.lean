import AnalyticTools.CertifiedArithmetic.PolyValue
import AnalyticTools.CertifiedArithmetic.CircleData
import AnalyticTools.CertifiedArithmetic.TaylorCompute

open CertCheck CertCheck.CircleGrid

namespace CertCheck.RatExp

open CertCheck.CircleGrid CertCheck

set_option maxHeartbeats 0

def expPoly (y : ℚ) : ℚ :=
  1 + y + y^2/2 + y^3/6 + y^4/24 + y^5/120 + y^6/720 + y^7/5040 + y^8/40320 +
    y^9/362880 + y^10/3628800 + y^11/39916800

def expErr (y : ℚ) : ℚ := 13 / (479001600 * 12) * |y| ^ 12

def expSmall (y : ℚ) : Box :=
  ⟨⌊(expPoly y - expErr y) * scale⌋, ⌈(expPoly y + expErr y) * scale⌉⟩

def boxPow (b : Box) : ℕ → Box
  | 0 => ⟨scale, scale⟩
  | n+1 => (boxPow b n).mul b

def expN (x : ℚ) : ℕ := x.num.natAbs / x.den + 1

def expBox (x : ℚ) : Box := boxPow (expSmall (x / expN x)) (expN x)

def target (c : ℚ) : ℤ := ⌊200000000 * c * scale⌋

theorem floor_point (q : ℚ) : point ⌊q * scale⌋ ≤ q := by
  unfold point
  rw [div_le_iff₀ scale_pos]
  have h : ((⌊q * (scale : ℚ)⌋ : ℚ) : ℝ) ≤ ((q * scale : ℚ) : ℝ) := Rat.cast_le.mpr (Int.floor_le _)
  push_cast at h
  exact h

theorem ceil_point (q : ℚ) : (q : ℝ) ≤ point ⌈q * scale⌉ := by
  unfold point
  rw [le_div_iff₀ scale_pos]
  have h : ((q * scale : ℚ) : ℝ) ≤ ((⌈q * (scale : ℚ)⌉ : ℚ) : ℝ) := Rat.cast_le.mpr (Int.le_ceil _)
  push_cast at h
  exact h

theorem expSmall_holds (y : ℚ) (hy : |y| ≤ 1) : (expSmall y).Holds (Real.exp y) := by
  have hy' : |(y : ℝ)| ≤ 1 := by
    rw [← Rat.cast_abs]
    exact_mod_cast hy
  have h := exp_sum_bounds hy'
  have hs : ((expPoly y : ℚ) : ℝ) = expSum y := by
    simp only [expPoly, expSum, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  have he : ((expErr y : ℚ) : ℝ) = 13 / (479001600 * 12) * |(y : ℝ)| ^ 12 := by
    simp only [expErr]
    push_cast
    ring
  constructor
  · refine (floor_point _).trans ?_
    push_cast
    linarith [h.1]
  · refine le_trans ?_ (ceil_point _)
    push_cast
    linarith [h.2]

theorem boxPow_holds {b : Box} {v : ℝ} (h : b.Holds v) : ∀ n, (boxPow b n).Holds (v ^ n)
  | 0 => by
    have h1 : point scale = 1 := div_self scale_pos.ne'
    simp only [boxPow, pow_zero]
    exact ⟨h1.le, h1.ge⟩
  | n+1 => by
    rw [pow_succ]
    exact mul_holds (boxPow_holds h n) h

theorem expBox_holds (x : ℚ) (h : |x / expN x| ≤ 1) : (expBox x).Holds (Real.exp x) := by
  have hp := boxPow_holds (expSmall_holds _ h) (expN x)
  rw [← Real.exp_nat_mul] at hp
  have hn : (expN x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hx : (expN x : ℝ) * ((x / expN x : ℚ) : ℝ) = x := by
    push_cast
    field_simp
  rw [hx] at hp
  exact hp

end CertCheck.RatExp
