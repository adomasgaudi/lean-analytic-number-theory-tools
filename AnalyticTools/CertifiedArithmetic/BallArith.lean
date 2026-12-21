import AnalyticTools.CertifiedArithmetic.CircleData

namespace CertCheck

local notation "U" => ((Taylor.unit : ℤ) : ℝ)

theorem U_pos : 0 < U := by norm_num [Taylor.unit]

theorem prod_err {y z A B ea eb : ℝ} (ha : |y - A| ≤ ea) (hb : |z - B| ≤ eb) :
    |y * z - A * B| ≤ ea*|B| + eb*|A| + ea * eb := by
  have h0 := (abs_nonneg _).trans ha
  rw [show y * z - A * B = (y - A) * B + (z - B) * A + (y - A) * (z - B) by ring]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  gcongr

namespace Taylor

theorem ball_iff {a : Ball} {y : ℝ} : a.Holds y ↔ |y * U - a.1| ≤ a.2 := by
  rw [Ball.Holds, show y * U - a.1 = (y - a.1 / U) * U by field_simp [U_pos.ne'], abs_mul,
    abs_of_pos U_pos, ← le_div_iff₀ U_pos]

theorem ballOne_holds : Ball.Holds ballOne 1 := by simp [ball_iff, ballOne]

theorem ball_add {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (ballAdd a b).Holds (x + y) := by
  rw [ball_iff, abs_le] at *
  simp only [ballAdd]; push_cast
  constructor <;> linarith

theorem ball_scale {a : Ball} {x : ℝ} (ha : a.Holds x) (k : ℤ) : (ballScale a k).Holds (k * x) := by
  rw [ball_iff] at *
  simp only [ballScale, absInt]; push_cast [Nat.cast_natAbs, Int.cast_abs]
  rw [show (k:ℝ) * x * U - k * a.1 = k * (x * U - a.1) by ring, abs_mul]
  gcongr

theorem ball_mul {a b : Ball} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (ballMul a b).Holds (x * y) := by
  rw [ball_iff] at *
  set q : ℤ := a.1 * b.1 / unit

  have hround : (0:ℝ) ≤ a.1 * b.1 - U * q ∧ (a.1 * b.1 : ℝ) - U * q < U := by
    have e : ((a.1 * b.1 % unit : ℤ) : ℝ) + U * q = a.1 * b.1 := by
      exact_mod_cast Int.emod_add_mul_ediv (a.1 * b.1) unit
    have h1 : (0:ℝ) ≤ ((a.1 * b.1 % unit : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg _ (by decide)
    have h2 : ((a.1 * b.1 % unit : ℤ) : ℝ) < U := by exact_mod_cast Int.emod_lt_of_pos _ (by decide)
    constructor <;> linarith

  have hbudget : ((a.2*|b.1|+b.2*|a.1|+a.2 * b.2 : ℤ) : ℝ) / U ≤
      (ceilDiv (a.2*|b.1|+b.2*|a.1|+a.2 * b.2) unit : ℤ) := CircleGrid.le_ceilDiv _ _ (by decide)
  have hprod := prod_err ha hb
  simp only [ballMul, absInt, Int.natCast_natAbs]
  push_cast at hbudget ⊢
  have hsplit : x * y * U - q = ((x * U) * (y * U) - a.1 * b.1) / U + (a.1 * b.1 - U * q) / U := by
    field_simp [U_pos.ne']; ring
  have hexact : |x * U * (y * U) - a.1 * b.1|/U ≤ (a.2*|(b.1:ℝ)| + b.2*|(a.1:ℝ)| + a.2 * b.2) / U := by
    gcongr; linarith
  have hrem : ((a.1 * b.1 : ℝ) - U * q) / U ≤ 1 := by rw [div_le_one U_pos]; exact hround.2.le
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos U_pos, abs_of_nonneg hround.1]
  linarith

theorem ball_pow {a : Ball} {x : ℝ} (ha : a.Holds x) : ∀ n : ℕ, (ballPow a n).Holds (x^n)
  | 0 => by simpa [ballPow] using ballOne_holds
  | n + 1 => by simpa only [ballPow, pow_succ] using ball_mul (ball_pow ha n) ha

end CertCheck.Taylor
