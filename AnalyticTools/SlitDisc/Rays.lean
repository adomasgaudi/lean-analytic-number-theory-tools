import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Points `e^{2πit}` of the unit circle and rays from the origin. -/

namespace AnalyticTools

open Set Real
open scoped ComplexConjugate
noncomputable section

def rayPoint (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

def OnRay (w : ℂ) (t : ℝ) : Prop := w = (‖w‖ : ℂ) * rayPoint t

theorem rayPoint_norm (t : ℝ) : ‖rayPoint t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rayPoint_cont : Continuous rayPoint := by unfold rayPoint; fun_prop

theorem rayPoint_add (s t : ℝ) : rayPoint (s+t) = rayPoint s * rayPoint t := by
  simp only [rayPoint, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem rayPoint_neg (t : ℝ) : rayPoint (-t) = conj (rayPoint t) := by
  simp only [rayPoint, mul_neg, Complex.ofReal_neg, neg_mul, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]

theorem rayPoint_shift (t : ℝ) : rayPoint (t+1) = rayPoint t := by
  rw [rayPoint_add, show rayPoint 1 = 1 by simp [rayPoint], mul_one]

namespace AngularLabels

def angle (w : ℂ) : ℝ := Int.fract (Complex.arg w / (2 * π))

theorem angle_mem (w : ℂ) : angle w ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rayPoint_eq {s t : ℝ} : rayPoint s = rayPoint t ↔ ∃ k : ℤ, s = t + k := by
  rw [rayPoint, rayPoint, Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro k
  constructor
  · intro h
    apply mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [h]
    push_cast
    ring
  · intro h
    rw [h]
    push_cast
    ring

theorem rayPoint_fract (t : ℝ) : rayPoint (Int.fract t) = rayPoint t :=
  rayPoint_eq.mpr ⟨-⌊t⌋, by rw [Int.cast_neg, ← sub_eq_add_neg]; rfl⟩

theorem rayPoint_inv (t : ℝ) : rayPoint (-t) = (rayPoint t)⁻¹ := by
  simp [rayPoint, Complex.exp_neg]

theorem rayPoint_reflect (t : ℝ) : rayPoint (1-t) = conj (rayPoint t) := by
  rw [sub_eq_neg_add, rayPoint_shift, rayPoint_neg]

theorem rayPoint_inj {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (he : rayPoint s = rayPoint t) : s = t := by
  obtain ⟨k, hk⟩ := rayPoint_eq.mp he
  have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by linarith [hs.1, ht.2])
  have h2 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hs.2, ht.1])
  rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
  exact hk

theorem ray_angle (w : ℂ) : OnRay w (angle w) := by
  change w = (‖w‖ : ℂ) * rayPoint (Int.fract _)
  rw [rayPoint_fract, rayPoint, mul_div_cancel₀ _ (show (2 * π : ℝ) ≠ 0 by positivity),
    Complex.norm_mul_exp_arg_mul_I]

theorem angle_of_ray {w : ℂ} {t : ℝ} (hw : w ≠ 0) (ht : t ∈ Ico (0 : ℝ) 1)
    (h : OnRay w t) : angle w = t := by
  apply rayPoint_inj (angle_mem _) ht
  apply mul_left_cancel₀ (show (‖w‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hw)
  exact (ray_angle w).symm.trans h

theorem rayPoint_angle {w : ℂ} (hw : ‖w‖ = 1) : rayPoint (angle w) = w := by
  have h : w = (‖w‖ : ℂ) * rayPoint (angle w) := ray_angle w
  simpa only [hw, Complex.ofReal_one, one_mul] using h.symm

theorem angle_reflect {w : ℂ} (hw : w ≠ 0) (ha : 0 < angle w) :
    angle (conj w) = 1 - angle w := by
  apply angle_of_ray (by simpa using hw)
    ⟨sub_nonneg.mpr (angle_mem w).2.le, by linarith⟩
  change conj w = (‖conj w‖ : ℂ) * rayPoint (1 - angle w)
  rw [rayPoint_reflect, Complex.norm_conj]
  simpa using congrArg (starRingEnd ℂ) (show w = (‖w‖ : ℂ) * rayPoint (angle w) from ray_angle w)

end AngularLabels

end

end AnalyticTools
