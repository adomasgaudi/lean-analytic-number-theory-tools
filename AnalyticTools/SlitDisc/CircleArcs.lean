import AnalyticTools.SlitDisc.PairCut
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Cuts between two points of the unit circle are arcs; the Cayley coordinate orders them. -/

namespace AnalyticTools

open scoped ComplexConjugate
noncomputable section

variable {a b u z : ℂ}

theorem unit_conj (h : ‖z‖ = 1) : conj z = z⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
  simp

theorem unit_ne_zero (h : ‖z‖ = 1) : z ≠ 0 :=
  norm_pos_iff.mp (by rw [h]; exact one_pos)

theorem pairCut_circle (hb : ‖b‖ = 1) (hu : u ∈ Complex.slitPlane)
    (hphase : conj u * b = u * a) : pairCut a b u ⊆ {z | ‖z‖ = 1} := by
  intro z hz
  change ‖z‖ = 1
  by_cases h : z = b
  · exact h ▸ hb
  let q := u * (z - a) / (z - b)
  have hq : q ∉ Complex.slitPlane := hz.resolve_left h
  have hn : u - q ≠ 0 := sub_ne_zero.mpr fun he => hq (he ▸ hu)
  have hi : q.im = 0 := by
    by_contra h'
    exact hq (Complex.mem_slitPlane_iff.mpr (.inr h'))
  have he : q * (z - b) = u * (z - a) := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  have he' : (u - q) * z = conj (u - q) * b := by
    rw [map_sub, Complex.conj_eq_iff_im.mpr hi, sub_mul (conj u), hphase]
    linear_combination -he
  have hd := congrArg norm he'
  rw [norm_mul, norm_mul, Complex.norm_conj, hb] at hd
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hn) hd

def arcPhase (a b : ℂ) : ℂ := (1 - b) / (1 - a)

theorem arcPhase_relation (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha1 : a ≠ 1) :
    conj (arcPhase a b) * b = arcPhase a b * a := by
  have ha0 := unit_ne_zero ha
  have hb0 := unit_ne_zero hb
  have h1 := sub_ne_zero.mpr (Ne.symm ha1)
  rw [arcPhase, map_div₀, map_sub, map_sub, map_one, unit_conj ha, unit_conj hb]
  rw [show 1 - a⁻¹ = -(1 - a) / a by field_simp; ring,
    show 1 - b⁻¹ = -(1 - b) / b by field_simp; ring]
  field_simp

theorem phase_mem_slitPlane (h : a ≠ b) (hu : u ≠ 0) (hp : conj u * b = u * a) :
    u ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (.inr ?_)
  intro hi
  rw [Complex.conj_eq_iff_im.mpr hi] at hp
  exact h (mul_left_cancel₀ hu hp.symm)

def cayley (z : ℂ) : ℝ := ((z + 1) / (z - 1) * Complex.I).re

theorem cayley_val (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    (cayley z : ℂ) = (z + 1) / (z - 1) * Complex.I := by
  apply Complex.conj_eq_iff_re.mp
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have hc : conj z = z⁻¹ := by rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have h := sub_ne_zero.mpr hz1
  rw [map_mul, map_div₀, map_add, map_sub, map_one, hc, Complex.conj_I,
    show z⁻¹ - 1 = -(z - 1) / z by field_simp; ring]
  field_simp
  ring

theorem cayley_conj (z : ℂ) : cayley (conj z) = -cayley z := by
  unfold cayley
  rw [show (conj z + 1) / (conj z - 1) = conj ((z + 1) / (z - 1)) by simp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im, mul_zero, mul_one,
    zero_sub]

private theorem cayley_sub (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (ha : ‖a‖ = 1) (ha1 : a ≠ 1) :
    ((cayley z - cayley a : ℝ) : ℂ) =
      (2 * Complex.I / (z - 1)) * ((z - a) / (1 - a)) := by
  have h := sub_ne_zero.mpr hz1
  have h' := sub_ne_zero.mpr ha1
  have h'' := sub_ne_zero.mpr ha1.symm
  rw [Complex.ofReal_sub, cayley_val hz hz1, cayley_val ha ha1]
  field_simp
  ring

theorem cayley_ratio (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (ha : ‖a‖ = 1) (ha1 : a ≠ 1) (hb : ‖b‖ = 1) (hb1 : b ≠ 1) :
    arcPhase a b * (z - a) / (z - b) =
      (((cayley z - cayley a) / (cayley z - cayley b) : ℝ) : ℂ) := by
  have hn : 2 * Complex.I / (z - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (sub_ne_zero.mpr hz1)
  rw [Complex.ofReal_div, cayley_sub hz hz1 ha ha1, cayley_sub hz hz1 hb hb1,
    mul_div_mul_left _ _ hn, arcPhase]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem mem_arc_iff (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (ha : ‖a‖ = 1) (ha1 : a ≠ 1) (hb : ‖b‖ = 1) (hb1 : b ≠ 1)
    (hab : cayley a ≤ cayley b) :
    z ∈ pairCut a b (arcPhase a b) ↔ cayley a ≤ cayley z ∧ cayley z ≤ cayley b := by
  change z = b ∨ arcPhase a b * (z - a) / (z - b) ∉ Complex.slitPlane ↔ _
  rw [cayley_ratio hz hz1 ha ha1 hb hb1, Complex.ofReal_mem_slitPlane, not_lt, div_nonpos_iff]
  grind

theorem mem_wrapping_arc_iff (hz : ‖z‖ = 1) (hz1 : z ≠ 1)
    (ha : ‖a‖ = 1) (ha1 : a ≠ 1) (hb : ‖b‖ = 1) (hb1 : b ≠ 1)
    (hab : cayley a ≤ cayley b) :
    z ∈ pairCut a b (-arcPhase a b) ↔ cayley z ≤ cayley a ∨ cayley b ≤ cayley z := by
  change z = b ∨ -arcPhase a b * (z - a) / (z - b) ∉ Complex.slitPlane ↔ _
  rw [neg_mul, neg_div, cayley_ratio hz hz1 ha ha1 hb hb1, ← Complex.ofReal_neg,
    Complex.ofReal_mem_slitPlane, not_lt, neg_nonpos, div_nonneg_iff]
  grind

end

end AnalyticTools
