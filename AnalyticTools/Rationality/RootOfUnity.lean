import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import AnalyticTools.MahlerMeasure.Defs

namespace AnalyticTools

open Polynomial

noncomputable section

theorem mem_rts_iff {P : ℤ[X]} (hm : P.Monic) {β : ℂ} : β ∈ rts P ↔ aeval β P = 0 := by
  rw [rts, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨hm.ne_zero, h⟩⟩

theorem _root_.AnalyticTools.Admissible.map_rat_eq_minpoly {P : ℤ[X]} (hP : Admissible P) {α : ℂ}
    (hα : aeval α P = 0) : P.map (algebraMap ℤ ℚ) = minpoly ℚ α := by
  have hirrQ : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    (hP.monic.irreducible_iff_irreducible_map_fraction_map).mp hP.irred
  exact minpoly.eq_of_irreducible_of_monic hirrQ (by rw [aeval_map_algebraMap]; exact hα)
    (hP.monic.map _)

theorem _root_.AnalyticTools.Admissible.root_pow_ne_one {P : ℤ[X]} (hP : Admissible P) {α : ℂ}
    (hα : aeval α P = 0) {n : ℕ} (hn : 0 < n) : α ^ n ≠ 1 := by
  intro hαn
  have hfin : IsOfFinOrder α := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hαn⟩
  have hcyc := cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf α) hfin.orderOf_pos
  apply hP.noncyc (orderOf α)
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [hP.map_rat_eq_minpoly hα, ← hcyc, map_cyclotomic]

end

end AnalyticTools
