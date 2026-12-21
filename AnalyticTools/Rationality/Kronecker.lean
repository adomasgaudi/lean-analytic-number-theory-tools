import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import AnalyticTools.MahlerMeasure.Roots
import AnalyticTools.MahlerMeasure.Defs

namespace AnalyticTools

open Polynomial IntermediateField

noncomputable section

theorem exists_root_off_circle {P : ℤ[X]} (hP : Admissible P) : ∃ β ∈ rts P, ‖β‖ ≠ 1 := by
  by_contra hall
  push Not at hall
  have hne : rts P ≠ 0 := by
    intro h
    have h1 := card_rts hP.monic
    rw [h, Multiset.card_zero] at h1
    exact hP.natDegree_pos.ne' h1.symm
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
  have hαroot : aeval α P = 0 := (mem_aroots.mp hα).2
  have hintZ : IsIntegral ℤ α := ⟨P, hP.monic, by rw [← aeval_def]; exact hαroot⟩
  have hintQ : IsIntegral ℚ α := hintZ.tower_top
  let K := ℚ⟮α⟯
  have : FiniteDimensional ℚ K := adjoin.finiteDimensional hintQ
  have : NumberField K := ⟨⟩
  let x : K := AdjoinSimple.gen ℚ α
  have hx : algebraMap K ℂ x = α := AdjoinSimple.algebraMap_gen ℚ α
  have hxroot : aeval x P = 0 := by
    apply (algebraMap K ℂ).injective
    rw [map_zero, ← hαroot, ← hx]
    exact (aeval_algebraMap_apply ℂ x P).symm
  have hxint : IsIntegral ℤ x := ⟨P, hP.monic, by rw [← aeval_def]; exact hxroot⟩
  have hnorm : ∀ φ : K →+* ℂ, ‖φ x‖ = 1 := by
    intro φ
    apply hall
    rw [mem_aroots]
    refine ⟨hP.monic.ne_zero, ?_⟩
    have h := aeval_algHom_apply (φ.toIntAlgHom) x P
    rw [hxroot, map_zero] at h
    exact h
  obtain ⟨n, hn, hxn⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one K ℂ hxint hnorm
  have hαn : α ^ n = 1 := by
    rw [← hx, ← map_pow, hxn, map_one]
  have hfin : IsOfFinOrder α := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hαn⟩
  have hprim := IsPrimitiveRoot.orderOf α
  have hpos : 0 < orderOf α := hfin.orderOf_pos
  have hcyc := cyclotomic_eq_minpoly_rat hprim hpos
  have hirrQ : Irreducible (P.map (algebraMap ℤ ℚ)) :=
    (hP.monic.irreducible_iff_irreducible_map_fraction_map).mp hP.irred
  have hPQ : P.map (algebraMap ℤ ℚ) = minpoly ℚ α :=
    minpoly.eq_of_irreducible_of_monic hirrQ (by rw [aeval_map_algebraMap]; exact hαroot)
      (hP.monic.map _)
  apply hP.noncyc (orderOf α)
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [hPQ, ← hcyc, map_cyclotomic]

end

end AnalyticTools
