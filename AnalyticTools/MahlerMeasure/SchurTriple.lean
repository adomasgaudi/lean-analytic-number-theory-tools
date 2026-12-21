import AnalyticTools.MahlerMeasure.SchurParams

namespace AnalyticTools

open scoped Polynomial
open PowerSeries Finset

noncomputable section

abbrev toReal (A : ℤ⟦X⟧) : ℝ⟦X⟧ := PowerSeries.map (algebraMap ℤ ℝ) A

theorem coeff_toReal (A : ℤ⟦X⟧) (i : ℕ) : coeff i (toReal A) = ((coeff i A : ℤ) : ℝ) := by
  simp [toReal, coeff_map]

structure SchurTriple (A : ℤ⟦X⟧) (g h : ℝ⟦X⟧) (c : ℝ) : Prop where
  isSchur_g : IsSchur g
  isSchur_h : IsSchur h
  eq_mul : h = toReal A * g
  coeff_zero_A : coeff 0 A = 1
  coeff_zero_g : coeff 0 g = c

theorem coeff_mul_sparse {R : Type*} [CommSemiring R] (A B : R⟦X⟧) (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (n + 1)) (hA : ∀ i ∈ range (n + 1), i ∉ S → coeff i A = 0) :
    coeff n (A * B) = ∑ i ∈ S, coeff i A * coeff (n - i) B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply Finset.sum_subset hS
  intro i hi hiS
  simp [hA i hi hiS]

theorem coeff_mul_of_gap {R : Type*} [CommSemiring R] {A B : R⟦X⟧} {n : ℕ} (hn : 0 < n)
    (hA0 : coeff 0 A = 1) (hgap : ∀ i, 0 < i → i < n → coeff i A = 0) :
    coeff n (A * B) = coeff n B + coeff n A * coeff 0 B := by
  rw [coeff_mul_sparse A B n {0, n} (by intro i hi; simp at hi; simp; omega)
      (by
        intro i hi hiS
        simp only [mem_insert, mem_singleton, not_or, mem_range] at hi hiS
        exact hgap i (by omega) (by omega)),
    sum_insert (by simp; omega), sum_singleton]
  simp [hA0]

theorem coeff_mul_of_one_gap {R : Type*} [CommSemiring R] {A B : R⟦X⟧} {k n : ℕ} (hk : 0 < k)
    (hkn : k < n) (hA0 : coeff 0 A = 1) (hgap : ∀ i, 0 < i → i < n → i ≠ k → coeff i A = 0) :
    coeff n (A * B) = coeff n B + coeff k A * coeff (n - k) B + coeff n A * coeff 0 B := by
  rw [coeff_mul_sparse A B n {0, k, n} (by intro i hi; simp at hi; simp; omega)
      (by
        intro i hi hiS
        simp only [mem_insert, mem_singleton, not_or, mem_range] at hi hiS
        exact hgap i (by omega) (by omega) hiS.2.1),
    sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
  simp [hA0, add_assoc]

theorem coeff_invOfUnit_of_gap {A : ℤ⟦X⟧} (hA0 : coeff 0 A = 1) {n : ℕ} (hn : 0 < n)
    (hgap : ∀ i, 0 < i → i < n → coeff i A = 0) : coeff n (invOfUnit A 1) = -coeff n A := by
  have hAB : A * invOfUnit A 1 = 1 :=
    mul_invOfUnit A 1 (by rw [← coeff_zero_eq_constantCoeff_apply, hA0]; simp)
  have hB0 : coeff 0 (invOfUnit A 1) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]; simp
  have e := congrArg (coeff n) hAB
  rw [coeff_mul_of_gap hn hA0 hgap, hB0, coeff_one] at e
  simp only [show n ≠ 0 by omega, ↓reduceIte] at e
  linarith

namespace SchurTriple

variable {A : ℤ⟦X⟧} {g h : ℝ⟦X⟧} {c : ℝ}

theorem coeff_zero_h (t : SchurTriple A g h c) : coeff 0 h = c := by
  rw [t.eq_mul, coeff_mul_sparse _ _ 0 {0} (by simp) (by intro i hi hiS; simp at hi hiS; omega)]
  simp [t.coeff_zero_A, t.coeff_zero_g]

theorem coeff_of_gap (t : SchurTriple A g h c) {n : ℕ} (hn : 0 < n)
    (hgap : ∀ i, 0 < i → i < n → coeff i A = 0) :
    coeff n h = coeff n g + ((coeff n A : ℤ) : ℝ) * c := by
  rw [t.eq_mul, coeff_mul_of_gap hn (by simp [t.coeff_zero_A])
      (fun i h1 h2 => by simp [hgap i h1 h2]), coeff_toReal, t.coeff_zero_g]

theorem coeff_of_one_gap (t : SchurTriple A g h c) {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hgap : ∀ i, 0 < i → i < n → i ≠ k → coeff i A = 0) :
    coeff n h =
      coeff n g + ((coeff k A : ℤ) : ℝ) * coeff (n - k) g + ((coeff n A : ℤ) : ℝ) * c := by
  rw [t.eq_mul, coeff_mul_of_one_gap hk hkn (by simp [t.coeff_zero_A])
      (fun i h1 h2 h3 => by simp [hgap i h1 h2 h3]), coeff_toReal, coeff_toReal,
    t.coeff_zero_g]

theorem abs_coeff_sub_le (t : SchurTriple A g h c) {n : ℕ} (hn : 1 ≤ n) :
    |coeff n h - coeff n g| ≤ 2 * (1 - c ^ 2) := by
  have hg := t.isSchur_g.abs_coeff_le_one_sub_sq hn
  have hh := t.isSchur_h.abs_coeff_le_one_sub_sq hn
  rw [t.coeff_zero_g] at hg
  rw [t.coeff_zero_h] at hh
  rw [abs_le] at hg hh ⊢
  constructor <;> linarith

theorem swap (t : SchurTriple A g h c) : SchurTriple (invOfUnit A 1) h g c where
  isSchur_g := t.isSchur_h
  isSchur_h := t.isSchur_g
  eq_mul := by
    have hAB : A * invOfUnit A 1 = 1 :=
      mul_invOfUnit A 1 (by rw [← coeff_zero_eq_constantCoeff_apply, t.coeff_zero_A]; simp)
    rw [t.eq_mul, ← mul_assoc, ← map_mul, mul_comm _ A, hAB, map_one, one_mul]
  coeff_zero_A := by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_invOfUnit]; simp
  coeff_zero_g := t.coeff_zero_h

end SchurTriple

theorem schurTriple_of_unit {P : ℤ[X]} (hP : CircleFreeUnit P) :
    SchurTriple (recipRatio P) (blaschkeOut P) (blaschkeIn P) (Real.exp (-logMahler P)) where
  isSchur_g := (signedBlaschke_spec (rootsInDisc_reflectedOutsidePoly P)
    (coeff_zero_reflectedOutsidePoly_ne_zero P)).1
  isSchur_h := (signedBlaschke_spec (rootsInDisc_insidePoly P) (coeff_zero_insidePoly_ne_zero hP)).1
  eq_mul := blaschkeIn_eq_recipRatio_mul hP
  coeff_zero_A := by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_recipRatio hP.unit]
  coeff_zero_g := coeff_zero_blaschkeOut P

end

end AnalyticTools
