import AnalyticTools.SchurFunctions.Blaschke
import AnalyticTools.SchurFunctions.LogDerivCoeff
import Mathlib.Analysis.Complex.Basic

namespace AnalyticTools

open PowerSeries

noncomputable section

def skewPowerSum (s : Multiset ℂ) (n : ℕ) : ℂ := (s.map fun ρ => ρ ^ n - ρ⁻¹ ^ n).sum

def geomTail (ρ : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else ρ ^ n

theorem eulerDeriv_one_sub_C_mul_X (ρ : ℂ) :
    eulerDeriv (1 - C ρ * X : ℂ⟦X⟧) = -geomTail ρ * (1 - C ρ * X) := by
  rw [neg_mul, show geomTail ρ * (1 - C ρ * X) = C ρ * X by
    ext (_ | _ | k) <;> simp [geomTail, mul_sub, ← mul_assoc, coeff_succ_mul_X, pow_succ]]
  ext (_ | _ | n) <;> simp [coeff_eulerDeriv, coeff_one, coeff_X, coeff_C_mul]

theorem eulerDeriv_multiset_prod {ι : Type*} (s : Multiset ι) (g L : ι → ℂ⟦X⟧)
    (h : ∀ i ∈ s, eulerDeriv (g i) = L i * g i) :
    eulerDeriv (s.map g).prod = (s.map L).sum * (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using eulerDeriv_C (1 : ℂ)
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [eulerDeriv_mul, h a (Multiset.mem_cons_self a s),
      ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))]
    ring

theorem monic_of_map_eq_prod_X_sub_C {u : Polynomial ℝ} {s : Multiset ℂ}
    (hu : u.map (algebraMap ℝ ℂ) = (s.map fun ρ =>
        (Polynomial.X - Polynomial.C ρ : Polynomial ℂ)).prod) :
    u.Monic := by
  have h : (u.map (algebraMap ℝ ℂ)).Monic := hu ▸ Polynomial.monic_multiset_prod_of_monic _ _
    (fun ρ _ => Polynomial.monic_X_sub_C ρ)
  rw [Polynomial.Monic, Polynomial.leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] at h
  exact (algebraMap ℝ ℂ).injective (h.trans (map_one _).symm)

theorem logDerivCoeff_blaschke {u : Polynomial ℝ} {s : Multiset ℂ}
    (hu : u.map (algebraMap ℝ ℂ) = (s.map fun ρ =>
        (Polynomial.X - Polynomial.C ρ : Polynomial ℂ)).prod)
    (hs : ∀ ρ ∈ s, ρ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (logDerivCoeff (blaschke u) n : ℂ) = skewPowerSum s n := by
  set ι : ℝ⟦X⟧ →+* ℂ⟦X⟧ := map (algebraMap ℝ ℂ)
  have hmon := monic_of_map_eq_prod_X_sub_C hu
  have hcoe (q : Polynomial ℂ) (f : ℂ → Polynomial ℂ) (hq : q = (s.map f).prod) :
      (q : ℂ⟦X⟧) = (s.map fun ρ => ((f ρ : Polynomial ℂ) : ℂ⟦X⟧)).prod := by
    rw [hq, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]; rfl
  have hA : ι u = (s.map fun ρ => (X - C ρ : ℂ⟦X⟧)).prod := by
    rw [← Polynomial.polynomial_map_coe, hcoe _ _ hu]; simp
  have hB : ι ((u.reverse : Polynomial ℝ) : ℝ⟦X⟧) = (s.map fun ρ => (1 - C ρ * X : ℂ⟦X⟧)).prod := by
    rw [← Polynomial.polynomial_map_coe, ← reverse_map_of_injective _ (algebraMap ℝ ℂ).injective,
        hu,
      hcoe _ _ (reverse_prod_X_sub_C s)]; simp
  have hdA := eulerDeriv_multiset_prod s (fun ρ => (X - C ρ : ℂ⟦X⟧)) (fun ρ => -geomTail ρ⁻¹)
    fun ρ hρ => by
      have e : (X - C ρ : ℂ⟦X⟧) = C (-ρ) * (1 - C ρ⁻¹ * X) := by
        rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, neg_mul, mul_inv_cancel₀ (hs ρ hρ)]
        simp only [map_neg, map_one]; ring
      rw [e, eulerDeriv_mul, eulerDeriv_C, eulerDeriv_one_sub_C_mul_X]; ring
  have hdB := eulerDeriv_multiset_prod s _ _ fun ρ _ => eulerDeriv_one_sub_C_mul_X ρ
  have hc0 : constantCoeff (blaschke u) ≠ 0 := constantCoeff_blaschke_ne_zero hmon fun h0 => by
    have h := congrArg (fun p => p.coeff 0) hu
    simp only [Polynomial.coeff_map, h0, map_zero] at h
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map] at h
    obtain ⟨ρ, hρ, hρ0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
    exact hs ρ hρ (by simpa using hρ0)
  have hB0 : ι ((u.reverse : Polynomial ℝ) : ℝ⟦X⟧) ≠ 0 := fun h => by
    have := congrArg (coeff 0) h
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, constantCoeff_reverse_coe,
        hmon.leadingCoeff] at this
    simp at this
  have hιc : ι (blaschke u) ≠ 0 := fun h => by
    have := congrArg (coeff 0) h
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply] at this
    exact hc0 (by simpa using this)
  have hinv : ι (blaschke u)⁻¹ * ι (blaschke u) = 1 := by
    rw [← map_mul, PowerSeries.inv_mul_cancel _ hc0, map_one]
  have hcB := congrArg ι (blaschke_mul_reverse hmon.ne_zero)
  rw [map_mul, hA] at hcB
  have key : ι (eulerDeriv (blaschke u) * (blaschke u)⁻¹) =
      (s.map fun ρ => -geomTail ρ⁻¹).sum - (s.map fun ρ => -geomTail ρ).sum := by
    refine mul_right_cancel₀ (mul_ne_zero hιc hB0) ?_
    have e2 := congrArg eulerDeriv hcB
    rw [hB] at e2 hcB ⊢
    rw [eulerDeriv_mul, hdA, hdB, ← hcB] at e2
    rw [map_mul, show ι (eulerDeriv (blaschke u)) = eulerDeriv (ι (blaschke u)) by
      ext; simp [ι, coeff_eulerDeriv]]
    linear_combination e2 + (eulerDeriv (ι (blaschke u)) *
      (s.map fun ρ => (1 - C ρ * X : ℂ⟦X⟧)).prod) * hinv
  have h := congrArg (coeff n) key
  rw [coeff_map] at h
  rw [logDerivCoeff, show ((coeff n (eulerDeriv (blaschke u) * (blaschke u)⁻¹) : ℝ) : ℂ) =
      algebraMap ℝ ℂ (coeff n (eulerDeriv (blaschke u) * (blaschke u)⁻¹)) from rfl, h, map_sub,
    map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map, skewPowerSum,
    ← Multiset.sum_map_sub]
  congr 1
  exact Multiset.map_congr rfl fun ρ _ => by
    simp only [Function.comp_apply, map_neg, geomTail, coeff_mk, if_neg (show n ≠ 0 by omega),
        inv_pow]
    ring

end

end AnalyticTools
