import AnalyticTools.SchurFunctions.RootCount
import AnalyticTools.MahlerMeasure.Defs

namespace AnalyticTools

open Polynomial IntermediateField Module

noncomputable section

private theorem sum_roots_eq_sum_embeddings {F A E : Type*} [Field F] [CharZero F]
    [Field A] [Algebra F A] [Field E] [Algebra F E]
    {a : A} (ha : IsIntegral F a) {M : Type*} [AddCommMonoid M] (g : E → M) :
    (((minpoly F a).aroots E).map g).sum =
      (@Finset.univ _ (fintypeOfAlgHomAdjoinIntegral (K := E) F ha)).sum
        (fun σ : F⟮a⟯ →ₐ[F] E => g (σ (AdjoinSimple.gen F a))) := by
  classical
  let e := algHomAdjoinIntegralEquiv (K := E) F ha
  letI : Fintype (F⟮a⟯ →ₐ[F] E) := fintypeOfAlgHomAdjoinIntegral F ha
  let S := (minpoly F a).aroots E
  have hS : S.Nodup := nodup_roots ((separable_map _).mpr (minpoly.irreducible ha).separable)
  change (S.map g).sum = ∑ σ : F⟮a⟯ →ₐ[F] E, g (σ (AdjoinSimple.gen F a))
  rw [← Multiset.dedup_eq_self.mpr hS, ← Multiset.toFinset_val, ← Finset.sum_eq_multiset_sum]
  letI : Fintype {x // x ∈ S} :=
    Fintype.ofFinset (p := {x : E | x ∈ S}) S.toFinset (fun _ => Multiset.mem_toFinset)

  rw [Finset.sum_subtype S.toFinset (fun _ => Multiset.mem_toFinset)]
  exact Fintype.sum_equiv e.symm _ _ fun x => by
    rw [algHomAdjoinIntegralEquiv_symm_apply_gen]

private theorem sum_embeddings_tower {F A E : Type*} [Field F] [CharZero F]
    [Field A] [Algebra F A] [Field E] [Algebra F E] [IsAlgClosed E]
    [FiniteDimensional F A] (a : A) {M : Type*} [AddCommMonoid M] (g : E → M) :
    (∑ σ : A →ₐ[F] E, g (σ a)) =
      finrank F⟮a⟯ A •
        (@Finset.univ _ (fintypeOfAlgHomAdjoinIntegral (K := E) F (.of_finite F a))).sum
          (fun σ : F⟮a⟯ →ₐ[F] E => g (σ (AdjoinSimple.gen F a))) := by
  classical
  have : FiniteDimensional F⟮a⟯ A := FiniteDimensional.right F _ _
  letI : Fintype (F⟮a⟯ →ₐ[F] E) := fintypeOfAlgHomAdjoinIntegral F (.of_finite F a)
  rw [Fintype.sum_equiv algHomEquivSigma (fun σ : A →ₐ[F] E => g (σ a))
    (fun σ => g (σ.1 (AdjoinSimple.gen F a))), ← Finset.univ_sigma_univ,
    Finset.sum_sigma, ← Finset.sum_nsmul]
  · refine Finset.sum_congr rfl fun σ _ => ?_
    letI : Algebra F⟮a⟯ E := σ.toRingHom.toAlgebra
    simp_rw [Finset.sum_const, Finset.card_univ, ← AlgHom.card F⟮a⟯ A E]
  · intro σ
    rfl

theorem signed_power_sum_eq_nsmul {P : ℤ[X]} (hp : P.Monic)
    (hpi : Irreducible (P.map (algebraMap ℤ ℚ))) {f : ℚ[X]} (hf : f.Monic)
    (hfi : Irreducible f) (η : ℤ) (m : ℕ) {a : ℂ} (ha : a ∈ rts P)
    (hfa : aeval ((η : ℂ) * a ^ m) f = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ {M : Type} [AddCommMonoid M] (g : ℂ → M),
      ((rts P).map (fun b => g ((η : ℂ) * b ^ m))).sum =
        n • ((f.aroots ℂ).map g).sum := by
  classical
  have haP : aeval a (P.map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap]
    exact (mem_aroots.mp ha).2
  have hai : IsIntegral ℚ a := ⟨_, hp.map _, haP⟩
  have hPmin := minpoly.eq_of_irreducible_of_monic hpi haP (hp.map (algebraMap ℤ ℚ))
  let A := ℚ⟮a⟯
  let aA : A := AdjoinSimple.gen ℚ a
  let bA : A := (η : A) * aA ^ m
  haveI : FiniteDimensional ℚ A := (adjoin.powerBasis hai).finite
  have hb : aeval bA f = 0 := by
    have he : A.val bA = (η : ℂ) * a ^ m := by simp [bA, aA, A, AdjoinSimple.gen]
    apply A.val.injective
    calc
      A.val (aeval bA f) = aeval (A.val bA) f := (aeval_algHom_apply A.val bA f).symm
      _ = A.val 0 := by rw [he, hfa, map_zero]
  have hfmin := minpoly.eq_of_irreducible_of_monic hfi hb hf
  letI : Fintype (A →ₐ[ℚ] ℂ) := fintypeOfAlgHomAdjoinIntegral ℚ hai
  haveI : FiniteDimensional ℚ⟮bA⟯ A := FiniteDimensional.right ℚ _ _
  refine ⟨finrank ℚ⟮bA⟯ A, Module.finrank_pos, ?_⟩
  intro M _ g
  have hroots : (minpoly ℚ a).aroots ℂ = rts P := by
    rw [← hPmin, rts, aroots_def, aroots_def, Polynomial.map_map]
    congr 2
  have hsource := sum_roots_eq_sum_embeddings hai (fun b => g ((η : ℂ) * b ^ m))
  have htarget := sum_roots_eq_sum_embeddings (IsIntegral.of_finite ℚ bA) g
  rw [hroots] at hsource
  rw [← hfmin] at htarget
  rw [hsource, htarget, ← sum_embeddings_tower (F := ℚ) bA g]
  exact Finset.sum_congr (by ext; simp) fun σ _ => by simp [bA, aA]

theorem monic_of_primitive_integral_root {f : ℤ[X]} (hprim : f.IsPrimitive)
    (hlead : 0 < f.leadingCoeff) (hfirr : Irreducible (f.map (algebraMap ℤ ℚ)))
    {z : ℂ} (hz : IsIntegral ℤ z) (hfz : aeval z f = 0) : f.Monic := by
  have hr : aeval z (f.map (algebraMap ℤ ℚ)) = 0 := by rwa [aeval_map_algebraMap]
  have hm : aeval z ((minpoly ℤ z).map (algebraMap ℤ ℚ)) = 0 := by
    rw [aeval_map_algebraMap, minpoly.aeval]
  obtain ⟨g, hg⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map
    ((hfirr.dvd_iff_aeval_eq_zero hr).mp hm)
  have h := (minpoly.monic hz).leadingCoeff
  rw [hg, leadingCoeff_mul] at h
  have hu : IsUnit (f.leadingCoeff * g.leadingCoeff) := h ▸ isUnit_one
  rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu) with he | he
  · exact he
  · rw [he] at hlead
    omega

theorem equal_traces_of_coefficients {f : ℤ[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (hc : f.coeff 0 ≠ 0) (he : f.coeff (f.natDegree - 1) * f.coeff 0 = f.coeff 1) :
    ((f.map (algebraMap ℤ ℚ)).aroots ℂ).sum =
      (((f.map (algebraMap ℤ ℚ)).aroots ℂ).map Inv.inv).sum := by
  let F := f.map (algebraMap ℤ ℂ)
  let G := f.map (algebraMap ℤ ℝ)
  have hF : F.Monic := hf.map _
  have hF0 : F.coeff 0 ≠ 0 := by simpa [F] using hc
  have hG0 : G.coeff 0 ≠ 0 := by simpa [G] using hc
  have hFd : F.natDegree = f.natDegree := hf.natDegree_map _
  have hrev : F.reverse.roots = F.roots.map Inv.inv := by
    have hG : G.map (algebraMap ℝ ℂ) = F := by
      dsimp [G, F]
      rw [Polynomial.map_map]
      congr 1
    have h := complexRoots_reverse hG0
    change (G.reverse.map (algebraMap ℝ ℂ)).roots = (G.map (algebraMap ℝ ℂ)).roots.map Inv.inv at h
    rwa [← reverse_map_of_injective _ (algebraMap ℝ ℂ).injective, hG] at h
  have h₁ := (IsAlgClosed.splits F).nextCoeff_eq_neg_sum_roots_of_monic hF
  have h₂ := (IsAlgClosed.splits F.reverse).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hrd := natDegree_reverse_of_coeff_zero_ne_zero hF0
  rw [nextCoeff_of_natDegree_pos (by rwa [hFd])] at h₁
  rw [nextCoeff_of_natDegree_pos (by rwa [hrd, hFd]), hrd, coeff_reverse,
    revAt_le (Nat.sub_le _ _), show F.natDegree - (F.natDegree - 1) = 1 by omega,
    reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (Or.inr hF0)] at h₂
  have he' : (F.coeff (F.natDegree - 1)) * F.coeff 0 = F.coeff 1 := by
    rw [hFd]
    simpa [F] using congrArg (algebraMap ℤ ℂ) he
  rw [h₁, h₂] at he'
  have hsum : F.roots.sum = F.reverse.roots.sum := by
    apply mul_right_cancel₀ hF0
    linear_combination -he'
  have hmap : (f.map (algebraMap ℤ ℚ)).aroots ℂ = F.roots := by
    rw [aroots_def, Polynomial.map_map]
    dsimp [F]
    congr 2
  rw [hmap, ← hrev, hsum]

end
end AnalyticTools
