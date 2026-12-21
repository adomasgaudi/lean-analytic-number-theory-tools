import AnalyticTools.MahlerMeasure.Roots
import AnalyticTools.Rationality.Graeffe
import AnalyticTools.Rationality.RootOfUnity
import AnalyticTools.MahlerMeasure.Defs

namespace AnalyticTools

open Polynomial

noncomputable section

def SqrtIsRational (F : ℤ[X]) : Prop := ∃ p q : ℤ[X], q ≠ 0 ∧ p ^ 2 = q ^ 2 * F

def DimitrovSqrtRational (P : ℤ[X]) : Prop :=
  ∃ Q₂ Q₄ : ℤ[X], IsGraeffe P Q₂ ∧ IsGraeffe Q₂ Q₄ ∧ SqrtIsRational (Q₂ * Q₄)

theorem _root_.AnalyticTools.Admissible.comp_neg_X_eq_self {P : ℤ[X]} (hP : Admissible P) {δ : ℂ}
    (h1 : aeval δ P = 0) (h2 : aeval (-δ) P = 0) : P.comp (-X) = P := by
  set d := P.natDegree with hd
  have hu : ((-1 : ℤ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; norm_num
  set g : ℤ[X] := C ((-1) ^ d) * P.comp (-X) with hg
  have hcdeg : (P.comp (-X)).natDegree = d := by
    rw [natDegree_comp]; simp [hd]
  have hclc : (P.comp (-X)).leadingCoeff = (-1) ^ d := by
    rw [leadingCoeff_comp (by simp), hP.monic.leadingCoeff]; simp [hd]
  have hgm : g.Monic := by
    rw [Monic, hg, leadingCoeff_mul, leadingCoeff_C, hclc, hu]
  have hgdeg : g.natDegree = d := by
    rw [hg, natDegree_C_mul (pow_ne_zero _ (by norm_num)), hcdeg]
  have hgroot : aeval δ g = 0 := by
    rw [hg, map_mul, aeval_comp, map_neg, aeval_X, h2, mul_zero]
  have hdvd : P.map (algebraMap ℤ ℚ) ∣ g.map (algebraMap ℤ ℚ) := by
    rw [hP.map_rat_eq_minpoly h1]
    exact minpoly.dvd ℚ δ (by rw [aeval_map_algebraMap]; exact hgroot)
  have heq : g.map (algebraMap ℤ ℚ) = P.map (algebraMap ℤ ℚ) :=
    eq_of_monic_of_dvd_of_natDegree_le (hP.monic.map _) (hgm.map _) hdvd
      (by rw [natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int,
        natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int, hgdeg])
  have hgP : g = P := map_injective _ (algebraMap ℤ ℚ).injective_int heq
  have hc := congrArg (fun p => p.coeff 0) hgP
  simp only [hg, coeff_C_mul, coeff_zero_comp_neg_X] at hc
  have hs : ((-1 : ℤ) ^ d) = 1 := mul_right_cancel₀ hP.coeff0 (by rw [hc, one_mul])
  rw [hg, hs, C_1, one_mul] at hgP
  exact hgP

theorem _root_.AnalyticTools.Admissible.count_roots_map_eq_one {P : ℤ[X]} (hP : Admissible P) {δ : ℂ}
    (hδ : aeval δ P = 0) : (P.map (algebraMap ℤ ℂ)).roots.count δ = 1 := by
  have hsepQ : (P.map (algebraMap ℤ ℚ)).Separable :=
    ((hP.monic.irreducible_iff_irreducible_map_fraction_map).mp hP.irred).separable
  have hsep : (P.map (algebraMap ℤ ℂ)).Separable := by
    have h := hsepQ.map (f := algebraMap ℚ ℂ)
    rwa [map_map, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ from
      RingHom.ext_int _ _] at h
  rw [count_roots]
  refine le_antisymm (rootMultiplicity_le_one_of_separable hsep δ) ?_
  exact (rootMultiplicity_pos (hP.monic.map _).ne_zero).mpr
    (by rw [IsRoot.def, eval_map_algebraMap]; exact hδ)

theorem aeval_sq_eq_zero_of_sqrtIsRational {P Q₂ Q₄ : ℤ[X]} (hP : Admissible P)
    (hodd : P.comp (-X) ≠ P) (h2 : IsGraeffe P Q₂) (h4 : IsGraeffe Q₂ Q₄)
    (hrat : SqrtIsRational (Q₂ * Q₄)) {δ : ℂ} (hδ : aeval δ P = 0) : aeval (δ ^ 2) Q₄ = 0 := by
  obtain ⟨p, q, hq, hpq⟩ := hrat
  have hQ₂0 : Q₂ ≠ 0 := fun h => h2.coeff_zero_ne_zero hP.coeff0 (by rw [h, coeff_zero])
  have hQ₄0 : Q₄ ≠ 0 := fun h =>
    h4.coeff_zero_ne_zero (h2.coeff_zero_ne_zero hP.coeff0) (by rw [h, coeff_zero])
  obtain ⟨e, he, hQ₂⟩ := h2
  have he0 : (e : ℂ) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hneg : aeval (-δ) P ≠ 0 := fun h => hodd (hP.comp_neg_X_eq_self hδ h)
  set E : ℤ[X] →+* ℂ[X] := (mapRingHom (algebraMap ℤ ℂ)).comp (expand ℤ 2).toRingHom with hEdef
  have hE : ∀ f : ℤ[X], E f = (expand ℤ 2 f).map (algebraMap ℤ ℂ) := fun f => rfl
  have hEne : ∀ f : ℤ[X], f ≠ 0 → E f ≠ 0 := by
    intro f hf h
    rw [hE, Polynomial.map_eq_zero_iff (algebraMap ℤ ℂ).injective_int] at h
    exact hf (expand_injective two_pos (by rw [h, map_zero]))
  have hne : E (q ^ 2 * (Q₂ * Q₄)) ≠ 0 :=
    hEne _ (mul_ne_zero (pow_ne_zero 2 hq) (mul_ne_zero hQ₂0 hQ₄0))
  set Pc := P.map (algebraMap ℤ ℂ)
  set Pm := (P.comp (-X)).map (algebraMap ℤ ℂ)
  have hE2 : E Q₂ = C (e : ℂ) * (Pc * Pm) := by
    rw [hE, hQ₂, Polynomial.map_mul, Polynomial.map_mul, map_C]
    congr 1
  have key := congrArg (fun f => (E f).roots.count δ) hpq
  rw [map_mul, map_pow, map_mul, hE2] at hne
  rw [map_pow, roots_pow, Multiset.count_nsmul, map_mul, map_pow, map_mul, hE2,
    roots_mul hne, roots_pow, Multiset.count_add, Multiset.count_nsmul,
    roots_mul (right_ne_zero_of_mul hne), Multiset.count_add,
    roots_C_mul _ he0, roots_mul (right_ne_zero_of_mul (left_ne_zero_of_mul
      (right_ne_zero_of_mul hne))), Multiset.count_add,
    hP.count_roots_map_eq_one hδ] at key
  have hPm : Pm.roots.count δ = 0 := by
    rw [Multiset.count_eq_zero, mem_roots', not_and_or, not_not]
    right
    rw [IsRoot.def, eval_map_algebraMap, aeval_comp, map_neg, aeval_X]
    exact hneg
  rw [hPm] at key
  have hpos : 0 < (E Q₄).roots.count δ := by omega
  obtain ⟨-, hroot⟩ := mem_roots'.mp (Multiset.count_pos.mp hpos)
  rw [IsRoot.def, hE, eval_map_algebraMap, expand_aeval] at hroot
  exact hroot

theorem not_dimitrovSqrtRational {P : ℤ[X]} (hP : Admissible P) (hodd : P.comp (-X) ≠ P) :
    ¬ DimitrovSqrtRational P := by
  classical
  rintro ⟨Q₂, Q₄, h2, h4, hrat⟩
  have hstep : ∀ δ : ℂ, aeval δ P = 0 → ∃ β : ℂ, aeval β P = 0 ∧ δ ^ 2 = β ^ 4 := by
    intro δ hδ
    obtain ⟨ε, hε, hε2⟩ :=
      h4.exists_sq_eq (aeval_sq_eq_zero_of_sqrtIsRational hP hodd h2 h4 hrat hδ)
    obtain ⟨β, hβ, hβ2⟩ := h2.exists_sq_eq hε
    exact ⟨β, hβ, by rw [← hε2, ← hβ2]; ring⟩
  set Z : Finset ℂ := (rts P).toFinset
  have hZ : ∀ z : ℂ, z ∈ Z ↔ aeval z P = 0 := fun z => by
    rw [Multiset.mem_toFinset, mem_rts_iff hP.monic]
  have hpre : ∀ z : Z, ∃ w : Z, (z : ℂ) ^ 2 = (w : ℂ) ^ 4 := by
    intro z
    obtain ⟨β, hβ, h⟩ := hstep z ((hZ z).mp z.2)
    exact ⟨⟨β, (hZ β).mpr hβ⟩, h⟩
  choose g hg using hpre
  have hiter : ∀ (m : ℕ) (z : Z), ((g^[m] z : Z) : ℂ) ^ (2 ^ (m + 1)) = (z : ℂ) ^ 2 := by
    intro m
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply']
      calc ((g (g^[m] z) : Z) : ℂ) ^ (2 ^ (m + 1 + 1))
          = (((g (g^[m] z) : Z) : ℂ) ^ 4) ^ (2 ^ m) := by rw [← pow_mul]; congr 1; ring
        _ = (((g^[m] z : Z) : ℂ) ^ 2) ^ (2 ^ m) := by rw [← hg]
        _ = ((g^[m] z : Z) : ℂ) ^ (2 ^ (m + 1)) := by rw [← pow_mul]; congr 1; ring
        _ = (z : ℂ) ^ 2 := ih z
  obtain ⟨β₀, hβ₀⟩ : ∃ β, β ∈ rts P :=
    Multiset.card_pos_iff_exists_mem.mp (by rw [card_rts hP.monic]; exact hP.natDegree_pos)
  set z₀ : Z := ⟨β₀, Multiset.mem_toFinset.mpr hβ₀⟩
  have hcycle : ∀ a b : ℕ, a < b → g^[a] z₀ = g^[b] z₀ → False := by
    intro a b hab heq
    set y : Z := g^[a] z₀
    set k := b - a
    have hk : g^[k] y = y := by
      rw [← Function.iterate_add_apply, show k + a = b by omega]
      exact heq.symm
    have hy := hiter k y
    rw [hk] at hy
    have hy0 : (y : ℂ) ≠ 0 := root_ne_zero hP.coeff0 (Multiset.mem_toFinset.mp y.2)
    have h4le : 4 ≤ 2 ^ (k + 1) :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    set n := 2 ^ (k + 1) - 2
    have hn : 2 ^ (k + 1) = n + 2 := by omega
    rw [hn, pow_add] at hy
    have hyn : (y : ℂ) ^ n = 1 :=
      mul_right_cancel₀ (pow_ne_zero 2 hy0) (by rw [hy, one_mul])
    exact hP.root_pow_ne_one ((hZ y).mp y.2) (by omega) hyn
  obtain ⟨a, b, hab, habeq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => g^[n] z₀)
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact hcycle a b h habeq
  · exact hcycle b a h habeq.symm

end

end AnalyticTools
