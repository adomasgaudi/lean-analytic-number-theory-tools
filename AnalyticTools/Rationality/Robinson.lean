import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PowerSeries.Basic
import AnalyticTools.Rationality.DimitrovIrrational
import AnalyticTools.Rationality.EvenReduction
import AnalyticTools.ThirdParty.DimitrovGraham.AnalyticFormal
import AnalyticTools.ThirdParty.DimitrovGraham.ModFourCongruence
import AnalyticTools.ThirdParty.DimitrovGraham.PolyaEndgame
import AnalyticTools.ThirdParty.DimitrovGraham.SqrtIntegrality

namespace AnalyticTools

open Polynomial

noncomputable section

theorem palindromic_even {P : ℤ[X]} (hP : Admissible P) (h : Reciprocal P) :
    P.reverse = P ∧ Even P.natDegree := by
  have he (x : ℂ) [Invertible x] :
      aeval (⅟x) P.reverse * x ^ P.natDegree = aeval x P :=
    eval₂_reverse_mul_pow (algebraMap ℤ ℂ) x P
  have hrev : P.reverse = P := by
    rcases h with hp | hn
    · exact hp
    · let _ : Invertible (1 : ℂ) := invertibleOfNonzero one_ne_zero
      have h1 := he 1
      simp only [invOf_eq_inv, inv_one, hn, map_neg, one_pow, mul_one] at h1
      exact False.elim (hP.root_pow_ne_one (α := 1) (by linear_combination -h1 / 2)
        (n := 1) one_pos (by simp))
  refine ⟨hrev, ?_⟩
  by_contra hn
  let _ : Invertible (-1 : ℂ) := invertibleOfNonzero (by norm_num)
  have hm := he (-1)
  rw [hrev, (Nat.not_even_iff_odd.mp hn).neg_one_pow] at hm
  simp only [invOf_eq_inv, inv_neg, inv_one, mul_neg_one] at hm
  exact hP.root_pow_ne_one (α := -1) (by linear_combination -hm / 2)
    (n := 2) two_pos (by norm_num)

theorem reverse_neg_arg {P : ℤ[X]} (hp : P.reverse = P) (hd : Even P.natDegree) :
    (P.comp (-X)).reverse = P.comp (-X) := by
  ext n
  have he : (P.comp (-X)).natDegree = P.natDegree := by rw [natDegree_comp]; simp
  rw [coeff_reverse, he, coeff_comp_neg_X, coeff_comp_neg_X, ← coeff_reverse, hp]
  by_cases hn : n ≤ P.natDegree
  · have eq : (-1 : ℤ) ^ (P.natDegree - n) * (-1) ^ n = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hn, hd.neg_one_pow]
    rw [revAt_le hn, show (-1 : ℤ) ^ (P.natDegree - n) = (-1) ^ n by
      calc
        _ = (-1 : ℤ) ^ (P.natDegree - n) * ((-1) ^ n * (-1) ^ n) := by
          rw [← mul_pow]; norm_num
        _ = _ := by rw [← mul_assoc, eq, one_mul]]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hn), mul_zero, mul_zero]

private theorem integral_of_congr {Q R : ℤ[X]} (hq : Q.coeff 0 = 1) (hr : R.coeff 0 = 1)
    (hc : ∀ i, (4 : ℤ) ∣ R.coeff i - Q.coeff i) :
    ∃ g : PowerSeries ℤ, PowerSeries.constantCoeff g = 1 ∧ g ^ 2 = ↑(Q * R) := by
  let W := PowerSeries.mk fun i => (R.coeff i - Q.coeff i) / 4
  have hw : (R : PowerSeries ℤ) - ↑Q = 4 * W := by
    ext i
    rw [show (4 : PowerSeries ℤ) = PowerSeries.C 4 by simp, PowerSeries.coeff_C_mul,
      map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, PowerSeries.coeff_mk]
    exact (Int.mul_ediv_cancel' (hc i)).symm
  have hw0 : PowerSeries.constantCoeff W = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, hq, hr]
    norm_num
  have hq0 : PowerSeries.constantCoeff (Q : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hq]
  obtain ⟨g, hg, hg0⟩ := Submission.exists_sq_eq_of_sq_add_four_mul ↑Q (↑Q * W) hq0
    (by rw [map_mul, hw0, mul_zero])
  refine ⟨g, hg0, ?_⟩
  rw [hg, Polynomial.coe_mul]
  linear_combination -(Q : PowerSeries ℤ) * hw

private theorem degree_prod {P : ℤ[X]} {d : ℕ} {a : Fin d → ℂ}
    (h : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (a i))) :
    P.natDegree = d := by
  rw [← natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int, h,
    Polynomial.natDegree_prod _ _ fun i _ => X_sub_C_ne_zero _]
  simp

private theorem graeffe_prod {P Q : ℤ[X]} {d : ℕ} (a : Fin d → ℂ) (hd : Even d)
    (hp : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (a i)))
    (hq : Q.map (Int.castRingHom ℂ) = ∏ i, (X - C (a i ^ 2))) :
    expand ℤ 2 Q = P * P.comp (-X) := by
  apply map_injective (Int.castRingHom ℂ) (Int.castRingHom ℂ).injective_int
  rw [map_expand, hq, map_prod, Polynomial.map_mul, map_comp, hp, Polynomial.map_neg,
    map_X, prod_comp, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, -((X - C (a i)) * ((X - C (a i)).comp (-X))) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [expand_X_sub_C rfl, sub_comp, X_comp, C_comp, C_neg]
      ring
    _ = _ := by rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hd.neg_one_pow, one_mul]

private theorem palindromic_graeffe {P Q : ℤ[X]} (hp : P.reverse = P)
    (hd : Even P.natDegree) (hq : expand ℤ 2 Q = P * P.comp (-X)) : Q.reverse = Q := by
  apply expand_injective two_pos
  rw [← reverse_expand two_pos, hq, reverse_mul_of_domain, reverse_neg_arg hp hd, hp]

private theorem get_map {α β : Type} (l : List α) (f : α → β) :
    (List.ofFn fun i : Fin l.length => f (l.get i)) = l.map f := by simp

theorem exists_integral_graeffe {P : ℤ[X]} (hP : Admissible P) (h : Reciprocal P) :
    ∃ Q R : ℤ[X], IsGraeffe P Q ∧ IsGraeffe Q R ∧ Q.Monic ∧ R.Monic ∧
      Q.natDegree = P.natDegree ∧ R.natDegree = P.natDegree ∧
      Q.reverse = Q ∧ R.reverse = R ∧
      rts Q = (rts P).map (· ^ 2) ∧ rts R = (rts P).map (· ^ 4) ∧ ∃ g : PowerSeries ℤ,
        PowerSeries.constantCoeff g = 1 ∧ g ^ 2 = ↑(Q * R) := by
  classical
  obtain ⟨hp, he⟩ := palindromic_even hP h
  let l := (rts P).toList
  let x := fun i : Fin l.length => l.get i
  have hx : P.map (Int.castRingHom ℂ) = ∏ i, (X - C (x i)) := by
    change P.map (algebraMap ℤ ℂ) = _
    rw [map_complex_eq_prod hP.monic, ← List.prod_ofFn]
    have hl : (List.ofFn fun i : Fin l.length => X - C (x i)) =
        l.map (fun a => X - C a) := get_map l (fun a => X - C a)
    rw [hl, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hrts (U : ℤ[X]) (k : ℕ)
      (hu : U.map (Int.castRingHom ℂ) = ∏ i, (X - C (x i ^ k))) :
      rts U = (rts P).map (· ^ k) := by
    change (U.map (Int.castRingHom ℂ)).roots = _
    have hl := get_map l (fun a => X - C (a ^ k))
    rw [hu, ← List.prod_ofFn, hl, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
    rw [← roots_multiset_prod_X_sub_C ((rts P).map (· ^ k)), Multiset.map_map]
    rfl
  obtain ⟨Q, R, hQ, hR, hc⟩ := Submission.exists_int_polys_pow_four_two_congr x
    (Submission.aeval_esymm_mem_range_of_map_eq_prod x P hx)
  have he' : Even l.length := degree_prod hx ▸ he
  have h2 := graeffe_prod x he' hx hQ
  have h4 := graeffe_prod (fun i => x i ^ 2) he' hQ (Q := R) (by
    simp only [← pow_mul]; exact hR)
  have dq := degree_prod hQ
  have dr := degree_prod hR
  have mq : Q.Monic := by
    apply (Function.Injective.monic_map_iff (Int.castRingHom ℂ).injective_int).mpr
    rw [hQ]
    exact monic_prod_X_sub_C _ _
  have mr : R.Monic := by
    apply (Function.Injective.monic_map_iff (Int.castRingHom ℂ).injective_int).mpr
    rw [hR]
    exact monic_prod_X_sub_C _ _
  have rq := palindromic_graeffe hp he h2
  have rr := palindromic_graeffe rq (by rw [dq]; exact he') h4
  refine ⟨Q, R, ⟨1, Or.inl rfl, by simpa using h2⟩, ⟨1, Or.inl rfl, by simpa using h4⟩,
    mq, mr, dq.trans (degree_prod hx).symm, dr.trans (degree_prod hx).symm, rq, rr, hrts Q 2 hQ, hrts R 4 hR, ?_⟩
  exact integral_of_congr (by rw [← rq, coeff_zero_reverse, mq.leadingCoeff])
    (by rw [← rr, coeff_zero_reverse, mr.leadingCoeff]) hc

open Polynomial

theorem recurrence_annihilator {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {a : ℕ → ℤ} {u v : ℂ → ℂ}
    (ha : ∀ i, L (fun z => u z * v z ^ i) = (a i : ℂ))
    {r : ℕ} {c : Fin r → ℚ}
    (hc : ∀ n, (a (n + r) : ℚ) = ∑ t : Fin r, c t * (a (n + t) : ℚ)) :
    ∃ q : ℤ[X], q ≠ 0 ∧ ∀ n : ℕ, L (fun z => u z * v z ^ n * aeval (v z) q) = 0 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  have hi (t : Fin r) : ∃ k : ℤ, (k : ℚ) = (b.val : ℚ) * c t := by
    obtain ⟨k, hk⟩ := hb t
    exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
  choose k hk using hi
  have he (n : ℕ) : b.val * a (n+r) = ∑ t : Fin r, k t * a (n+t) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hk, mul_assoc]
  let q := C b.val * X ^ r - ∑ t : Fin r, C (k t) * X ^ (t : ℕ)
  refine ⟨q, ?_, fun n => ?_⟩
  · have hq : q.coeff r = b.val := by
      unfold q
      rw [coeff_sub, coeff_C_mul_X_pow, ite_eq_left rfl,
        finsetSum_coeff, Finset.sum_eq_zero, sub_zero]
      exact fun t _ => by rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
    intro hz
    rw [hz, coeff_zero] at hq
    exact nonZeroDivisors.ne_zero b.property hq.symm
  · have hq : (fun z => u z * v z ^ n * aeval (v z) q) =
        (b.val : ℂ) • (fun z => u z * v z ^ (n + r)) -
          ∑ t : Fin r, (k t : ℂ) • (fun z => u z * v z ^ (n + t)) := by
      funext z
      simp only [q, map_sub, map_sum, map_mul, map_pow, map_intCast, aeval_X,
        eq_intCast, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, pow_add, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [hq, map_sub, map_sum]
    simp only [map_smul, ha, smul_eq_mul, sub_eq_zero]
    exact_mod_cast he n

theorem annihilator_mul {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {u v : ℂ → ℂ} {q : ℤ[X]}
    (hq : ∀ n : ℕ, L (fun z => u z * v z ^ n * aeval (v z) q) = 0)
    (p : ℤ[X]) (n : ℕ) :
    L (fun z => u z * v z ^ n * aeval (v z) (q * p)) = 0 := by
  have he : (fun z => u z * v z ^ n * aeval (v z) (q * p)) =
      ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i •
        (fun z => u z * v z ^ (n+i) * aeval (v z) q) := by
    funext z
    rw [map_mul, aeval_eq_sum_range (p := p), Finset.mul_sum, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, zsmul_eq_mul, pow_add]
      ring
  rw [he, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hq, smul_zero]

theorem annihilator_shifts {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {q : ℤ[X]}
    (h1 : ∀ n : ℕ, L (fun z => z ^ 1 * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q) = 0)
    (h2 : ∀ n : ℕ, L (fun z => z ^ 2 * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q) = 0) :
    ∀ k n : ℕ, L (fun z => z ^ (k+1) * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q) = 0 := by
  let f := fun (k n : ℕ) (z : ℂ) => z ^ (k+1) * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q
  change ∀ k n : ℕ, L (f k n) = 0
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact h1
  | one => exact h2
  | more k hk hs =>
    intro n
    have he : f (k+2) n = f (k+1) (n+1) - f k n := by
      funext z
      by_cases hz : z = 0
      · simp [f, hz]
      simp only [Pi.sub_apply, f, pow_succ]
      field_simp
      ring
    rw [he, map_sub, hs, hk, sub_zero]

theorem clear_joukowski {q : ℤ[X]} (hq : q ≠ 0) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
      aeval z Q = z ^ q.natDegree * aeval (z+z⁻¹) q := by
  let d := q.natDegree
  let f := fun i => C (q.coeff i) * (X^2 + 1)^i * X^(d-i)
  refine ⟨∑ i ∈ Finset.range (d+1), f i, ?_, ?_⟩
  · have hc : (∑ i ∈ Finset.range (d+1), f i).eval 0 = q.leadingCoeff := by
      rw [eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
      · simp [f, d]
      intro i hi
      have h := Finset.mem_range.mp hi
      simp [f, zero_pow (show d-i ≠ 0 by omega)]
    intro h
    rw [h, eval_zero] at hc
    exact hq (leadingCoeff_eq_zero.mp hc.symm)
  · intro z hz
    rw [map_sum, aeval_eq_sum_range (p := q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have h : z^2 + 1 = z * (z+z⁻¹) := by rw [mul_add, mul_inv_cancel₀ hz, sq]
    simp only [f, map_mul, map_pow, map_add, map_intCast, aeval_X, map_one,
      eq_intCast, zsmul_eq_mul, h, mul_pow, pow_sub₀ _ hz hi']
    change _ = z ^ d * _
    field_simp

theorem poly_shift_annihilator {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {q : ℤ[X]} (hq : q ≠ 0)
    (h1 : ∀ n : ℕ, L (fun z => z ^ 1 * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q) = 0)
    (h2 : ∀ n : ℕ, L (fun z => z ^ 2 * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q) = 0) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ ∀ k : ℕ, L (fun z => z ^ (k+1) * aeval z Q) = 0 := by
  obtain ⟨Q, hQ, h⟩ := clear_joukowski hq
  refine ⟨Q, hQ, fun k => ?_⟩
  have he : (fun z : ℂ => z ^ (k+1) * aeval z Q) = fun z =>
      z ^ (k + q.natDegree + 1) * (z+z⁻¹)^0 * aeval (z+z⁻¹) q := by
    funext z
    by_cases hz : z = 0
    · simp [hz]
    rw [h z hz, pow_zero, pow_add, pow_add, pow_add]
    ring
  rw [he, annihilator_shifts h1 h2]

theorem rational_of_annihilator {D Q : ℤ[X]} {g : PowerSeries ℤ} {d : ℕ}
    (hg : g ^ 2 = ↑D) (hQ : Q ≠ 0)
    (hrec : ∀ k : ℕ, ∑ i ∈ Finset.range (Q.natDegree+1),
      Q.coeff i * PowerSeries.coeff (k + 1 + i + d) g = 0) : SqrtIsRational D := by
  let m := Q.natDegree
  let q := ∑ i ∈ Finset.range (m+1), C (Q.coeff i) * X^(m-i)
  have hq : q ≠ 0 := by
    have hc : q.eval 0 = Q.leadingCoeff := by
      unfold q
      rw [eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
      · simp [m]
      intro i hi
      have := Finset.mem_range.mp hi
      simp [zero_pow (show m-i ≠ 0 by omega)]
    intro he
    rw [he, eval_zero] at hc
    exact hQ (leadingCoeff_eq_zero.mp hc.symm)
  let N := m + 1 + d
  let p := PowerSeries.trunc N ((q : PowerSeries ℤ) * g)
  have hp : (p : PowerSeries ℤ) = ↑q * g := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    obtain ⟨k, hk⟩ : ∃ k, n = m + 1 + d + k := ⟨n-N, by unfold N at *; omega⟩
    unfold q
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum,
      ← hrec k]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), show n - (m-i) = k+1+i+d by omega]
  refine ⟨p, q, hq, ?_⟩
  apply Polynomial.coe_injective
  rw [Polynomial.coe_pow, Polynomial.coe_mul, Polynomial.coe_pow, hp, mul_pow, hg]

theorem square_of_moment_relation {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {D Q : ℤ[X]}
    {g : PowerSeries ℤ} {d : ℕ} {e : ℤ} (he : e ≠ 0) (hg : g ^ 2 = ↑D)
    (ht : ∀ k : ℕ, 0 < k → L (fun z => z ^ k) = ((e * PowerSeries.coeff (k+d) g : ℤ) : ℂ))
    (hQ : Q ≠ 0) (h : ∀ k : ℕ, L (fun z => z ^ (k+1) * aeval z Q) = 0) :
    SqrtIsRational D := by
  apply rational_of_annihilator (d := d) hg hQ
  intro k
  have heq : (fun z : ℂ => z ^ (k+1) * aeval z Q) =
      ∑ i ∈ Finset.range (Q.natDegree+1), Q.coeff i • (fun z : ℂ => z ^ (k+1+i)) := by
    funext z
    rw [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Pi.smul_apply, zsmul_eq_mul, pow_add]; ring
  have hh := h k
  rw [heq, map_sum] at hh
  apply mul_left_cancel₀ he
  rw [mul_zero, Finset.mul_sum]
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum, Int.cast_zero, ← hh]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul, ht _ (by omega), zsmul_eq_mul]
    push_cast
    ring

theorem monic_family {p : ℂ[X]} (hp : p.Monic) (hd : 0 < p.natDegree)
    {ρ M : ℝ} (hρ : 0 < ρ)  :
    ∃ (q : ℕ → ℂ[X]) (A : ℝ), 0 ≤ A ∧ (∀ i, (q i).Monic) ∧
      (∀ i, (q i).natDegree = i) ∧
      ∀ i (w : ℂ), ‖w‖ ≤ M → ‖p.eval w‖ ≤ ρ ^ p.natDegree → ‖(q i).eval w‖ ≤ A * ρ ^ i := by
  let d := p.natDegree
  let B := max 1 (M / ρ)
  have hB : 1 ≤ B := le_max_left _ _
  have hb : 0 ≤ B := zero_le_one.trans hB
  refine ⟨fun i => X ^ (i % d) * p ^ (i / d), B ^ d, by positivity,
    fun i => (monic_X.pow _).mul (hp.pow _), fun i => ?_, fun i w hw hw' => ?_⟩
  · rw [natDegree_mul (monic_X.pow _).ne_zero (hp.pow _).ne_zero, natDegree_X_pow,
      natDegree_pow, Nat.mul_comm, Nat.mod_add_div]
  · have hwB : ‖w‖ ≤ B * ρ := (div_le_iff₀ hρ).mp
      ((div_le_div_of_nonneg_right hw hρ.le).trans (le_max_right _ _))
    rw [eval_mul, eval_pow, eval_X, eval_pow, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ (B * ρ) ^ (i % d) * (ρ ^ d) ^ (i / d) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwB _)
          (pow_le_pow_left₀ (norm_nonneg _) hw' _) (by positivity) (by positivity)
      _ = B ^ (i % d) * ρ ^ i := by
        rw [mul_pow, mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB (Nat.mod_lt i hd).le) (by positivity)

private theorem pairing_eq_moment (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) (u v : ℂ → ℂ)
    {q : ℂ[X]} {n : ℕ} (h : q.natDegree < n) :
    LeanEval.Pairing.pairing (fun i => L (fun z => u z * v z ^ i)) n q =
      L (fun z => u z * q.eval (v z)) := by
  have he : (fun z => u z * q.eval (v z)) =
      ∑ i ∈ Finset.range n, q.coeff i • (fun z => u z * v z ^ i) := by
    funext z
    rw [eval_eq_sum_range' h, Finset.mul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [he, map_sum]
  simp only [LeanEval.Pairing.pairing, map_smul, smul_eq_mul]

theorem recurrence_of_chebyshev {p : ℂ[X]} (hp : p.Monic) (hd : 0 < p.natDegree)
    {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {a : ℕ → ℤ} {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u {(0 : ℂ)}ᶜ) (hv : DifferentiableOn ℂ v {(0 : ℂ)}ᶜ)
    (ha : ∀ i, L (fun z => u z * v z ^ i) = (a i : ℂ))
    {C ρ : ℝ} {K : Set ℂ} (hC : 0 ≤ C) (hρ : 0 < ρ) (hlt : ρ < 1)
    (hK : IsCompact K) (h0 : 0 ∉ K) (hb : ∀ z ∈ K, ‖p.eval (v z)‖ ≤ ρ ^ p.natDegree)
    (hL : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {(0:ℂ)}ᶜ → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ K, ‖f z‖ ≤ B) → ‖L f‖ ≤ C * B) :
    ∃ r, ∃ c : Fin r → ℚ, ∀ n, (a (n + r) : ℚ) = ∑ t : Fin r, c t * (a (n + t) : ℚ) := by
  have hsub : K ⊆ {(0 : ℂ)}ᶜ := fun z hz he => h0 ((show z = 0 from he) ▸ hz)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hv.continuousOn.mono hsub)
  obtain ⟨U, hU⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hsub)
  obtain ⟨q, A, hA, hm, hdeg, hq⟩ := monic_family hp hd (M := |M|) hρ
  apply LeanEval.PolyaEndgame.exists_recurrence_of_decay hm hdeg
    (C := C * |U| * A ^ 2) (by positivity) hρ.le hlt
  intro i j
  have hdij : (q i * q j).natDegree < i + j + 1 := by
    rw [natDegree_mul (hm i).ne_zero (hm j).ne_zero, hdeg, hdeg]; omega
  rw [← funext ha, pairing_eq_moment L u v hdij]
  have hdiff : DifferentiableOn ℂ (fun z => u z * (q i * q j).eval (v z)) {(0:ℂ)}ᶜ :=
    by
      have hdv := (q i * q j).differentiable.comp_differentiableOn hv
      exact hu.mul hdv
  refine (hL _ hdiff (|U| * (A * ρ ^ i * (A * ρ ^ j))) (by positivity) ?_).trans
    (le_of_eq (by rw [pow_add]; ring))
  intro z hz
  have hvz := (hM z hz).trans (le_abs_self M)
  rw [eval_mul, norm_mul, norm_mul]
  exact mul_le_mul ((hU z hz).trans (le_abs_self U))
    (mul_le_mul (hq i _ hvz (hb z hz)) (hq j _ hvz (hb z hz)) (norm_nonneg _) (by positivity))
    (by positivity) (abs_nonneg _)

set_option maxHeartbeats 600000 in

theorem integral_joukowski_moment {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {a : ℤ → ℤ}
    (ha : ∀ k : ℤ, L (fun z => z ^ k) = (a k : ℂ))
    {C : ℝ} {K : Set ℂ} (h0 : (0 : ℂ) ∉ K)
    (hL : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {(0:ℂ)}ᶜ → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ K, ‖f z‖ ≤ B) → ‖L f‖ ≤ C * B) (k : ℤ) (n : ℕ) :
    ∃ b : ℤ, L (fun z => z ^ k * (z + z⁻¹) ^ n) = (b : ℂ) := by
  induction n generalizing k with
  | zero => exact ⟨a k, by simpa using ha k⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih (k + 1)
    obtain ⟨c, hc⟩ := ih (k - 1)
    let f := fun (i : ℤ) (m : ℕ) (z : ℂ) => z ^ i * (z + z⁻¹) ^ m
    have hf (i : ℤ) (m : ℕ) : DifferentiableOn ℂ (f i m) {(0:ℂ)}ᶜ := by
      have hI : DifferentiableOn ℂ (fun z : ℂ => z) {(0:ℂ)}ᶜ := differentiableOn_id
      have hn : ∀ z ∈ ({(0:ℂ)}ᶜ : Set ℂ), z ≠ 0 := fun _ hz => hz
      exact (hI.zpow (m := i) (Or.inl hn)).mul ((hI.add (hI.inv hn)).pow m)
    have h := hL _ ((hf k (n+1)).sub ((hf (k+1) n).add (hf (k-1) n))) 0 le_rfl (by
      intro z hz
      have hn : z ≠ 0 := fun h => h0 (h ▸ hz)
      simp only [Pi.sub_apply, Pi.add_apply, f, zpow_add₀ hn, zpow_sub₀ hn, zpow_one,
        div_eq_mul_inv, pow_succ]
      ring_nf
      simp)
    rw [mul_zero] at h
    have he := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    rw [map_sub, map_add, sub_eq_zero] at he
    refine ⟨b + c, ?_⟩
    rw [Int.cast_add, ← hb, ← hc]
    exact he

def contourMoment (F : ℂ → ℂ) (r R : ℝ) (f : ℂ → ℂ) : ℂ :=
  ((∮ z in C(0, R), F z * f z / z) - (∮ z in C(0, r), F z * f z / z)) /
    (2 * Real.pi * Complex.I)

end

end AnalyticTools

namespace AnalyticTools

open Complex Set Filter MeasureTheory
open scoped Real Topology Interval

noncomputable section

private def defect (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  I • fderiv ℝ g z 1 - fderiv ℝ g z I

private theorem defect_zero {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    defect g z = 0 := by
  rw [defect, (hg.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp

private theorem defect_mul {g h : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℂ h z) : defect (g * h) z = defect g z * h z := by
  have he := defect_zero hh
  simp only [defect, fderiv_mul hg (hh.restrictScalars ℝ), add_apply,
    smul_apply, smul_eq_mul] at he ⊢
  rw [sub_eq_zero.mp he |>.symm]
  ring

private theorem smooth_cutoff {E U : Set ℂ} {F : ℂ → ℂ} (hE : IsClosed E)
    (hU : IsOpen U) (hEU : E ⊆ U) (hF : DifferentiableOn ℂ F Eᶜ) :
    ∃ G : ℂ → ℂ, ContDiff ℝ 1 G ∧ EqOn G F Uᶜ ∧
      ∀ z ∉ U, DifferentiableAt ℂ G z := by
  obtain ⟨V, hV, hEV, hVU⟩ := normal_exists_closure_subset hE hU hEU
  obtain ⟨W, hW, hEW, hWV⟩ := normal_exists_closure_subset hE hV hEV
  obtain ⟨φ, hφ, _, h₀, h₁⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1) (isClosed_closure (s := W))
      hV.isClosed_compl (disjoint_compl_right.mono_left hWV)
  let G := fun z => (φ z : ℂ) * F z
  have hGF : EqOn G F Vᶜ := by
    intro z hz
    simp [G, (h₁ z).mp hz]
  refine ⟨G, ?_, hGF.mono (compl_subset_compl.mpr (subset_closure.trans hVU)), ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ E
    · have he : G =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hW.mem_nhds (hEW hz)] with w hw
        simp [G, (h₀ w).mp (subset_closure hw)]
      exact contDiffAt_const.congr_of_eventuallyEq he
    · exact (ofRealCLM.contDiff.comp hφ).contDiffAt.mul
        ((hF.analyticAt (hE.isOpen_compl.mem_nhds hz)).contDiffAt.restrict_scalars ℝ)
  · intro z hz
    have he : G =ᶠ[𝓝 z] F := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show z ∈ (closure V)ᶜ from fun h => hz (hVU h))] with w hw
      exact hGF (fun hw' => hw (subset_closure hw'))
    exact (hF.differentiableAt (hE.isOpen_compl.mem_nhds
      (show z ∈ Eᶜ from fun h => hz (hEU h)))).congr_of_eventuallyEq he

private theorem integral_log (G : ℂ → ℂ) (b : ℝ) :
    (∮ z in C(0, Real.exp b), G z / z) =
      I • ∫ y in (0 : ℝ)..(2 * π), G (exp (b + y * I)) := by
  rw [← intervalIntegral.integral_smul]
  unfold circleIntegral
  congr 1
  funext y
  have hn := circleMap_ne_center (c := (0 : ℂ)) (θ := y) (Real.exp_pos b).ne'
  have he : circleMap 0 (Real.exp b) y = exp (b + y * I) := by
    simp [circleMap, exp_add]
  rw [deriv_circleMap, ← he, smul_eq_mul, smul_eq_mul]
  field_simp

private theorem boundary_log {G : ℂ → ℂ} (hc : ContDiff ℝ 1 (G ∘ exp)) (a b : ℝ) :
    (∮ z in C(0, Real.exp b), G z / z) - (∮ z in C(0, Real.exp a), G z / z) =
      ∫ x in a..b, ∫ y in (0 : ℝ)..(2 * π), defect (G ∘ exp) (x + y * I) := by
  have hc' : Continuous (defect (G ∘ exp)) :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).const_smul I |>.sub
      ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have h := integral_boundary_rect_of_differentiableOn_real (G ∘ exp)
    ⟨a, 0⟩ ⟨b, 2 * π⟩ (hc.differentiable one_ne_zero).differentiableOn
    (hc'.continuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc))
  rw [integral_log, integral_log]
  simpa [Function.comp_def, exp_periodic _, defect] using h

theorem contourMoment_bound {E U : Set ℂ} {F : ℂ → ℂ} {r R : ℝ} (hE : IsClosed E)
    (hU : IsOpen U) (hEU : E ⊆ U) (hr : 0 < r) (hrR : r ≤ R)
    (hA : ∀ z ∈ E, r < ‖z‖ ∧ ‖z‖ < R) (hF : DifferentiableOn ℂ F Eᶜ) :
    ∃ C : ℝ, ∃ K : Set ℂ, IsCompact K ∧ (0 : ℂ) ∉ K ∧ K ⊆ U ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {(0 : ℂ)}ᶜ → ∀ B : ℝ, 0 ≤ B →
        (∀ z ∈ K, ‖f z‖ ≤ B) → ‖contourMoment F r R f‖ ≤ C * B := by
  obtain ⟨a, rfl⟩ : ∃ a, Real.exp a = r := ⟨Real.log r, Real.exp_log hr⟩
  obtain ⟨b, rfl⟩ : ∃ b, Real.exp b = R := ⟨Real.log R, Real.exp_log (hr.trans_le hrR)⟩
  obtain ⟨V, hV, hEV, hVU⟩ := normal_exists_closure_subset hE
    (hU.inter (isOpen_lt continuous_const continuous_norm |>.inter
      (isOpen_lt continuous_norm continuous_const)))
      (show E ⊆ U ∩ ({z | Real.exp a < ‖z‖} ∩ {z | ‖z‖ < Real.exp b}) from
        fun z hz => ⟨hEU hz, hA z hz⟩)
  obtain ⟨G, hG, heq, hd⟩ := smooth_cutoff hE hV hEV hF
  let D : Set ℂ := [[a, b]] ×ℂ [[0, 2 * π]]
  have hD : IsCompact D := isCompact_uIcc.reProdIm isCompact_uIcc
  have hc : ContDiff ℝ 1 (G ∘ exp) :=
    hG.comp Complex.contDiff_exp
  have hc' : Continuous (defect (G ∘ exp)) :=
    ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).const_smul I |>.sub
      ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hc'.continuousOn
  let K := exp '' D ∩ closure V
  refine ⟨max M 0 * |2 * π - 0| * |b - a| / ‖(2 * π * I : ℂ)‖, K,
    (hD.image continuous_exp).inter_right isClosed_closure, ?_, ?_, ?_⟩
  · rintro ⟨⟨z, _, he⟩, _⟩
    exact exp_ne_zero z he
  · exact fun z hz => (hVU hz.2).1
  intro f hf B hB hbound
  have hf' : Differentiable ℂ (f ∘ exp) := fun z =>
    (hf.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds
      (show exp z ∈ {(0 : ℂ)}ᶜ from exp_ne_zero z))).comp z (differentiable_exp z)
  have hb : ∀ z ∈ D, ‖defect ((G * f) ∘ exp) z‖ ≤ max M 0 * B := by
    intro z hz
    change ‖defect ((G ∘ exp) * (f ∘ exp)) z‖ ≤ _
    rw [defect_mul (hc.differentiable one_ne_zero z) (hf' z)]
    by_cases h : exp z ∈ V
    · rw [norm_mul]
      exact mul_le_mul ((hM z hz).trans (le_max_left _ _))
        (hbound _ ⟨mem_image_of_mem _ hz, subset_closure h⟩) (norm_nonneg _) (le_max_right _ _)
    · rw [defect_zero ((hd _ h).comp z (differentiable_exp z)), zero_mul, norm_zero]
      exact mul_nonneg (le_max_right _ _) hB
  have he : ∀ t : ℝ, t = a ∨ t = b →
      (∮ z in C(0, Real.exp t), F z * f z / z) =
        ∮ z in C(0, Real.exp t), (G * f) z / z := by
    intro t ht
    apply circleIntegral.integral_congr (Real.exp_pos t).le
    intro z hz
    have hn : ‖z‖ = Real.exp t := by simpa using hz
    have hv : z ∉ V := by
      intro h
      obtain ⟨_, hl, hu⟩ := hVU (subset_closure h)
      change Real.exp a < ‖z‖ at hl
      change ‖z‖ < Real.exp b at hu
      rcases ht with rfl | rfl
      · exact hl.ne' hn
      · exact hu.ne hn
    simp only [Pi.mul_apply, heq hv]
  have hgf : ContDiff ℝ 1 ((G * f) ∘ exp) :=
    hc.mul (hf'.contDiff.restrict_scalars ℝ)
  rw [contourMoment, he _ (.inr rfl), he _ (.inl rfl), boundary_log hgf, norm_div]
  rw [div_mul_eq_mul_div, show max M 0 * |2 * π - 0| * |b - a| * B =
      (max M 0 * B * |2 * π - 0|) * |b - a| by ring]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  apply hb
  constructor
  · simpa using uIoc_subset_uIcc hx
  · simpa using uIoc_subset_uIcc hy

end

end AnalyticTools

namespace AnalyticTools

open Set Metric

noncomputable section

private def punctured : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | DifferentiableOn ℂ f {(0 : ℂ)}ᶜ}
  zero_mem' := differentiableOn_const _
  add_mem' := fun {_ _} hf hg => DifferentiableOn.add hf hg
  smul_mem' := fun a _ hf => DifferentiableOn.const_smul hf a

private theorem circle_factor {F f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ContinuousOn F (sphere 0 ρ)) (hf : DifferentiableOn ℂ f {(0 : ℂ)}ᶜ) :
    CircleIntegrable (fun z => F z * f z / z) 0 ρ := by
  have hn : ∀ z ∈ sphere (0 : ℂ) ρ, z ≠ 0 := by
    rintro _ hz rfl
    simp [hρ.ne] at hz
  exact ContinuousOn.circleIntegrable hρ.le
    ((hF.mul (hf.continuousOn.mono (fun {z} hz => hn z hz))).div continuousOn_id hn)

theorem exists_linear_contourMoment {E : Set ℂ} {F : ℂ → ℂ} {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : ∀ z ∈ E, r < ‖z‖ ∧ ‖z‖ < R)
    (hF : DifferentiableOn ℂ F Eᶜ) :
    ∃ L : (ℂ → ℂ) →ₗ[ℂ] ℂ, ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {(0 : ℂ)}ᶜ →
      L f = contourMoment F r R f := by
  have hr' : ContinuousOn F (sphere 0 r) := hF.continuousOn.mono (by
    intro z hz h
    exact (hA z h).1.ne' (by simpa using hz))
  have hR' : ContinuousOn F (sphere 0 R) := hF.continuousOn.mono (by
    intro z hz h
    exact (hA z h).2.ne (by simpa using hz))
  let T : punctured →ₗ[ℂ] ℂ := {
    toFun := fun f => contourMoment F r R f
    map_add' := by
      intro f g
      have hf : DifferentiableOn ℂ f.val {(0 : ℂ)}ᶜ := f.property
      have hg : DifferentiableOn ℂ g.val {(0 : ℂ)}ᶜ := g.property
      simp only [contourMoment, Submodule.coe_add, Pi.add_apply, mul_add, add_div]
      rw [circleIntegral.integral_add (circle_factor (hr.trans_le hrR) hR' hf)
          (circle_factor (hr.trans_le hrR) hR' hg),
        circleIntegral.integral_add (circle_factor hr hr' hf) (circle_factor hr hr' hg)]
      ring
    map_smul' := by
      intro a f
      have eq : ∀ z : ℂ, F z * (a • f.val z) / z = a • (F z * f.val z / z) := by
        intro z
        simp only [smul_eq_mul]
        ring
      simp only [contourMoment, Submodule.coe_smul, Pi.smul_apply, eq,
        circleIntegral.integral_smul, RingHom.id_apply]
      simp only [smul_eq_mul]
      ring }
  obtain ⟨L, hL⟩ := T.exists_extend
  exact ⟨L, fun f hf => DFunLike.congr_fun hL (⟨f, hf⟩ : punctured)⟩

end

end AnalyticTools

namespace AnalyticTools

open Complex Set Metric LeanEval.TaylorRemainder
open scoped Real Topology

noncomputable section

def circleCoeff (H : ℂ → ℂ) (r : ℝ) (k : ℤ) : ℂ :=
  (∮ z in C(0, r), H z * z ^ k / z) / (2 * π * I)

set_option maxHeartbeats 650000 in
private theorem circleCoeff_neg {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (closedBall 0 r)) (k : ℕ) :
    circleCoeff H r (-(k : ℤ)) = coeff H k := by
  induction k generalizing H with
  | zero =>
    have h := hH.circleIntegral_sub_inv_smul (mem_ball_self hr)
    have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    simp only [sub_zero, smul_eq_mul, ← div_eq_inv_mul] at h
    simp only [circleCoeff, Nat.cast_zero, neg_zero, zpow_zero, mul_one, h]
    rw [mul_div_cancel_left₀ _ hne]
    rfl
  | succ k ih =>
    have hD := (Complex.differentiableOn_dslope (closedBall_mem_nhds (0 : ℂ) hr)).mpr hH
    rw [coeff_succ, ← ih hD, circleCoeff, circleCoeff]
    refine congrArg (fun x : ℂ => x / (2 * π * I)) ?_
    have hc : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := by
      rintro _ hz rfl
      simp [hr.ne] at hz
    have hi : CircleIntegrable (fun z => dslope H 0 z * z ^ (-(k : ℤ)) / z) 0 r :=
      ContinuousOn.circleIntegrable hr.le
        (((hD.continuousOn.mono sphere_subset_closedBall).mul
          (continuousOn_id.zpow₀ _ (fun z hz => Or.inl (hc z hz)))).div continuousOn_id hc)
    have hj : CircleIntegrable (fun z : ℂ => H 0 * (z - 0) ^ (-(k : ℤ) - 2)) 0 r := by
      simp only [sub_zero]
      exact ContinuousOn.circleIntegrable hr.le (continuousOn_const.mul
        (continuousOn_id.zpow₀ _ (fun z hz => Or.inl (hc z hz))))
    have hzero : (∮ z in C(0, r), H 0 * (z - 0) ^ (-(k : ℤ) - 2)) = 0 := by
      rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_zpow_of_ne
        (show -(k : ℤ) - 2 ≠ -1 by omega), mul_zero]
    conv_rhs => rw [← add_zero (∮ z in C(0, r), dslope H 0 z * z ^ (-(k : ℤ)) / z)]
    refine Eq.trans ?_ (congrArg (fun t : ℂ =>
      (∮ z in C(0, r), dslope H 0 z * z ^ (-(k : ℤ)) / z) + t) hzero)
    rw [← circleIntegral.integral_add hi hj]
    apply circleIntegral.integral_congr hr.le
    intro z hz
    dsimp only
    have hn := hc z hz
    have he := sub_smul_dslope H 0 z
    rw [sub_zero, smul_eq_mul] at he
    rw [sub_zero, Nat.cast_succ, neg_add, zpow_add₀ hn, zpow_sub₀ hn, zpow_neg_one,
      zpow_ofNat, show H z = z * dslope H 0 z + H 0 from (eq_sub_iff_add_eq.mp he).symm]
    field_simp

private theorem circleCoeff_pos {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hH : DifferentiableOn ℂ H (closedBall 0 r)) {k : ℤ} (hk : 0 < k) :
    circleCoeff H r k = 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k-1).toNat, by omega⟩
  have hd : DifferentiableOn ℂ (fun z => H z * z ^ n) (closedBall 0 r) :=
    hH.mul (differentiableOn_id.pow n)
  have he := (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  unfold circleCoeff
  suffices (∮ z in C(0, r), H z * z ^ k / z) = ∮ z in C(0, r), H z * z ^ n by
    rw [this, he, zero_div]
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hz0 : z ≠ 0 := by rintro rfl; simp [hr.ne] at hz
  dsimp only
  rw [hn, zpow_add₀ hz0, zpow_natCast, zpow_one, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

private theorem circleCoeff_inv {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (k : ℤ) :
    circleCoeff H r⁻¹ k = circleCoeff (fun z => H z⁻¹) r (-k) := by
  have aux (G : ℂ → ℂ) (t : ℝ) (ht : 0 < t) (j : ℤ) :
      circleCoeff G t j =
        (∫ y in (0 : ℝ)..(2 * π), I * (G (circleMap 0 t y) * circleMap 0 t y ^ j)) /
          (2 * π * I) := by
    unfold circleCoeff circleIntegral
    congr 2
    funext y
    have hn := circleMap_ne_center (c := (0 : ℂ)) (θ := y) ht.ne'
    rw [deriv_circleMap, smul_eq_mul]
    field_simp
  rw [aux H _ (inv_pos.mpr hr), aux _ _ hr]
  congr 1
  have he := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := 2 * π)
    (fun y => I * (H (circleMap 0 r⁻¹ y) * circleMap 0 r⁻¹ y ^ k)) (2 * π)
  rw [sub_self, sub_zero] at he
  rw [← he]
  congr 1
  funext y
  rw [sub_eq_neg_add, periodic_circleMap _ _ _, ← circleMap_zero_inv, inv_zpow, zpow_neg]

open Polynomial

private theorem inversion_sign {D : ℤ[X]} {d : ℕ} {E : Set ℂ} {F : ℂ → ℂ} {r : ℝ}
    (hrev : D.reverse = D) (hdeg : D.natDegree = 2*d)
    (hF : DifferentiableOn ℂ F Eᶜ) (hsq : ∀ z ∈ Eᶜ, F z ^ 2 = aeval z D)
    (hr : 0 < r) (hA : ∀ z ∈ E, r < ‖z‖ ∧ ‖z‖ < r⁻¹)
    (hN : ∀ z ∈ sphere (0 : ℂ) r, F z ≠ 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ z ∈ sphere (0 : ℂ) r, F z⁻¹ * z ^ d = e * F z := by
  let S := sphere (0 : ℂ) r
  let q := fun z : ℂ => F z⁻¹ * z ^ d / F z
  have hn : ∀ z ∈ S, z ≠ 0 := by
    rintro _ hz rfl
    simp [S, hr.ne] at hz
  have hi : MapsTo (fun z : ℂ => z⁻¹) S Eᶜ := by
    intro z hz h
    exact (hA z⁻¹ h).2.ne (by rw [norm_inv, show ‖z‖ = r by simpa [S] using hz])
  have hs : S ⊆ Eᶜ := by
    intro z hz h
    exact (hA z h).1.ne' (by simpa [S] using hz)
  have hc : ContinuousOn q S :=
    ((hF.continuousOn.comp (continuousOn_id.inv₀ hn) hi).mul (continuousOn_id.pow d)).div
      (hF.continuousOn.mono hs) hN
  let T : Set ℂ := {1, -1}
  have ht : MapsTo q S T := by
    intro z hz
    let : Invertible z := invertibleOfNonzero (hn z hz)
    have he : aeval (⅟z) D.reverse * z ^ D.natDegree = aeval z D :=
      eval₂_reverse_mul_pow (algebraMap ℤ ℂ) z D
    rw [invOf_eq_inv, hrev, hdeg, Nat.mul_comm, pow_mul] at he
    have hq : q z ^ 2 = 1 := by
      unfold q
      rw [div_pow, mul_pow, hsq _ (hi hz), he, ← hsq _ (hs hz), div_self (pow_ne_zero _ (hN z hz))]
    exact sq_eq_one_iff.mp hq
  have hp := isPreconnected_sphere (by simp) (0 : ℂ) r
  obtain ⟨y, hy, he⟩ := hp.eqOn_const_of_mapsTo
    (show T.Finite by simp [T]).isDiscrete hc ht ⟨1, by simp [T]⟩
  have hy' : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ y = (e : ℂ) := by
    rcases (show y = 1 ∨ y = -1 from hy) with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨e, he', rfl⟩ := hy'
  exact ⟨e, he', fun z hz => (div_eq_iff (hN z hz)).mp (he hz)⟩

private theorem contour_radius {E : Set ℂ} {F : ℂ → ℂ}
    (hE : IsCompact E) (h0 : 0 ∉ E) (hF : DifferentiableOn ℂ F Eᶜ) (hF0 : F 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ r⁻¹ ∧ (∀ z ∈ E, r < ‖z‖ ∧ ‖z‖ < r⁻¹) ∧
      ∀ z ∈ sphere (0 : ℂ) r, F z ≠ 0 := by
  let T := (fun z : ℂ => z⁻¹) '' E
  have hn : ∀ z ∈ E, z ≠ 0 := by rintro _ hz rfl; exact h0 hz
  have ht : IsCompact T := hE.image_of_continuousOn (continuousOn_id.inv₀ hn)
  have ht0 : (0 : ℂ) ∉ T := by
    rintro ⟨z, hz, he⟩
    exact inv_ne_zero (hn z hz) he
  have hu : Eᶜ ∈ 𝓝 (0 : ℂ) := hE.isClosed.isOpen_compl.mem_nhds h0
  have hf : {z | F z ≠ 0} ∈ 𝓝 (0 : ℂ) :=
    (hF.continuousOn.continuousAt hu).eventually_ne hF0
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem hu (Filter.inter_mem (ht.isClosed.isOpen_compl.mem_nhds ht0)
      (Filter.inter_mem hf (ball_mem_nhds (0 : ℂ) one_pos))))
  have hr1 : r < 1 := by
    have hr' : (r : ℂ) ∈ closedBall (0 : ℂ) r := by simp [abs_of_pos hr]
    simpa [abs_of_pos hr] using (h hr').2.2.2
  refine ⟨r, hr, hr1.le.trans (one_le_inv₀ hr |>.mpr hr1.le), ?_,
    fun _ hz => (h (sphere_subset_closedBall hz)).2.2.1⟩
  intro z hz
  constructor
  · exact lt_of_not_ge fun hle => (h (show z ∈ closedBall (0 : ℂ) r by simpa using hle)).1 hz
  · apply (lt_inv_comm₀ (norm_pos_iff.mpr (hn _ hz)) hr).mpr
    exact lt_of_not_ge fun hle => (h (show z⁻¹ ∈ closedBall (0 : ℂ) r by
      simpa [norm_inv] using hle)).2.1 (mem_image_of_mem _ hz)

private theorem integral_of_inner {D : ℤ[X]} {g : PowerSeries ℤ} {E : Set ℂ} {F : ℂ → ℂ}
    {r : ℝ} (hr : 0 < r) (hs : closedBall (0 : ℂ) r ⊆ Eᶜ)
    (hg : g ^ 2 = ↑D) (hg0 : PowerSeries.constantCoeff g = 1)
    (hE : IsClosed E) (h0 : 0 ∉ E) (hF : DifferentiableOn ℂ F Eᶜ)
    (hsq : ∀ z ∈ Eᶜ, F z ^ 2 = aeval z D)
    {b : ℤ} (hb : b = 1 ∨ b = -1) (he : F 0 = (b : ℂ)) (k : ℕ) :
    circleCoeff F r (-(k : ℤ)) = (b : ℂ) * ((PowerSeries.coeff k g : ℤ) : ℂ) := by
  let S := fun z => (b : ℂ) * F z
  have hb' : (b : ℂ) ^ 2 = 1 := by rcases hb with rfl | rfl <;> norm_num
  have hS0 : S 0 = 1 := by rw [show S 0 = (b : ℂ) * F 0 from rfl, he, ← sq, hb']
  have hSd : DifferentiableOn ℂ S Eᶜ := differentiableOn_const _ |>.mul hF
  have hSsq : ∀ z ∈ Eᶜ, S z ^ 2 = (D.map (Int.castRingHom ℂ)).eval z := by
    intro z hz
    unfold S
    rw [mul_pow, hb', one_mul, hsq z hz, eval_map]
    rfl
  let t := PowerSeries.map (Int.castRingHom ℂ) g
  have ht0 : PowerSeries.constantCoeff t = 1 := by
    unfold t
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hg0, map_one]
  have ht : t ^ 2 = ((D.map (Int.castRingHom ℂ)) : PowerSeries ℂ) := by
    unfold t
    rw [← map_pow, hg, Polynomial.polynomial_map_coe]
  have hc := LeanEval.AnalyticFormal.coeff_eq_of_sq hE.isOpen_compl h0 hSd hS0 hSsq ht0 ht k
  rw [← circleCoeff_neg hr (hSd.mono hs), show t = PowerSeries.map (Int.castRingHom ℂ) g from rfl, PowerSeries.coeff_map] at hc
  change circleCoeff S r (-(k : ℤ)) = ((PowerSeries.coeff k g : ℤ) : ℂ) at hc
  rw [← hc]
  have hs' : ∀ z : ℂ, S z * z ^ (-(k : ℤ)) / z =
      (b : ℂ) * (F z * z ^ (-(k : ℤ)) / z) := by
    intro z
    unfold S
    ring
  simp only [circleCoeff, hs', circleIntegral.integral_const_mul]
  rw [← mul_div_assoc, ← mul_assoc, ← sq, hb', one_mul]

private theorem integral_of_outer {F : ℂ → ℂ} {d : ℕ} {e : ℤ} {r : ℝ} (hr : 0 < r)
    (he : ∀ z ∈ sphere (0 : ℂ) r, F z⁻¹ * z ^ d = e * F z) (k : ℤ) :
    circleCoeff F r⁻¹ k = (e : ℂ) * circleCoeff F r (-(k + d)) := by
  rw [circleCoeff_inv hr, circleCoeff, circleCoeff, ← mul_div_assoc,
    ← circleIntegral.integral_const_mul]
  apply congrArg (fun x : ℂ => x / (2 * π * I))
  apply circleIntegral.integral_congr hr.le
  intro z hz
  have hn : z ≠ 0 := by rintro rfl; simp [hr.ne] at hz
  dsimp only
  rw [neg_add, zpow_add₀ hn, zpow_neg z (d : ℤ), zpow_natCast,
    ← mul_div_assoc, ← mul_assoc, ← he z hz]
  field_simp

theorem exists_integral_moments {D : ℤ[X]} {d : ℕ} {g : PowerSeries ℤ} {E : Set ℂ}
    {F : ℂ → ℂ} (hrev : D.reverse = D) (hdeg : D.natDegree = 2*d)
    (hg : g ^ 2 = ↑D) (hg0 : PowerSeries.constantCoeff g = 1)
    (hE : IsCompact E) (h0 : 0 ∉ E) (hF : DifferentiableOn ℂ F Eᶜ)
    (hsq : ∀ z ∈ Eᶜ, F z ^ 2 = aeval z D) :
    ∃ (r : ℝ) (a : ℤ → ℤ) (e : ℤ), 0 < r ∧ r ≤ r⁻¹ ∧
      (∀ z ∈ E, r < ‖z‖ ∧ ‖z‖ < r⁻¹) ∧
      (∀ k : ℤ, contourMoment F r r⁻¹ (fun z => z ^ k) = (a k : ℂ)) ∧
      (e = 1 ∨ e = -1) ∧ (∀ k : ℕ, 0 < k → a k = e * PowerSeries.coeff (k+d) g) := by
  have hD : D.coeff 0 = 1 := by
    have hc := congrArg (PowerSeries.constantCoeff (R := ℤ)) hg
    rw [map_pow, hg0, one_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe] at hc
    exact hc.symm
  have hf0 : F 0 ^ 2 = 1 := by
    rw [hsq 0 h0, aeval_def, eval₂_at_zero, hD, map_one]
  obtain ⟨b, hb, he⟩ : ∃ b : ℤ, (b = 1 ∨ b = -1) ∧ F 0 = (b : ℂ) := by
    rcases sq_eq_one_iff.mp hf0 with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  have hn : F 0 ≠ 0 := by intro h; simp [h] at hf0
  obtain ⟨r, hr, hr', hA, hN⟩ := contour_radius hE h0 hF hn
  obtain ⟨e, he', hsign⟩ := inversion_sign hrev hdeg hF hsq hr hA hN
  have hs : closedBall (0 : ℂ) r ⊆ Eᶜ := by
    intro z hz h
    exact (hA z h).1.not_ge (by simpa using hz)
  let c : ℤ → ℤ := fun k => if 0 < k then 0 else b * PowerSeries.coeff (-k).toNat g
  have hc : ∀ k : ℤ, circleCoeff F r k = (c k : ℂ) := by
    intro k
    unfold c
    split_ifs with hk
    · rw [circleCoeff_pos hr (hF.mono hs) hk, Int.cast_zero]
    · have h := integral_of_inner hr hs hg hg0 hE.isClosed h0 hF hsq hb he (-k).toNat
      rw [show -(((-k).toNat : ℕ) : ℤ) = k by omega] at h
      rw [h, Int.cast_mul]
  refine ⟨r, fun k => e * c (-(k+d)) - c k, e*b, hr, hr', hA, ?_, ?_, ?_⟩
  · intro k
    rw [contourMoment, sub_div]
    change circleCoeff F r⁻¹ k - circleCoeff F r k = _
    rw [integral_of_outer hr hsign, hc, hc, Int.cast_sub, Int.cast_mul]
  · rcases hb with rfl | rfl <;> rcases he' with rfl | rfl <;> norm_num
  · intro k hk
    simp only [c, if_neg (show ¬ 0 < -((k : ℤ) + d) by omega),
      if_pos (show 0 < (k : ℤ) by omega), neg_neg,
      show ((k : ℤ) + d).toNat = k + d by omega, sub_zero, mul_assoc]

open Filter

private theorem contract_on_open {E : Set ℂ} {p : ℂ[X]}
    (hE : IsCompact E) (h0 : 0 ∉ E) (hn : 0 < p.natDegree)
    (hp : ∀ z ∈ E, ‖p.eval (z + z⁻¹)‖ < 1) :
    ∃ (ρ : ℝ) (U : Set ℂ), 0 < ρ ∧ ρ < 1 ∧ IsOpen U ∧ E ⊆ U ∧
      ∀ z ∈ U, ‖p.eval (z + z⁻¹)‖ ≤ ρ ^ p.natDegree := by
  let f := fun z : ℂ => ‖p.eval (z + z⁻¹)‖
  have hc : ∀ z : ℂ, z ≠ 0 → ContinuousAt f z := by
    intro z hz
    exact (p.continuous.continuousAt.comp (continuousAt_id.add
      (continuousAt_id.inv₀ hz))).norm
  have he : ∀ z ∈ E, z ≠ 0 := by rintro _ hz rfl; exact h0 hz
  obtain ⟨t, ht, ht', hbound⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ z ∈ E, f z < t := by
    rcases E.eq_empty_or_nonempty with h | h
    · exact ⟨1/2, by norm_num, by norm_num, by simp [h]⟩
    obtain ⟨x, hx, hx'⟩ := hE.exists_isMaxOn h
      (show ContinuousOn f E from fun z hz => (hc z (he z hz)).continuousWithinAt)
    obtain ⟨t, hlt, ht⟩ := exists_between (hp x hx)
    exact ⟨t, (norm_nonneg _).trans_lt hlt, ht, fun _ hz => (hx' hz).trans_lt hlt⟩
  obtain ⟨ρ, hρ, hpow⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (fun x : ℝ => x ^ p.natDegree) _ from
      (continuous_id.pow _).continuousOn)
    (show t ∈ Icc ((fun x : ℝ => x ^ p.natDegree) 0) ((fun x : ℝ => x ^ p.natDegree) 1)
      by simp [zero_pow hn.ne', ht.le, ht'.le])
  change ρ ^ p.natDegree = t at hpow
  refine ⟨ρ, {z | z ≠ 0 ∧ f z < t}, ?_, ?_, ?_,
    fun z hz => ⟨he z hz, hbound z hz⟩, fun z hz => hz.2.le.trans_eq hpow.symm⟩
  · exact lt_of_le_of_ne hρ.1 (fun h => ht.ne (by rw [← hpow, ← h, zero_pow hn.ne']))
  · exact lt_of_le_of_ne hρ.2 (fun h => ht'.ne (by rw [← hpow, h, one_pow]))
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    exact Filter.inter_mem (show {w : ℂ | w ≠ 0} ∈ 𝓝 z from
      continuousAt_id.eventually_ne hz.1) ((hc z hz.1).eventually (Iio_mem_nhds hz.2))

theorem exists_contour_data {D : ℤ[X]} {d : ℕ} {g : PowerSeries ℤ} {E : Set ℂ}
    {F : ℂ → ℂ} {p : ℂ[X]} (hrev : D.reverse = D) (hdeg : D.natDegree = 2*d)
    (hg : g ^ 2 = ↑D) (hg0 : PowerSeries.constantCoeff g = 1)
    (hE : IsCompact E) (h0 : 0 ∉ E) (hF : DifferentiableOn ℂ F Eᶜ)
    (hsq : ∀ z ∈ Eᶜ, F z ^ 2 = aeval z D) (hn : 0 < p.natDegree)
    (hp : ∀ z ∈ E, ‖p.eval (z + z⁻¹)‖ < 1) :
    ∃ (L : (ℂ → ℂ) →ₗ[ℂ] ℂ) (a : ℤ → ℤ) (e : ℤ) (C ρ : ℝ) (K : Set ℂ),
      (∀ k : ℤ, L (fun z => z ^ k) = (a k : ℂ)) ∧ (e = 1 ∨ e = -1) ∧
      (∀ k : ℕ, 0 < k → a k = e * PowerSeries.coeff (k+d) g) ∧
      0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ IsCompact K ∧ (0 : ℂ) ∉ K ∧
      (∀ z ∈ K, ‖p.eval (z+z⁻¹)‖ ≤ ρ ^ p.natDegree) ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {(0:ℂ)}ᶜ → ∀ B : ℝ, 0 ≤ B →
        (∀ z ∈ K, ‖f z‖ ≤ B) → ‖L f‖ ≤ C * B := by
  obtain ⟨ρ, U, hρ, hρ', hU, hEU, hu⟩ := contract_on_open hE h0 hn hp
  obtain ⟨r, a, e, hr, hr', hA, ha, he, hk⟩ :=
    exists_integral_moments hrev hdeg hg hg0 hE h0 hF hsq
  obtain ⟨L, hL⟩ := exists_linear_contourMoment hr hr' hA hF
  obtain ⟨C, K, hK, hz, hKU, hc⟩ := contourMoment_bound hE.isClosed hU hEU hr hr' hA hF
  refine ⟨L, a, e, max C 0, ρ, K, ?_, he, hk, le_max_right _ _, hρ, hρ', hK, hz,
    fun z h => hu z (hKU h), ?_⟩
  · intro k
    exact (hL _ (fun z h => (differentiableAt_id.zpow (m := k)
      (Or.inl (show z ≠ 0 from h))).differentiableWithinAt)).trans (ha k)
  · intro f hf B hB hb
    rw [hL f hf]
    exact (hc f hf B hB hb).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)

end

end AnalyticTools

namespace AnalyticTools

open Polynomial
noncomputable section

theorem square_of_contour_data {D : ℤ[X]} {d : ℕ} {g : PowerSeries ℤ} {p : ℂ[X]}
    (hg : g ^ 2 = ↑D) (hp : p.Monic) (hd : 0 < p.natDegree)
    {L : (ℂ → ℂ) →ₗ[ℂ] ℂ} {a : ℤ → ℤ} {e : ℤ} {C ρ : ℝ} {K : Set ℂ}
    (ha : ∀ k : ℤ, L (fun z => z ^ k) = (a k : ℂ)) (he : e = 1 ∨ e = -1)
    (ht : ∀ k : ℕ, 0 < k → a k = e * PowerSeries.coeff (k+d) g)
    (hC : 0 ≤ C) (hρ : 0 < ρ) (hlt : ρ < 1) (hK : IsCompact K) (h0 : (0 : ℂ) ∉ K)
    (hb : ∀ z ∈ K, ‖p.eval (z+z⁻¹)‖ ≤ ρ ^ p.natDegree)
    (hL : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f {(0:ℂ)}ᶜ → ∀ B : ℝ, 0 ≤ B →
      (∀ z ∈ K, ‖f z‖ ≤ B) → ‖L f‖ ≤ C * B) : SqrtIsRational D := by
  have hI : DifferentiableOn ℂ (fun z : ℂ => z) {(0:ℂ)}ᶜ := differentiableOn_id
  have hJ : DifferentiableOn ℂ (fun z : ℂ => z + z⁻¹) {(0:ℂ)}ᶜ := hI.add (hI.inv (fun z hz => hz))
  have row (k : ℕ) : ∃ q : ℤ[X], q ≠ 0 ∧ ∀ n : ℕ,
      L (fun z => z ^ k * (z+z⁻¹) ^ n * aeval (z+z⁻¹) q) = 0 := by
    have H (n : ℕ) : ∃ b : ℤ, L (fun z => z ^ k * (z+z⁻¹) ^ n) = (b : ℂ) := by
      simpa only [zpow_natCast] using integral_joukowski_moment ha h0 hL k n
    choose b h using H
    obtain ⟨r, c, hc⟩ := recurrence_of_chebyshev hp hd (hI.pow k) hJ h hC hρ hlt hK h0 hb hL
    exact recurrence_annihilator (u := fun z => z ^ k) (v := fun z => z + z⁻¹) h hc
  obtain ⟨q, hq, h1⟩ := row 1
  obtain ⟨s, hs, h2⟩ := row 2
  obtain ⟨Q, hQ, h⟩ := poly_shift_annihilator (mul_ne_zero hq hs)
    (annihilator_mul (u := fun z => z ^ 1) (v := fun z => z + z⁻¹) h1 s)
    (by
      rw [mul_comm q s]
      exact annihilator_mul (u := fun z => z ^ 2) (v := fun z => z + z⁻¹) h2 q)
  refine square_of_moment_relation (e := e) (d := d) (by omega) hg ?_ hQ h
  intro k hk
  rw [← ht k hk]
  simpa only [zpow_natCast] using ha k

end
end AnalyticTools
