import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AnalyticTools.Capacity.Capacity

namespace AnalyticTools

open Polynomial Real
noncomputable section

def pairProduct {K : Set ℂ} {n : ℕ} (z : Fin n → K) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if i < j then ‖((z i : ℂ) - z j)‖ else 1

theorem pairProduct_cons {K : Set ℂ} {n : ℕ} (z : Fin n → K) (x : K) :
    pairProduct (Fin.cons x z) =
      (∏ j : Fin n, ‖(x : ℂ) - z j‖) * pairProduct z := by
  unfold pairProduct
  rw [Fin.prod_univ_succ]
  simp [Fin.prod_univ_succ]

theorem greedy_pairProduct {K : Set ℂ} (hK : K.Nonempty) {t : ℝ} (ht : 0 < t)
    (h : ∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
      ∃ x ∈ K, t ^ p.natDegree ≤ ‖p.eval x‖) (n : ℕ) :
    ∃ z : Fin n → K, t ^ ((n : ℝ) * (n - 1) / 2) ≤ pairProduct z := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [pairProduct]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨x, hx⟩ : ∃ x : K, t ^ n ≤ ∏ j : Fin n, ‖(x : ℂ) - z j‖ := by
      by_cases hn : n = 0
      · subst n
        exact ⟨hK.to_subtype.some, by simp⟩
      let p : ℂ[X] := ∏ j, (X - C (z j : ℂ))
      have hp : p.natDegree = n := by
        unfold p
        rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
        simp
      obtain ⟨x, hx, hpx⟩ := h p (monic_prod_X_sub_C _ _) (hp.symm ▸ Nat.pos_of_ne_zero hn)
      rw [hp] at hpx
      exact ⟨⟨x, hx⟩, by simpa [p, eval_prod, norm_prod] using hpx⟩
    refine ⟨Fin.cons x z, ?_⟩
    rw [pairProduct_cons, Nat.cast_succ, show ((n : ℝ) + 1) * (n + 1 - 1) / 2 =
      (n : ℝ) + n * (n - 1) / 2 by ring, Real.rpow_add ht, Real.rpow_natCast]
    exact mul_le_mul hx hz (by positivity) (le_trans (by positivity) hx)

def tdN (K : Set ℂ) (n : ℕ) : ℝ :=
  ⨆ z : Fin n → K, pairProduct z ^ ((2 : ℝ) / ((n : ℝ) * (n - 1)))

def tdCap (K : Set ℂ) : ℝ :=
  ⨅ n : {n : ℕ // 2 ≤ n}, tdN K n

theorem pairProduct_nonneg {K : Set ℂ} {n : ℕ} (z : Fin n → K) : 0 ≤ pairProduct z := by
  unfold pairProduct
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro j _
  split <;> positivity

theorem tdN_lower {K : Set ℂ} {D : ℝ} (hD : 1 ≤ D)
    (hb : ∀ x y : K, ‖(x : ℂ) - y‖ ≤ D) {n : ℕ} (hn : 2 ≤ n) (z : Fin n → K) :
    pairProduct z ^ ((2 : ℝ) / ((n : ℝ) * (n - 1))) ≤ tdN K n := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold tdN
  refine le_ciSup (f := fun w : Fin n → K => pairProduct w ^ ((2 : ℝ) / ((n : ℝ) * (n - 1)))) ?_ z
  refine ⟨((D ^ n) ^ n) ^ ((2 : ℝ) / ((n : ℝ) * (n - 1))), ?_⟩
  rintro _ ⟨w, rfl⟩
  have hsub : 0 ≤ (n : ℝ) - 1 := by linarith
  refine Real.rpow_le_rpow (pairProduct_nonneg w) ?_ (by positivity)
  have he : (D ^ n) ^ n = ∏ _i : Fin n, ∏ _j : Fin n, D := by simp
  rw [he]
  apply Finset.prod_le_prod₀
  · intro i _
    apply Finset.prod_nonneg
    intro j _
    split <;> positivity
  intro i _
  apply Finset.prod_le_prod₀
  · intro j _
    split <;> positivity
  intro j _
  split
  · exact hb _ _
  · exact hD

theorem capacityLE_of_tdCap_le_bounded {K : Set ℂ} {r D : ℝ} (hr : 0 ≤ r)
    (hD : 1 ≤ D) (hb : ∀ x y : K, ‖(x : ℂ) - y‖ ≤ D) (h : tdCap K ≤ r) :
    CapacityLE K r := by
  intro t ht
  by_cases hK : K.Nonempty
  · by_contra hbad
    push Not at hbad
    have ht' := hr.trans_lt ht
    apply (not_le_of_gt ht)
    refine le_trans ?_ h
    let : Nonempty {n : ℕ // 2 ≤ n} := ⟨⟨2, le_rfl⟩⟩
    apply le_ciInf
    rintro ⟨n, hn⟩
    obtain ⟨z, hz⟩ := greedy_pairProduct hK ht' hbad n
    refine le_trans ?_ (tdN_lower hD hb hn z)
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 0 < (n : ℝ) - 1 := by linarith
    have h2 : 0 < (n : ℝ) := by linarith
    calc
      t = t ^ (((n : ℝ) * (n - 1) / 2) * (2 / ((n : ℝ) * (n - 1)))) := by
        rw [show ((n : ℝ) * (n - 1) / 2) * (2 / ((n : ℝ) * (n - 1))) = 1 by
          field_simp, Real.rpow_one]
      _ ≤ _ := by
        rw [Real.rpow_mul ht'.le]
        exact Real.rpow_le_rpow (by positivity) hz (by positivity)
  · exact ⟨X, monic_X, by simp, fun z hz => (hK ⟨z, hz⟩).elim⟩

theorem capacityLE_of_tdCap_le {K : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x : K, ‖(x : ℂ)‖ = 1) (h : tdCap K ≤ r) : CapacityLE K r := by
  refine capacityLE_of_tdCap_le_bounded hr (D := 2) (by norm_num) ?_ h
  intro x y
  exact (norm_sub_le _ _).trans (by rw [hb x, hb y]; norm_num)

def pt (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

@[simp] theorem pt_norm (t : ℝ) : ‖pt t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem pt_add (t s : ℝ) : pt (t + s) = pt t * pt s := by
  simp [pt, add_mul, Complex.exp_add]

def arc (t ℓ : ℝ) : Set ℂ :=
  {z | ∃ u ∈ Set.Icc t (t + ℓ), z = Complex.exp (u * Complex.I)}

theorem arc_norm {t ℓ : ℝ} {z : ℂ} (hz : z ∈ arc t ℓ) : ‖z‖ = 1 := by
  obtain ⟨u, _, rfl⟩ := hz
  exact Complex.norm_exp_ofReal_mul_I u

def HalisteStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ t ℓ : Fin n → ℝ, (∀ k, 0 ≤ ℓ k) → ∑ k, ℓ k ≤ 2 * π →
    Pairwise (fun i j => Disjoint (arc (t i) (ℓ i)) (arc (t j) (ℓ j))) →
    tdCap (⋃ k, arc (t k) (ℓ k)) ≤ Real.sin ((∑ k, ℓ k) / 4) ^ ((1 : ℝ) / n)

theorem haliste_capacity (h : HalisteStatement) {J : ℕ} (hJ : 1 ≤ J) (t ℓ : Fin J → ℝ)
    (hl : ∀ i, 0 ≤ ℓ i)
    (hd : Pairwise (fun i j => Disjoint (arc (t i) (ℓ i)) (arc (t j) (ℓ j))))
    {a : ℝ} (ha : 0 ≤ a) (hs : ∑ i, ℓ i = 2 * π * (1 - a)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ^ J = Real.cos (π * a / 2) ∧ CapacityLE (⋃ k, arc (t k) (ℓ k)) r := by
  have hL : ∑ i, ℓ i ≤ 2 * π := by rw [hs]; nlinarith [Real.pi_pos]
  have h0 : 0 ≤ ∑ i, ℓ i := Finset.sum_nonneg fun i _ => hl i
  have hp : 0 ≤ Real.sin ((∑ i, ℓ i) / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  refine ⟨_, Real.rpow_nonneg hp ((1 : ℝ) / J), ?_, capacityLE_of_tdCap_le
    (by positivity) ?_ (h J hJ t ℓ hl hL hd)⟩
  · have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
    rw [← Real.rpow_mul_natCast hp, div_mul_cancel₀ _ hJ', Real.rpow_one, hs,
      show 2 * π * (1 - a) / 4 = π / 2 - π * a / 2 by ring, Real.sin_pi_div_two_sub]
  · intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp x.property
    exact arc_norm hi

open scoped ComplexConjugate

def diskKernel (z w : ℂ) : ℝ := -Real.log ‖1 - z * conj w‖

theorem diskKernel_symm (z w : ℂ) : diskKernel z w = diskKernel w z := by
  unfold diskKernel
  rw [← Complex.norm_conj (1 - z * conj w), map_sub, map_one, map_mul, starRingEnd_self_apply,
    mul_comm]

theorem diskKernel_hasSum {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => ((z ^ n * conj (w ^ n)) / n).re) (diskKernel z w) := by
  have h : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw.le).trans_lt hz
  simpa only [mul_pow, map_pow, Complex.neg_re, Complex.log_re, diskKernel] using
    Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log h)

theorem diskKernel_psd {ι : Type*} [Fintype ι] (z : ι → ℂ) (c : ι → ℝ)
    (hz : ∀ i, ‖z i‖ < 1) :
    0 ≤ ∑ i, ∑ j, c i * c j * diskKernel (z i) (z j) := by
  have h : HasSum (fun n : ℕ => ∑ i, ∑ j, c i * c j *
        ((z i ^ n * conj (z j ^ n)) / n).re)
      (∑ i, ∑ j, c i * c j * diskKernel (z i) (z j)) :=
    hasSum_sum fun i _ => hasSum_sum fun j _ =>
      (diskKernel_hasSum (hz i) (hz j)).mul_left _
  apply h.nonneg
  intro n
  let s := ∑ i, (c i : ℂ) * z i ^ n
  have hs : 0 ≤ (s * conj s / n).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.ofReal_re]
    positivity
  convert hs using 1
  unfold s
  rw [map_sum, Finset.sum_mul, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_ofReal, ← Complex.re_ofReal_mul, Complex.ofReal_mul]
  congr 1
  ring

theorem diskKernel_image_le {ι : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (B : ℂ → ℂ) (z : ι → ℂ) (u : ι → Fin n → ℂ) (v : Fin n → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) (hu : ∀ i k, ‖u i k‖ < 1) (hv : ∀ k, ‖v k‖ < 1)
    (hBu : ∀ i k, B (u i k) = B (z i)) (hBv : ∀ k, B (v k) = 0)
    (hf : ∀ i w, ‖w‖ < 1 →
      (∑ k, diskKernel w (u i k)) - (∑ k, diskKernel w (v k)) =
        diskKernel (B w) (B (z i))) :
    (∑ i, ∑ j, diskKernel (B (z i)) (B (z j))) ≤
      n * ∑ i, ∑ j, diskKernel (z i) (z j) := by
  let p : ι ⊕ (ι × Fin n) ⊕ (ι × Fin n) → ℂ :=
    Sum.elim z (Sum.elim (fun x => u x.1 x.2) (fun x => v x.2))
  let c : ι ⊕ (ι × Fin n) ⊕ (ι × Fin n) → ℝ :=
    Sum.elim (fun _ => n) (Sum.elim (fun _ => -1) (fun _ => 1))
  have hp : ∀ i, ‖p i‖ < 1 := by
    rintro (i | ⟨i, k⟩ | ⟨i, k⟩)
    · exact hz i
    · exact hu i k
    · exact hv k
  let V (w : ℂ) := ∑ j, c j * diskKernel w (p j)
  have he : ∀ w, ‖w‖ < 1 →
      V w = n * (∑ j, diskKernel w (z j)) - ∑ j, diskKernel (B w) (B (z j)) := by
    intro w hw
    simp only [V, p, c, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
      Sum.elim_inr, neg_one_mul, one_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← hf _ w hw, Finset.sum_sub_distrib]
    ring
  have zero (i : ι) : (∑ k, V (u i k)) - (∑ k, V (v k)) = 0 := by
    simp_rw [fun k => he (u i k) (hu i k), fun k => he (v k) (hv k), hBu, hBv]
    have h0 (a : ℂ) : diskKernel 0 a = 0 := by simp [diskKernel]
    simp only [h0, Finset.sum_const_zero, sub_zero, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_comm (f := fun k j => diskKernel (u i k) (z j)),
        Finset.sum_comm (f := fun k j => diskKernel (v k) (z j))]
    have hsum : (∑ j, ∑ k, diskKernel (u i k) (z j)) -
        (∑ j, ∑ k, diskKernel (v k) (z j)) = ∑ j, diskKernel (B (z i)) (B (z j)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simpa only [diskKernel_symm (z j), diskKernel_symm (B (z j))] using hf i (z j) (hz j)
    rw [← hsum]
    ring
  have hpos : 0 ≤ ∑ i, c i * V (p i) := by
    simpa only [V, Finset.mul_sum, mul_assoc] using diskKernel_psd p c hp
  have hzsum : (∑ i, ((∑ k, V (u i k)) - ∑ k, V (v k))) = ∑ _i : ι, (0 : ℝ) :=
    Finset.sum_congr rfl fun i _ => zero i
  rw [Finset.sum_sub_distrib, Finset.sum_const_zero] at hzsum
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, c, p, Sum.elim_inl, Sum.elim_inr,
    neg_one_mul, one_mul, Finset.sum_neg_distrib, ← Finset.mul_sum] at hpos
  rw [sub_eq_zero.mp hzsum, neg_add_cancel, add_zero] at hpos
  simp_rw [fun i => he (z i) (hz i)] at hpos
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hpos
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos (by positivity : 0 < (n : ℝ)))

open Polynomial

theorem monic_complex_eval_factor {p : ℂ[X]} (hp : p.Monic) {n : ℕ} (hn : p.natDegree = n) :
    ∃ a : Fin n → ℂ, ∀ z : ℂ, p.eval z = ∏ i, (z - a i) := by
  have hs : p.Splits := IsAlgClosed.splits _
  have hlen : p.roots.toList.length = n := by
    rw [Multiset.length_toList, hs.natDegree_eq_card_roots.symm, hn]
  rw [← hlen]
  exact ⟨fun i => p.roots.toList[i.1], fun z => by
    rw [hs.eval_eq_prod_roots_of_monic hp, Fin.prod_univ_fun_getElem _ (z - ·)]
    simp⟩

structure DiskQuotient (n : ℕ) where
  N : ℂ[X]
  D : ℂ[X]
  monic : N.Monic
  at_zero : N.eval 0 = 0
  degree : N.natDegree = n
  lower : D.natDegree < n
  inside : ∀ z : ℂ, ‖z‖ < 1 → ‖N.eval z‖ < ‖D.eval z‖
  outside : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖D.eval z‖ ≤ ‖N.eval z‖ ∧ N.eval z ≠ 0
  reflect : ∀ z : ℂ, z ≠ 0 → z ^ n * conj (N.eval (conj z)⁻¹) = D.eval z

namespace DiskQuotient
variable {n : ℕ} (Q : DiskQuotient n)

def map (z : ℂ) : ℂ := Q.N.eval z / Q.D.eval z

theorem dne {z : ℂ} (hz : ‖z‖ < 1) : Q.D.eval z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (Q.inside z hz))

theorem maps {z : ℂ} (hz : ‖z‖ < 1) : ‖Q.map z‖ < 1 := by
  rw [map, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr (Q.dne hz))).mpr (Q.inside z hz)

theorem reflect' {z : ℂ} (hz : z ≠ 0) : z ^ n * conj (Q.D.eval (conj z)⁻¹) = Q.N.eval z := by
  rw [← Q.reflect _ (by simpa using hz), map_mul, map_pow, map_inv₀, starRingEnd_self_apply,
    starRingEnd_self_apply, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul, inv_inv]

theorem fiber {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ < 1) ∧ (∀ i, Q.map (a i) = w) ∧
      ∀ z : ℂ, Q.N.eval z - w * Q.D.eval z = ∏ i, (z - a i) := by
  have hd : (C w * Q.D).natDegree < Q.N.natDegree :=
    (natDegree_C_mul_le _ _).trans_lt (Q.lower.trans_eq Q.degree.symm)
  obtain ⟨a, ha⟩ := monic_complex_eval_factor
    (Q.monic.sub_of_left (degree_lt_degree hd))
    ((natDegree_sub_eq_left_of_natDegree_lt hd).trans Q.degree)
  simp only [eval_sub, eval_mul, eval_C] at ha
  have he (i : Fin n) : Q.N.eval (a i) = w * Q.D.eval (a i) := by
    apply sub_eq_zero.mp
    rw [ha]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hi (i : Fin n) : ‖a i‖ < 1 := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := Q.outside (a i) h
    have hh' : ‖w‖ * ‖Q.D.eval (a i)‖ < ‖Q.N.eval (a i)‖ :=
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg w)).trans_lt
        (mul_lt_of_lt_one_left (norm_pos_iff.mpr h₂) hw)
    exact hh'.ne (by rw [← norm_mul, ← he])
  exact ⟨a, hi, fun i => (div_eq_iff (Q.dne (hi i))).mpr (he i), ha⟩

theorem reflected_fiber {w z : ℂ} {a : Fin n → ℂ}
    (he : ∀ x : ℂ, Q.N.eval x - w * Q.D.eval x = ∏ i, (x - a i)) (hz : z ≠ 0) :
    (∏ i, (1 - z * conj (a i))) = Q.D.eval z - conj w * Q.N.eval z := by
  have h := congrArg (fun x : ℂ => z ^ n * conj x) (he (conj z)⁻¹)

  rw [map_sub, map_mul, mul_sub, Q.reflect _ hz, mul_left_comm (z ^ n), Q.reflect' hz,
    map_prod] at h
  rw [h, show z ^ n = ∏ _i : Fin n, z by simp, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_sub, map_inv₀, starRingEnd_self_apply, mul_sub, mul_inv_cancel₀ hz]

theorem sum_kernel {w z : ℂ} {a : Fin n → ℂ} (ha : ∀ i, ‖a i‖ < 1)
    (he : ∀ x : ℂ, Q.N.eval x - w * Q.D.eval x = ∏ i, (x - a i))
    (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    (∑ k, diskKernel z (a k)) = -Real.log ‖Q.D.eval z - conj w * Q.N.eval z‖ := by
  have hne (k : Fin n) : 1 - z * conj (a k) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh : ‖z * conj (a k)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha k).le).trans_lt hz
    rw [← h, norm_one] at hh
    exact lt_irrefl _ hh
  unfold diskKernel
  rw [← Q.reflected_fiber he hz0, norm_prod, Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hne i)),
    Finset.sum_neg_distrib]

theorem energy_le {ι : Type*} [Fintype ι] (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    (∑ i, ∑ j, diskKernel (Q.map (z i)) (Q.map (z j))) ≤
      n * ∑ i, ∑ j, diskKernel (z i) (z j) := by
  obtain ⟨v, hv, hBv, hev⟩ := Q.fiber (w := 0) (by simp)
  choose u hu hBu heu using fun i => Q.fiber (Q.maps (hz i))
  refine diskKernel_image_le (Nat.zero_le _ |>.trans_lt Q.lower) Q.map z u v hz hu hv hBu hBv ?_
  intro i x hx
  by_cases hx0 : x = 0
  · simp [hx0, map, Q.at_zero, diskKernel]
  rw [Q.sum_kernel (hu i) (heu i) hx hx0, Q.sum_kernel hv hev hx hx0,
    map_zero, zero_mul, sub_zero]
  have hne : 1 - Q.map x * conj (Q.map (z i)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hlt : ‖Q.map x * conj (Q.map (z i))‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Q.maps (hz i)).le).trans_lt (Q.maps hx)
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have he : Q.D.eval x - conj (Q.map (z i)) * Q.N.eval x =
      Q.D.eval x * (1 - Q.map x * conj (Q.map (z i))) := by
    rw [show Q.map x = Q.N.eval x / Q.D.eval x from rfl]
    have := Q.dne hx
    field_simp
  rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (Q.dne hx)) (norm_ne_zero_iff.mpr hne)]
  unfold diskKernel
  ring

end DiskQuotient

open Filter Real
open scoped ComplexConjugate BigOperators Topology

def pairSum {ι : Type*} {k : ℕ} (H : ι → ι → ℝ) (x : Fin k → ι) : ℝ :=
  ∑ i, ∑ j, if i < j then H (x i) (x j) else 0

theorem pairSum_cons {ι : Type*} {k : ℕ} (H : ι → ι → ℝ) (x : Fin k → ι) (a : ι) :
    pairSum H (Fin.cons a x) = (∑ j, H a (x j)) + pairSum H x := by
  unfold pairSum
  rw [Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ]

theorem sample_pairSum {ι : Type*} [Fintype ι] [Nonempty ι] (H : ι → ι → ℝ) (k : ℕ)
    (V : ι → ℝ) :
    ∃ x : Fin k → ι, pairSum H x + (∑ i, V (x i)) ≤
      k * (𝔼 i, V i) + (k : ℝ) * (k - 1) / 2 * (𝔼 i, 𝔼 j, H i j) := by
  induction k generalizing V with
  | zero => exact ⟨Fin.elim0, by simp [pairSum]⟩
  | succ k ih =>
    obtain ⟨a, _, ha⟩ := Finset.exists_le_of_expect_le (f := fun i =>
      V i + (k : ℝ) * (𝔼 j, H i j)) Finset.univ_nonempty le_rfl
    obtain ⟨x, hx⟩ := ih (fun i => V i + H a i)
    rw [Finset.expect_add_distrib, ← Finset.mul_expect] at ha
    rw [Finset.expect_add_distrib, Finset.sum_add_distrib] at hx
    refine ⟨Fin.cons a x, ?_⟩
    rw [pairSum_cons, Fin.sum_univ_succ, Nat.cast_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    linarith

theorem kernel_product_log {k : ℕ} (x : Fin k → ℂ) (hx : ∀ i, ‖x i‖ < 1) :
    Real.log (∏ i, ∏ j, if i < j then ‖1 - x i * conj (x j)‖ else 1) =
      -pairSum diskKernel x := by
  have hn (i j : Fin k) : (if i < j then ‖1 - x i * conj (x j)‖ else 1) ≠ 0 := by
    split
    · apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro h
      have hh : ‖x i * conj (x j)‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hx j).le).trans_lt (hx i)
      rw [← h, norm_one] at hh
      exact lt_irrefl _ hh
    · exact one_ne_zero
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hn i j)]
  unfold pairSum
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_prod (fun j _ => hn i j), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [diskKernel]

theorem diskKernel_radial_le {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hne : 0 < ‖z - w‖) {ρ : ℝ} (hρ : 0 < ρ) :
    diskKernel (ρ * z) (ρ * w) ≤ -Real.log ρ - Real.log ‖z - w‖ := by
  let u := (ρ : ℂ) * z
  let v := (ρ : ℂ) * w
  have he : ‖u - v‖ = ρ * ‖z - w‖ := by
    unfold u v
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hu : ‖u‖ = ρ := by simp [u, hz, abs_of_pos hρ]
  have hv : ‖v‖ = ρ := by simp [v, hw, abs_of_pos hρ]
  have hsq : ‖u - v‖ ^ 2 ≤ ‖1 - u * conj v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_sub, one_mul, Complex.conj_re]
    simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_conj, norm_one, hu, hv]
    nlinarith [sq_nonneg (1 - ρ ^ 2)]
  have hh : ρ * ‖z - w‖ ≤ ‖1 - u * conj v‖ := he ▸ le_of_sq_le_sq hsq (norm_nonneg _)
  have hl := Real.log_le_log (mul_pos hρ hne) hh
  rw [Real.log_mul hρ.ne' hne.ne'] at hl
  change -Real.log ‖1 - u * conj v‖ ≤ _
  linarith

theorem radial_pairSum {K : Set ℂ} (hb : ∀ x : K, ‖(x : ℂ)‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    {k : ℕ} (x : Fin k → K) (hx : 0 < pairProduct x) :
    pairSum diskKernel (fun i => (ρ : ℂ) * (x i : ℂ)) ≤
      -(k : ℝ) * (k - 1) / 2 * Real.log ρ - Real.log (pairProduct x) := by
  induction k with
  | zero => simp [pairProduct, pairSum]
  | succ k ih =>
    let a := x 0
    let y := fun i : Fin k => x i.succ
    have e : x = Fin.cons a y := by ext i; cases i using Fin.cases <;> simp [a, y]
    have ep : pairProduct x = (∏ j, ‖(a : ℂ) - y j‖) * pairProduct y := by
      exact (congrArg pairProduct e).trans (pairProduct_cons y a)
    rw [ep] at hx ⊢
    have hp := pos_of_mul_pos_left hx (pairProduct_nonneg y)
    have hq := pos_of_mul_pos_right hx hp.le
    have hi (j : Fin k) : 0 < ‖(a : ℂ) - y j‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm (Finset.prod_ne_zero_iff.mp hp.ne' _ (Finset.mem_univ j)))
    have hh := Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => diskKernel_radial_le (hb a) (hb (y j)) (hi j) hρ)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hh
    have he : (fun i => (ρ : ℂ) * (x i : ℂ)) =
        Fin.cons ((ρ : ℂ) * (a : ℂ)) (fun j => (ρ : ℂ) * (y j : ℂ)) := by
      funext i
      cases i using Fin.cases <;> simp [a, y]
    rw [he, pairSum_cons, Real.log_mul hp.ne' hq.ne', Real.log_prod (fun j _ => (hi j).ne'),
      Nat.cast_succ]
    linarith [ih y hq]

theorem kernel_energy_eq {k : ℕ} (x : Fin k → ℂ) :
    (∑ i, ∑ j, diskKernel (x i) (x j)) =
      2 * pairSum diskKernel x + ∑ i, diskKernel (x i) (x i) := by
  induction k with
  | zero => simp [pairSum]
  | succ k ih =>
    let y := fun i : Fin k => x i.succ
    have e : x = Fin.cons (x 0) y := by funext i; cases i using Fin.cases <;> simp [y]
    rw [e, pairSum_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
      ih y, diskKernel_symm _ (x 0)]
    ring

theorem upper_energy {K : Set ℂ} (hb : ∀ x : K, ‖(x : ℂ)‖ = 1) {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 0 < t) {k : ℕ} (x : Fin k → K)
    (hx : t ^ ((k : ℝ) * (k - 1) / 2) ≤ pairProduct x) :
    (∑ i, ∑ j, diskKernel (ρ * (x i : ℂ)) (ρ * (x j : ℂ))) ≤
      -(k : ℝ) * (k - 1) * Real.log (ρ * t) + k * (-Real.log ‖(1 : ℂ) - (ρ : ℂ) ^ 2‖) := by
  have hd (i : Fin k) : diskKernel (ρ * (x i : ℂ)) (ρ * (x i : ℂ)) =
      -Real.log ‖(1 : ℂ) - (ρ : ℂ) ^ 2‖ := by
    unfold diskKernel
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, Complex.mul_conj', hb, Complex.ofReal_one,
      one_pow, mul_one, sq]
  have h := radial_pairSum hb hρ x ((Real.rpow_pos_of_pos ht _).trans_le hx)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos ht _) hx
  rw [Real.log_rpow ht] at hl
  rw [kernel_energy_eq (fun i => (ρ : ℂ) * (x i : ℂ)), Real.log_mul hρ.ne' ht.ne']
  simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

def kernelProduct {k : ℕ} (x : Fin k → ℂ) : ℝ :=
  ∏ i, ∏ j, if i < j then ‖1 - x i * conj (x j)‖ else 1

theorem kernelProduct_pos {k : ℕ} (x : Fin k → ℂ) (hx : ∀ i, ‖x i‖ < 1) :
    0 < kernelProduct x := by
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j _
  split
  · apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro h
    have hh : ‖x i * conj (x j)‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hx j).le).trans_lt (hx i)
    rw [← h, norm_one] at hh
    exact lt_irrefl _ hh
  · exact one_pos

theorem lower_energy {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) {b : ℝ} (hb : 0 < b)
    (x : Fin m → ℂ) (hx : ∀ i, ‖x i‖ < 1)
    (h : ∀ f : Fin k → Fin m, kernelProduct (x ∘ f) < b ^ ((k : ℝ) * (k - 1) / 2)) :
    -(m : ℝ) ^ 2 * Real.log b < ∑ i, ∑ j, diskKernel (x i) (x j) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨f, hf⟩ := sample_pairSum (fun i j => diskKernel (x i) (x j)) k (fun _ => 0)
  have hl := Real.log_lt_log (kernelProduct_pos (x ∘ f) (fun i => hx _)) (h f)
  unfold kernelProduct at hl
  rw [kernel_product_log (x ∘ f) (fun i => hx (f i)), Real.log_rpow hb] at hl
  simp only [Finset.sum_const_zero, Finset.expect_const_zero, mul_zero, add_zero, zero_add] at hf
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) * (k - 1) / 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hs : -Real.log b < 𝔼 i, 𝔼 j, diskKernel (x i) (x j) := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    change -pairSum (fun i j => diskKernel (x i) (x j)) f < _ at hl
    linarith
  simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← Finset.sum_div] at hs
  rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hs
  linarith

namespace DiskQuotient
variable {n : ℕ} (Q : DiskQuotient n)

theorem eventually_kernelProduct_lt {K L : Set ℂ} (hc : IsCompact K)
    (hu : ∀ x : L, ‖(x : ℂ)‖ = 1)
    (hd : ∀ z ∈ K, Q.D.eval z ≠ 0) (hmap : ∀ z ∈ K, Q.map z ∈ L)
    {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (_hb : 0 < b) (ht : tdN L k < b) :
    ∀ᶠ ρ : ℝ in 𝓝 1, ∀ x : Fin k → K,
      kernelProduct (fun i => Q.map (ρ * (x i : ℂ))) < b ^ ((k : ℝ) * (k - 1) / 2) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  suffices hh : ∀ᶠ ρ : ℝ in 𝓝 1, ∀ x ∈ (Set.univ : Set (Fin k → K)),
      kernelProduct (fun i => Q.map (ρ * (x i : ℂ))) < b ^ ((k : ℝ) * (k - 1) / 2) by
    simpa using hh
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  let f (z : ℝ × (Fin k → K)) (i : Fin k) := Q.map (z.1 * (z.2 i : ℂ))
  have hf (i : Fin k) : ContinuousAt (fun z => f z i) (1, x) := by
    unfold f map
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · simpa using hd _ (x i).property
  have hh : ContinuousAt (fun z => kernelProduct (f z)) (1, x) := by
    unfold kernelProduct
    unfold ContinuousAt
    refine tendsto_finsetProd _ fun i _ => ?_
    refine tendsto_finsetProd _ fun j _ => ?_
    by_cases h : i < j
    · simp only [ite_eq_left h]
      exact (tendsto_const_nhds.sub ((hf i).mul ((hf j).star))).norm
    · simp only [ite_eq_right h]
      exact tendsto_const_nhds
  apply hh.eventually (gt_mem_nhds _)
  let y (i : Fin k) : L := ⟨Q.map (x i), hmap _ (x i).property⟩
  have e : kernelProduct (f (1, x)) = pairProduct y := by
    unfold kernelProduct pairProduct
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    split
    · simp only [f, Complex.ofReal_one, one_mul]
      change ‖1 - (y i : ℂ) * conj (y j : ℂ)‖ = ‖(y i : ℂ) - y j‖
      rw [← mul_one ‖1 - _‖, ← hu (y j), ← norm_mul, sub_mul, one_mul,
        mul_assoc, Complex.conj_mul', hu, Complex.ofReal_one, one_pow, mul_one, norm_sub_rev]
    · rfl
  change kernelProduct (f (1, x)) < _
  rw [e]
  have hx := (tdN_lower (D := 2) (by norm_num) (fun u v : L =>
    (norm_sub_le _ _).trans (by rw [hu u, hu v]; norm_num)) hk y).trans_lt ht
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hk2 : 0 < (k : ℝ) := by linarith
  have hpow := Real.rpow_lt_rpow (by exact Real.rpow_nonneg (pairProduct_nonneg y) _)
    hx (show 0 < (k : ℝ) * (k - 1) / 2 by positivity)
  rw [← Real.rpow_mul (pairProduct_nonneg y), show (2 : ℝ) / (k * (k - 1)) *
    (k * (k - 1) / 2) = 1 by field_simp, Real.rpow_one] at hpow
  exact hpow

end DiskQuotient

theorem DiskQuotient.capacityLE {n : ℕ} (Q : DiskQuotient n)
    {K L : Set ℂ} (hc : IsCompact K) (hK : ∀ x : K, ‖(x : ℂ)‖ = 1)
    (hu : ∀ x : L, ‖(x : ℂ)‖ = 1)
    (hd : ∀ z ∈ K, Q.D.eval z ≠ 0) (hmap : ∀ z ∈ K, Q.map z ∈ L)
    {r : ℝ} (hr : 0 ≤ r) (ht : tdCap L ≤ r ^ n) : CapacityLE K r := by
  intro t ht'
  by_cases hne : K.Nonempty
  swap
  · exact ⟨Polynomial.X, Polynomial.monic_X, by simp, fun z hz => (hne ⟨z, hz⟩).elim⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨b, hb, hbt⟩ := exists_between ht'
  have hb0 := hr.trans_lt hb
  have ht0 := hb0.trans hbt
  have hn := (Nat.zero_le _).trans_lt Q.lower
  have hnn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : tdCap L < b ^ n := ht.trans_lt (pow_lt_pow_left₀ hb hr hn.ne')
  let : Nonempty {k : ℕ // 2 ≤ k} := ⟨⟨2, le_rfl⟩⟩
  obtain ⟨⟨k, hk⟩, hkt⟩ := exists_lt_of_ciInf_lt hh
  have hev := Q.eventually_kernelProduct_lt hc hu hd hmap hk (pow_pos hb0 n) hkt
  have hev' : ∀ᶠ ρ : ℝ in 𝓝[<] 1, b / t < ρ ∧ ρ < 1 ∧ ∀ x : Fin k → K,
      kernelProduct (fun i => Q.map (ρ * (x i : ℂ))) <
        (b ^ n) ^ ((k : ℝ) * (k - 1) / 2) :=
    ((lt_mem_nhds ((div_lt_one ht0).mpr hbt)).filter_mono nhdsWithin_le_nhds).and
      ((show ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ < 1 from self_mem_nhdsWithin).and (hev.filter_mono nhdsWithin_le_nhds))
  obtain ⟨ρ, hρb, hρ1, hρx⟩ := hev'.exists
  have hρ := (div_pos hb0 ht0).trans hρb
  have hgap := Real.log_lt_log hb0 ((div_lt_iff₀ ht0).mp hρb)
  let A := Real.log (ρ * t)
  let C := -Real.log ‖(1 : ℂ) - (ρ : ℂ) ^ 2‖
  have ha : 0 < A - Real.log b := sub_pos.mpr hgap
  obtain ⟨j, hj⟩ := exists_nat_gt ((A + C) / (A - Real.log b))
  let m := j + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm' : 0 < (m : ℝ) := by positivity
  have hlarge : A + C < (m : ℝ) * (A - Real.log b) :=
    (div_lt_iff₀ ha).mp (hj.trans (by unfold m; push_cast; linarith))
  obtain ⟨x, hx⟩ := greedy_pairProduct hne ht0 hbad m
  let z (i : Fin m) : ℂ := ρ * (x i : ℂ)
  have hz (i : Fin m) : ‖z i‖ < 1 := by simpa [z, hK, abs_of_pos hρ] using hρ1
  have hlow := lower_energy hm hk (pow_pos hb0 n) (Q.map ∘ z)
    (fun i => Q.maps (hz i)) (fun f => hρx (x ∘ f))
  rw [Real.log_pow] at hlow
  have hup := (hlow.trans_le (Q.energy_le z hz)).trans_le
    (mul_le_mul_of_nonneg_left (upper_energy hK hρ ht0 x hx) hnn.le)
  change -(m : ℝ) ^ 2 * (n * Real.log b) <
    n * (-(m : ℝ) * (m - 1) * A + m * C) at hup
  linarith [mul_lt_mul_of_pos_left hlarge (mul_pos hnn hm')]

variable {n : ℕ}

def endpointPoly (t : Fin n → ℝ) : ℂ[X] :=
  ∏ i, (X - C (Complex.exp (t i * Complex.I)))

def endpointRatio (t l : Fin n → ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((∑ i, l i) / 2 : ℝ) * Complex.I) * (endpointPoly t).eval z /
    (endpointPoly (t + l)).eval z

namespace Endpoint

variable {n : ℕ}

theorem deg (t : Fin n → ℝ) : (endpointPoly t).IsMonicOfDegree n :=
  ⟨by simp [endpointPoly], monic_prod_X_sub_C _ _⟩

theorem unit (t : Fin n → ℝ) : ‖(endpointPoly t).eval 0‖ = 1 := by
  simp [endpointPoly, eval_prod, norm_prod, Complex.norm_exp_ofReal_mul_I]

theorem shift (t l : Fin n → ℝ) :
    (endpointPoly (t + l)).eval 0 =
      Complex.exp (((∑ i, l i) / 2 : ℝ) * Complex.I) ^ 2 * (endpointPoly t).eval 0 := by
  rw [sq, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp only [endpointPoly, eval_prod, eval_sub, eval_C, eval_X, Pi.add_apply,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by ring

theorem reflect (t : Fin n → ℝ) {z : ℂ} (hz : z ≠ 0) :
    z ^ n * conj ((endpointPoly t).eval (conj z)⁻¹) =
      conj ((endpointPoly t).eval 0) * (endpointPoly t).eval z := by
  have he : z ^ n = ∏ _i : Fin n, z := by simp
  simp only [he, endpointPoly, eval_prod, map_prod, eval_sub, eval_C, eval_X, map_sub,
    map_inv₀, starRingEnd_self_apply, map_zero]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let a := Complex.exp (t i * Complex.I)
  have hu : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  change z * (z⁻¹ - conj a) = (0 - conj a) * (z - a)
  rw [mul_sub, mul_inv_cancel₀ hz]
  linear_combination -hu

theorem phase_sq_ne {w : ℂ} (hw : 0 < w.im) : w ^ 2 ≠ 1 := by
  intro he
  rcases sq_eq_one_iff.mp he with h | h <;> simp [h] at hw

theorem norm_diff {w : ℂ} (hw : ‖w‖ = 1) (r : ℂ) :
    ‖w - r‖ ^ 2 - ‖1 - w * r‖ ^ 2 = -4 * w.im * r.im := by
  have hu : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw, one_pow]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    map_mul, hu, Complex.normSq_one, one_mul, one_mul, Complex.conj_re,
    Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem ratio_re {w r : ℂ} (hw : ‖w‖ = 1) (hi : 0 < w.im)
    (hr : r.im = 0) (hn : r.re ≤ 0) :
    w.re ≤ ((1 - w * r) / (w - r)).re := by
  have hu : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have hne : w - r ≠ 0 := sub_ne_zero.mpr fun h => by rw [h, hr] at hi; exact hi.false
  rw [Complex.div_re, ← add_div, le_div_iff₀ (Complex.normSq_pos.mpr hne)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, hr]
  have hp := mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg w.im)
  linear_combination (w.re - r.re) * hu + 2 * hp

end Endpoint

open Polynomial Finset
open scoped Real

private theorem pt_sub (x y : ℝ) :
    pt x - pt y = pt ((x + y) / 2) * (2 * Complex.I) * Real.sin ((x - y) / 2) := by
  let u := (x - y) / 2
  have he : pt u - pt (-u) = 2 * Complex.I * Real.sin u := by
    simp only [pt, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  calc
    _ = pt ((x + y) / 2) * (pt u - pt (-u)) := by
      rw [mul_sub, ← pt_add, ← pt_add, show (x + y) / 2 + u = x by unfold u; ring,
        show (x + y) / 2 + -u = y by unfold u; ring]
    _ = _ := by rw [he, ← mul_assoc]

def arcRatio (z : ℂ) (t l : ℝ) : ℂ := pt (l / 2) * (z - pt t) / (z - pt (t + l))

private theorem ratio_eq (t l u : ℝ) :
    arcRatio (pt u) t l = ((Real.sin ((u - t) / 2) / Real.sin ((u - (t + l)) / 2) : ℝ) : ℂ) := by
  rw [arcRatio, pt_sub, pt_sub, ← mul_assoc, ← mul_assoc, ← pt_add,
    show l / 2 + (u + t) / 2 = (u + (t + l)) / 2 by ring, Complex.ofReal_div]
  exact mul_div_mul_left _ _ (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private theorem ratio_outside {t l u : ℝ} (hl : 0 < l) (hz : pt u ∉ arc t l) :
    ∃ a : ℝ, arcRatio (pt u) t l = a ∧ 0 ≤ a := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2 * π) u t
  let v := u - k • (2 * π)
  have he : pt v = pt u := by
    unfold pt v
    rw [zsmul_eq_mul]
    push_cast
    rw [sub_mul, Complex.exp_sub, mul_assoc (k : ℂ), Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hv : t + l < v := by
    by_contra! h
    exact hz ⟨v, ⟨hk.1, h⟩, he.symm⟩
  have hvt : v < t + 2 * π := hk.2
  rw [← he, ratio_eq]
  exact ⟨_, rfl, div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩

theorem endpointRatio_prod {n : ℕ} (t l : Fin n → ℝ) (z : ℂ) :
    endpointRatio t l z =
      ∏ i, (Complex.exp (((l i / 2 : ℝ) : ℂ) * Complex.I) *
        (z - Complex.exp (t i * Complex.I)) / (z - Complex.exp ((t i + l i : ℝ) * Complex.I))) := by
  simp only [endpointRatio, endpointPoly, eval_prod, eval_sub, eval_X, eval_C, Pi.add_apply,
    prod_div_distrib, prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
    ← Finset.sum_div]

theorem endpointRatio_boundary {n : ℕ} (t l : Fin n → ℝ) (hl : ∀ i, 0 < l i)
    (hs : ∑ i, l i < 2 * π)
    (hd : Pairwise (fun i j => Disjoint (arc (t i) (l i)) (arc (t j) (l j)))) :
    ∀ z ∈ ⋃ i, arc (t i) (l i), (endpointPoly (t + l)).eval z ≠ 0 →
      (endpointRatio t l z).im = 0 ∧ (endpointRatio t l z).re ≤ 0 := by
  intro z hz _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  obtain ⟨u, ⟨hu, hv⟩, rfl⟩ := hi
  have hmem : pt u ∈ arc (t i) (l i) := ⟨u, ⟨hu, hv⟩, rfl⟩
  have hli : l i < 2 * π :=
    (single_le_sum (f := l) (fun j _ => (hl j).le) (mem_univ i)).trans_lt hs
  have hout : ∀ j ∈ univ.erase i, ∃ a : ℝ, arcRatio (pt u) (t j) (l j) = a ∧ 0 ≤ a := by
    intro j hj
    exact ratio_outside (hl j) (Set.disjoint_left.mp (hd (ne_of_mem_erase hj).symm) hmem)
  choose! a ha hpos using hout
  have hin : Real.sin ((u - t i) / 2) / Real.sin ((u - (t i + l i)) / 2) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have he : endpointRatio t l (pt u) = ∏ j, arcRatio (pt u) (t j) (l j) :=
    endpointRatio_prod t l _
  rw [show Complex.exp (u * Complex.I) = pt u from rfl, he,
    ← mul_prod_erase _ _ (mem_univ i), ratio_eq, prod_congr rfl ha, ← Complex.ofReal_prod,
    ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, mul_nonpos_of_nonpos_of_nonneg hin (prod_nonneg hpos)⟩

open Real

namespace Angular

theorem sub_ne {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) : z - pt t ≠ 0 :=
  sub_ne_zero.mpr (fun h => hz.ne (by rw [h, pt_norm]))

theorem arcRatio_ne {z : ℂ} (hz : ‖z‖ < 1) (t l : ℝ) : arcRatio z t l ≠ 0 :=
  div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (sub_ne hz t)) (sub_ne hz _)

theorem arcRatio_im {z : ℂ} (hz : ‖z‖ < 1) {l : ℝ} (hl : 0 < l) (hu : l < 2 * π)
    (t : ℝ) : (arcRatio z t l).im < 0 := by
  let a := pt t
  let e := pt (l/2)
  have he : e * conj e = 1 := by rw [Complex.mul_conj', show ‖e‖ = 1 from pt_norm _, Complex.ofReal_one, one_pow]
  have hi : 0 < e.im := by
    unfold e pt
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hd : z - pt (t + l) = e * (conj e * z - e * a) := by
    rw [pt_add, show pt l = e * e by rw [show l = l / 2 + l / 2 by ring, pt_add],
      mul_sub, ← mul_assoc e (conj e), he]
    unfold a
    ring
  have hn := sub_ne hz (t + l)
  rw [hd] at hn
  have hd' := right_ne_zero_of_mul hn
  unfold arcRatio
  rw [hd, mul_div_mul_left _ _ (left_ne_zero_of_mul hn), Complex.div_im, ← sub_div]
  apply div_neg_of_neg_of_pos _ (Complex.normSq_pos.mpr hd')
  have hs : Complex.normSq z < Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, show ‖a‖ = 1 from pt_norm _]
    exact pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)
  change (z - a).im * _ - (z - a).re * _ < 0
  convert mul_neg_of_pos_of_neg hi (sub_neg.mpr hs) using 1
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

theorem arcRatio_div {z : ℂ} (hz : ‖z‖ < 1) (t s u : ℝ) :
    arcRatio z t u / arcRatio z t s = arcRatio z (t+s) (u-s) := by
  unfold arcRatio
  rw [show t + s + (u - s) = t + u by ring,
    show pt (u / 2) = pt ((u - s) / 2) * pt (s / 2) by rw [← pt_add]; congr 1; ring]
  have h₁ := sub_ne hz t
  have h₂ := sub_ne hz (t + u)
  have h₃ := sub_ne hz (t + s)
  have h₄ : pt (s / 2) ≠ 0 := Complex.exp_ne_zero _
  field_simp

def phase (z : ℂ) (t s : ℝ) : ℝ := -(arcRatio z t s).arg

theorem phase_mem {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) {s : ℝ}
    (hs : s ∈ Set.Ico 0 (2 * π)) : phase z t s ∈ Set.Ico 0 π := by
  refine ⟨neg_nonneg.mpr ?_, by unfold phase; linarith [Complex.neg_pi_lt_arg (arcRatio z t s)]⟩
  rcases hs.1.eq_or_lt with h | h
  · subst s
    simp [arcRatio, pt]
  · exact (Complex.arg_neg_iff.mpr (arcRatio_im hz h hs.2 t)).le

theorem phase_diff {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) {s u : ℝ}
    (hs : s ∈ Set.Ico 0 (2 * π)) (hu : u ∈ Set.Ico 0 (2 * π)) :
    phase z t u - phase z t s = -(arcRatio z (t+s) (u-s)).arg := by
  obtain ⟨h₁, h₂⟩ := phase_mem hz t hs
  obtain ⟨h₃, h₄⟩ := phase_mem hz t hu
  unfold phase at *
  rw [← arcRatio_div hz, ← Complex.arg_coe_angle_toReal_eq_arg (arcRatio z t u / arcRatio z t s),
    Complex.arg_div_coe_angle (arcRatio_ne hz _ _) (arcRatio_ne hz _ _), ← Real.Angle.coe_sub,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr (by constructor <;> linarith)]
  ring

theorem phase_strict {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    StrictMonoOn (phase z t) (Set.Ico 0 (2 * π)) := by
  intro s hs u hu h
  apply sub_pos.mp
  rw [phase_diff hz t hs hu]
  exact neg_pos.mpr (Complex.arg_neg_iff.mpr (arcRatio_im hz (sub_pos.mpr h)
    (by linarith [hu.2, hs.1]) _))

theorem span_le {ι : Type*} (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hp : ∀ i, a i < b i) (hd : ∀ i j, i ≠ j → b i < a j ∨ b j < a i)
    (s : Finset ι) (u : ℝ) (hu : 0 ≤ u) (hb : ∀ i ∈ s, b i ≤ u) :
    ∑ i ∈ s, (b i - a i) ≤ u := by
  classical
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h]
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image b h
    have hh := ih (s.erase i) (Finset.erase_ssubset hi) (a i) (ha i) (by
      intro j hj
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
      rcases hd j i hne with hji | hij
      · exact hji.le
      · exact False.elim ((hij.trans (hp j)).not_ge (hmax j hj')))
    rw [← Finset.add_sum_erase _ _ hi]
    linarith [hb i hi]

theorem lift_arcs {n : ℕ} (hn : 1 ≤ n) (t l : Fin n → ℝ)
    (hl : ∀ i, 0 < l i) (hs : ∑ i, l i < 2 * π)
    (hd : Pairwise (fun i j => Disjoint (arc (t i) (l i)) (arc (t j) (l j)))) :
    ∃ (c : ℝ) (s : Fin n → ℝ), (∀ i, pt (c + s i) = pt (t i)) ∧
      (∀ i, 0 ≤ s i) ∧ (∀ i, s i + l i < 2 * π) ∧
      (∀ i j, i ≠ j → s i + l i < s j ∨ s j + l j < s i) := by
  let k : Fin n := ⟨0, hn⟩
  let c := t k
  let s (i : Fin n) := t i - toIcoDiv Real.two_pi_pos c (t i) • (2 * π) - c
  have sm (i : Fin n) : s i ∈ Set.Ico 0 (2 * π) := by
    obtain ⟨h₁, h₂⟩ := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos c (t i)
    unfold s
    constructor <;> linarith
  have hp (i : Fin n) : pt (c + s i) = pt (t i) := by
    unfold s pt
    rw [add_sub_cancel, Complex.ofReal_sub, Complex.ofReal_zsmul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.exp_mul_I_periodic.sub_zsmul_eq]
  have hm (i : Fin n) {x : ℝ} (h : x ∈ Set.Icc (s i) (s i + l i)) :
      pt (c + x) ∈ arc (t i) (l i) := by
    refine ⟨t i + (x - s i), ⟨by linarith [h.1], by linarith [h.2]⟩, ?_⟩
    change pt _ = pt _
    rw [show c + x = (c + s i) + (x - s i) by ring, pt_add, hp, ← pt_add]
  refine ⟨c, s, hp, fun i => (sm i).1, ?_, ?_⟩
  · intro i
    by_cases h : i = k
    · subst i
      have hk : s k = 0 := by
        simp [s, c]
      rw [hk, zero_add]
      exact lt_of_le_of_lt (Finset.single_le_sum (f := l) (fun i _ => (hl i).le)
        (Finset.mem_univ k)) hs
    by_contra! hle
    apply Set.disjoint_left.mp (hd h) (hm i ⟨(sm i).2.le, hle⟩)
    have hpt : pt (2 * π) = 1 := by simp [pt, Complex.exp_two_pi_mul_I]
    rw [pt_add, hpt, mul_one]
    exact ⟨t k, ⟨le_rfl, by linarith [hl k]⟩, rfl⟩
  · intro i j h
    by_contra! hbad
    have hh : max (s i) (s j) ≤ s i + l i := max_le (by linarith [hl i]) hbad.1
    have hh' : max (s i) (s j) ≤ s j + l j := max_le hbad.2 (by linarith [hl j])
    exact Set.disjoint_left.mp (hd h) (hm i ⟨le_max_left _ _, hh⟩)
      (hm j ⟨le_max_right _ _, hh'⟩)

theorem arg_prod_neg {ι : Type*} (f : ι → ℂ) (hf : ∀ i, f i ≠ 0)
    (hg : ∀ i, (f i).arg < 0) (s : Finset ι) (h : -π < ∑ i ∈ s, (f i).arg) :
    (∏ i ∈ s, f i).arg = ∑ i ∈ s, (f i).arg := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    have hu : ∑ i ∈ s, (f i).arg ≤ 0 := Finset.sum_nonpos fun i _ => (hg i).le
    have hi := ih (by linarith [hg a])
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Complex.arg_mul (hf a)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)) (by
        rw [hi]
        exact ⟨h, by linarith [hg a, Real.pi_pos]⟩), hi]

end Angular
open Angular

theorem endpointRatio_interior {n : ℕ} (hn : 1 ≤ n) (t l : Fin n → ℝ)
    (hl : ∀ i, 0 < l i) (hs : ∑ i, l i < 2 * π)
    (hd : Pairwise (fun i j => Disjoint (arc (t i) (l i)) (arc (t j) (l j)))) :
    ∀ z : ℂ, ‖z‖ < 1 → (endpointRatio t l z).im < 0 := by
  intro z hz
  obtain ⟨c, s, hp, h0, h1, hdis⟩ := lift_arcs hn t l hl hs hd
  let a (i : Fin n) := phase z c (s i)
  let b (i : Fin n) := phase z c (s i + l i)
  have hsa (i : Fin n) : s i ∈ Set.Ico 0 (2 * π) := ⟨h0 i, by linarith [h1 i, hl i]⟩
  have hsb (i : Fin n) : s i + l i ∈ Set.Ico 0 (2 * π) :=
    ⟨add_nonneg (h0 i) (hl i).le, h1 i⟩
  have ha (i : Fin n) : 0 ≤ a i := (phase_mem hz c (hsa i)).1
  have hb (i : Fin n) : b i < π := (phase_mem hz c (hsb i)).2
  have hab (i : Fin n) : a i < b i :=
    phase_strict hz c (hsa i) (hsb i) (lt_add_of_pos_right _ (hl i))
  have hd' (i j : Fin n) (h : i ≠ j) : b i < a j ∨ b j < a i := by
    rcases hdis i j h with h | h
    · exact .inl (phase_strict hz c (hsb i) (hsa j) h)
    · exact .inr (phase_strict hz c (hsb j) (hsa i) h)
  let f (i : Fin n) := arcRatio z (t i) (l i)
  have harg (i : Fin n) : b i - a i = -(f i).arg := by
    unfold b a f
    rw [phase_diff hz c (hsa i) (hsb i), add_sub_cancel_left]
    unfold arcRatio
    rw [pt_add (c + s i), hp, ← pt_add]
  have hneg (i : Fin n) : (f i).arg < 0 := by linarith [hab i, harg i]
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image b Finset.univ_nonempty
  have hsum := (span_le a b ha hab hd' Finset.univ (b i) ((ha i).trans (hab i).le) hi).trans_lt (hb i)
  simp_rw [harg, Finset.sum_neg_distrib] at hsum
  have he : endpointRatio t l z = ∏ i, f i := endpointRatio_prod t l z
  rw [he, ← Complex.arg_neg_iff, arg_prod_neg f (fun i => arcRatio_ne hz _ _) hneg _ (by linarith)]
  exact Finset.sum_neg (fun i _ => hneg i) Finset.univ_nonempty

open Polynomial Filter Finset

private theorem monic_family {K : Set ℂ} {r t D : ℝ} (hr : 0 ≤ r) (ht : r < t)
    (hD : 0 < D) (hb : ∀ z ∈ K, ‖z‖ ≤ D) (h : CapacityLE K r) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧
      ∀ z ∈ K, ‖q.eval z‖ ≤ B * t ^ n := by
  obtain ⟨p, hp, hn, he⟩ := h t ht
  have ht0 := hr.trans_lt ht
  let B := (max 1 (D / t)) ^ p.natDegree
  refine ⟨B, by unfold B; positivity, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < p.natDegree
    · refine ⟨X ^ n, monic_X.pow _, natDegree_X_pow _, ?_⟩
      intro z hz
      rw [eval_pow, eval_X, norm_pow, ← div_le_iff₀ (pow_pos ht0 _), ← div_pow]
      exact (pow_le_pow_left₀ (by positivity)
        ((div_le_div_of_nonneg_right (hb z hz) ht0.le).trans (le_max_right 1 _)) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hlt.le)
    · obtain ⟨q, hq, hd, he'⟩ := ih (n - p.natDegree) (by omega)
      refine ⟨q * p, hq.mul hp, by rw [natDegree_mul hq.ne_zero hp.ne_zero]; omega, ?_⟩
      intro z hz
      rw [eval_mul, norm_mul]
      refine (mul_le_mul (he' z hz) (he z hz).le (norm_nonneg _) (by unfold B; positivity)).trans ?_
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

private theorem pair_bound {K : Set ℂ} {B t : ℝ} (hB : 0 < B) (ht : 0 < t)
    (h : ∀ n : ℕ, ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧
      ∀ z ∈ K, ‖q.eval z‖ ≤ B * t ^ n) {n : ℕ} (z : Fin n → K) :
    pairProduct z ≤ ((n : ℝ) * B) ^ n * t ^ (∑ i ∈ range n, i) := by
  choose q hm hd he using h
  let v : Fin n → ℂ := fun i => z i
  have hv : pairProduct z = ‖(Matrix.vandermonde v).det‖ := by
    rw [Matrix.det_vandermonde, norm_prod]
    apply prod_congr rfl
    intro i _
    rw [norm_prod, ← prod_filter]
    have hi : univ.filter (fun j => i < j) = Ioi i := by ext; simp
    rw [hi]
    exact prod_congr rfl (fun j _ => norm_sub_rev _ _)
  rw [hv, Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun j => q j.val)
    (fun j => hd _) (fun j => hm _), Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i : Fin n, B * t ^ i.val := by
      apply sum_le_sum
      intro σ _
      have hsign (x : ℂ) : ‖Equiv.Perm.sign σ • x‖ = ‖x‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [hsign, norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => he _ _ (z (σ i)).property)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
        sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_pow]
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n) (by positivity))
        (by positivity)

theorem tdCap_le_of_capacityLE_bounded {K : Set ℂ} {r D : ℝ} (hr : 0 ≤ r)
    (hD : 0 < D) (hb : ∀ z ∈ K, ‖z‖ ≤ D) (h : CapacityLE K r) : tdCap K ≤ r := by
  by_contra! hbad
  obtain ⟨s, hs, hs'⟩ := exists_between hbad
  obtain ⟨t, ht, ht'⟩ := exists_between hs
  obtain ⟨B, hB, hq⟩ := monic_family hr ht hD hb h
  have ht0 := hr.trans_lt ht
  have hs0 := hr.trans_lt hs
  have hlim := tendsto_self_mul_const_pow_of_lt_one (div_nonneg ht0.le hs0.le)
    ((div_lt_one hs0).mpr ht')
  obtain ⟨m, hm, hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (3 * B) by positivity)))).exists
  change (m : ℝ) * (t / s) ^ m < 1 / (3 * B) at hsmall
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (pow_pos hs0 _) (by positivity)] at hsmall
  let n := 2 * m + 1
  have hn : 2 ≤ n := by unfold n; omega
  have hmn : (n : ℝ) ≤ 3 * m := by exact_mod_cast (show n ≤ 3 * m by unfold n; omega)
  have he : n * B * t ^ m ≤ s ^ m := by
    calc
      _ ≤ 3 * m * B * t ^ m := by gcongr
      _ ≤ _ := by linarith
  apply hs'.not_ge
  have hbd : BddBelow (Set.range (fun j : {n : ℕ // 2 ≤ n} => tdN K j)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact Real.iSup_nonneg (fun z => Real.rpow_nonneg (pairProduct_nonneg z) _)
  refine (ciInf_le hbd ⟨n, hn⟩).trans (Real.iSup_le ?_ hs0.le)
  intro z
  have hsum : ∑ i ∈ range n, i = n * m := by
    rw [sum_range_id, show n - 1 = m * 2 by unfold n; omega, ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hpair := pair_bound hB ht0 hq z
  rw [hsum, Nat.mul_comm n m, pow_mul, ← mul_pow] at hpair
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn1 : (n : ℝ) - 1 = 2 * m := by unfold n; push_cast; ring
  change pairProduct z ^ ((2 : ℝ) / ((n : ℝ) * (n - 1))) ≤ s
  rw [hn1]
  refine (Real.rpow_le_rpow (pairProduct_nonneg z)
    (hpair.trans (pow_le_pow_left₀ (by positivity) he n)) (by positivity)).trans_eq ?_
  rw [← pow_mul, ← Real.rpow_natCast_mul hs0.le, Nat.cast_mul,
    show (m : ℝ) * n * (2 / (n * (2 * m))) = 1 by field_simp, Real.rpow_one]

theorem tdCap_le_of_capacityLE {K : Set ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ z ∈ K, ‖z‖ = 1) (h : CapacityLE K r) : tdCap K ≤ r :=
  tdCap_le_of_capacityLE_bounded hr zero_lt_one (fun z hz => (hu z hz).le) h

theorem tdCap_rotated_arc {u : ℂ} (hu : ‖u‖ = 1) {L : ℝ} (hl : 0 ≤ L) (hh : L ≤ 2 * π) :
    tdCap {z : ℂ | ‖z‖ = 1 ∧ Real.cos (L / 2) ≤ (u * z).re} ≤ Real.sin (L / 4) := by
  have ha : 0 ≤ Real.sin (L / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have he : Real.cos (L / 2) = 1 - 2 * Real.sin (L / 4) ^ 2 := by
    rw [show L / 2 = 2 * (L / 4) by ring, Real.cos_two_mul_eq_one_sub]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  refine tdCap_le_of_capacityLE ha (fun _ hz => hz.1) fun t ht => ?_
  obtain ⟨p, hp, hn, hb⟩ := capacityLE_arc ha t ht
  refine ⟨p.scaleRoots u⁻¹, (Polynomial.monic_scaleRoots_iff _).mpr hp, by rwa [Polynomial.natDegree_scaleRoots],
    fun z hz => ?_⟩
  rw [Polynomial.natDegree_scaleRoots, ← inv_mul_cancel_left₀ hu0 z, Polynomial.scaleRoots_eval_mul, norm_mul,
    norm_pow, norm_inv, hu, inv_one, one_pow, one_mul]
  exact hb (u * z) ⟨by rw [norm_mul, hu, hz.1, one_mul], by rw [← he]; exact hz.2⟩

open Polynomial Filter Real
open scoped Topology

private theorem arc_closed (t l : ℝ) : IsClosed (arc t l) := by
  have hc : Continuous (fun x : ℝ => Complex.exp (x * Complex.I)) := by fun_prop
  have he : arc t l = (fun x : ℝ => Complex.exp (x * Complex.I)) '' Set.Icc t (t + l) := by
    ext z
    simp [arc, eq_comm]
  rw [he]
  exact (isCompact_Icc.image hc).isClosed

private theorem arc_enlarge {t l : ℝ} (hl : 0 ≤ l) {U : Set ℂ} (ho : IsOpen U)
    (hu : arc t l ⊆ U) : ∀ᶠ e : ℝ in 𝓝 0, arc t (l + e) ⊆ U := by
  have hc : Continuous (fun x : ℝ => Complex.exp (x * Complex.I)) := by fun_prop
  have he : Complex.exp (((t + l : ℝ) : ℂ) * Complex.I) ∈ U :=
    hu ⟨_, ⟨by linarith, le_rfl⟩, rfl⟩
  obtain ⟨δ, hδ, hm⟩ := Metric.mem_nhds_iff.mp
    ((hc.continuousAt (x := t + l)).preimage_mem_nhds (ho.mem_nhds he))
  filter_upwards [gt_mem_nhds hδ] with e he'
  rintro z ⟨x, ⟨hx, hx'⟩, rfl⟩
  by_cases h : x ≤ t + l
  · exact hu ⟨x, ⟨hx, h⟩, rfl⟩
  · apply hm
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

private theorem arcs_still_disjoint {n : ℕ} (t l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hd : Pairwise (fun i j => Disjoint (arc (t i) (l i)) (arc (t j) (l j)))) :
    ∀ᶠ e : ℝ in 𝓝 0, Pairwise (fun i j =>
      Disjoint (arc (t i) (l i + e)) (arc (t j) (l j + e))) := by
  suffices hh : ∀ᶠ e : ℝ in 𝓝 0, ∀ i ∈ (Set.univ : Set (Fin n)), ∀ j ∈ (Set.univ : Set (Fin n)),
      i ≠ j → Disjoint (arc (t i) (l i + e)) (arc (t j) (l j + e)) by
    exact hh.mono fun _ h i j => h i trivial j trivial
  apply (eventually_all_finite Set.finite_univ).mpr
  intro i _
  apply (eventually_all_finite Set.finite_univ).mpr
  intro j _
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ h => (h hij).elim
  obtain ⟨U, V, hu, hv, hi, hj, huv⟩ :=
    normal_separation (arc_closed _ _) (arc_closed _ _) (hd hij)
  filter_upwards [arc_enlarge (hl i) hu hi, arc_enlarge (hl j) hv hj] with e h1 h2
  exact fun _ => huv.mono h1 h2

theorem haliste_of_positive (h : ∀ (n : ℕ), 1 ≤ n → ∀ t ℓ : Fin n → ℝ,
    (∀ k, 0 < ℓ k) → ∑ k, ℓ k < 2 * π →
    Pairwise (fun i j => Disjoint (arc (t i) (ℓ i)) (arc (t j) (ℓ j))) →
    tdCap (⋃ k, arc (t k) (ℓ k)) ≤ Real.sin ((∑ k, ℓ k) / 4) ^ ((1 : ℝ) / n)) :
    HalisteStatement := by
  intro n hn t l hl hs hd
  have hu : ∀ z ∈ ⋃ i, arc (t i) (l i), ‖z‖ = 1 := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact arc_norm hi
  rcases hs.eq_or_lt with he | hs
  · rw [he, show 2 * π / 4 = π / 2 by ring, Real.sin_pi_div_two, Real.one_rpow]
    apply tdCap_le_of_capacityLE zero_le_one hu
    intro s h1
    exact ⟨X, monic_X, by simp, fun z hz => by simpa [hu z hz] using h1⟩
  let L : ℝ → ℝ := fun e => ∑ i, (l i + e)
  have hc : Continuous L := by unfold L; fun_prop
  have hL : L 0 = ∑ i, l i := by simp [L]
  let g : ℝ → ℝ := fun e => Real.sin (L e / 4) ^ ((1 : ℝ) / n)
  have hg : Continuous g := (Real.continuous_rpow_const (by positivity : 0 ≤ (1 : ℝ) / n)).comp
    (Real.continuous_sin.comp (hc.div_const 4))
  rw [← hL]
  apply ge_of_tendsto (hg.continuousWithinAt (x := 0) (s := Set.Ioi 0))
  have hs' : ∀ᶠ e : ℝ in 𝓝 0, L e < 2 * π :=
    hc.continuousAt.eventually (gt_mem_nhds (hL.trans_lt hs))
  filter_upwards [self_mem_nhdsWithin, hs'.filter_mono nhdsWithin_le_nhds,
    (arcs_still_disjoint t l hl hd).filter_mono nhdsWithin_le_nhds] with e he he' hd'
  change 0 < e at he
  have hpos : ∀ i, 0 < l i + e := fun i => add_pos_of_nonneg_of_pos (hl i) he
  have hp := h n hn t (fun i => l i + e) hpos he' hd'
  have hg0 : 0 ≤ g e := by
    apply Real.rpow_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hpos i).le) (by norm_num)
    · linarith [Real.pi_pos]
  have hcap := capacityLE_of_tdCap_le hg0 (K := ⋃ i, arc (t i) (l i + e)) (by
    intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp z.property
    exact arc_norm hi) hp
  apply tdCap_le_of_capacityLE hg0 hu
  refine hcap.mono ?_ le_rfl
  intro z hz
  obtain ⟨i, x, ⟨h1, h2⟩, rfl⟩ := Set.mem_iUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨i, x, ⟨h1, by linarith⟩, rfl⟩

theorem haliste_of_endpoints
    (h : ∀ {n : ℕ}, 1 ≤ n → ∀ t l : Fin n → ℝ, (∀ i, 0 < l i) → ∑ i, l i < 2 * π →
      Pairwise (fun i j => Disjoint (arc (t i) (l i)) (arc (t j) (l j))) →
      ∃ (Q : DiskQuotient n) (u : ℂ), ‖u‖ = 1 ∧ ∀ z ∈ ⋃ i, arc (t i) (l i),
        Q.D.eval z ≠ 0 ∧ ‖Q.map z‖ = 1 ∧ Real.cos ((∑ i, l i) / 2) ≤ (u * Q.map z).re) :
    HalisteStatement := by
  apply haliste_of_positive
  intro n hn t l hl hs hd
  obtain ⟨Q, u, hu, hQ⟩ := h hn t l hl hs hd
  let K := ⋃ i, arc (t i) (l i)
  let L := ∑ i, l i
  let S := {z : ℂ | ‖z‖ = 1 ∧ Real.cos (L / 2) ≤ (u * z).re}
  have hk : IsCompact K := by
    apply isCompact_iUnion
    intro i
    have e : arc (t i) (l i) =
        (fun a : ℝ => Complex.exp (a * Complex.I)) '' Set.Icc (t i) (t i + l i) := by
      ext z
      simp only [arc, Set.mem_ofPred_eq, Set.mem_image, eq_comm]
    rw [e]
    exact isCompact_Icc.image (by fun_prop)
  have hc : ∀ z ∈ K, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact arc_norm hi
  have hL : 0 ≤ L := Finset.sum_nonneg fun i _ => (hl i).le
  have ha : 0 ≤ Real.sin (L / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by change L < 2 * π at hs; linarith [Real.pi_pos])
  have hr := Real.rpow_nonneg ha ((1 : ℝ) / n)
  apply tdCap_le_of_capacityLE hr hc
  apply Q.capacityLE (L := S) hk (fun x => hc _ x.property) (fun x => x.property.1)
    (fun z hz => (hQ z hz).1) (fun z hz => (hQ z hz).2) hr
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← Real.rpow_mul_natCast ha, div_mul_cancel₀ _ hn', Real.rpow_one]
  exact tdCap_rotated_arc hu hL hs.le

end
end AnalyticTools

namespace AnalyticTools.Endpoint
open Polynomial
open scoped ComplexConjugate
noncomputable section
variable {n : ℕ}

private theorem separate (t l : Fin n → ℝ) (hl : ∀ i, 0 < l i)
    (hs : ∑ i, l i < 2 * Real.pi)
    (hd : Pairwise (fun i j => Disjoint (arc (t i) (l i)) (arc (t j) (l j))))
    (z : ℂ) (hp : (endpointPoly t).eval z = 0) : (endpointPoly (t + l)).eval z ≠ 0 := by
  intro hq
  simp only [endpointPoly, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff,
    sub_eq_zero, Pi.add_apply] at hp hq
  obtain ⟨i, _, hi⟩ := hp
  obtain ⟨j, _, hj⟩ := hq
  by_cases h : i = j
  · subst j
    have hu := (Finset.single_le_sum (f := l) (fun k _ => (hl k).le)
      (Finset.mem_univ i)).trans_lt hs
    have he := hi.symm.trans hj
    rw [Complex.ofReal_add, add_mul, Complex.exp_add] at he
    have he' : Complex.exp (l i * Complex.I) = 1 :=
      mul_left_cancel₀ (Complex.exp_ne_zero _) (by rw [← he, mul_one])
    have hn := phase_sq_ne (w := Complex.exp (((l i / 2 : ℝ) : ℂ) * Complex.I))
      (by rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hl i]) (by linarith))
    apply hn
    rw [sq, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_halves, he']
  · exact Set.disjoint_left.mp (hd h)
      (show z ∈ arc (t i) (l i) from ⟨t i, ⟨le_rfl, le_add_of_nonneg_right (hl i).le⟩, hi⟩)
      ⟨t j + l j, ⟨le_add_of_nonneg_right (hl j).le, le_rfl⟩, hj⟩

private theorem conj_unit {w : ℂ} (hw : ‖w‖ = 1) : conj w = w⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  norm_num

private theorem reflection {N D : ℂ[X]} {w a : ℂ} {p q : ℂ[X]}
    (ha : ‖a‖ = 1) (hw : ‖w‖ = 1) (hi : 0 < w.im)
    (hn : ∀ z, N.eval z = (w ^ 2 * p.eval z - q.eval z) / (w ^ 2 - 1))
    (hd : ∀ z, D.eval z = (q.eval z - p.eval z) / (a * (w ^ 2 - 1)))
    {z : ℂ} (_hz : z ≠ 0)
    (hp : z ^ n * conj (p.eval (conj z)⁻¹) = conj a * p.eval z)
    (hq : z ^ n * conj (q.eval (conj z)⁻¹) = conj (w ^ 2 * a) * q.eval z) :
    z ^ n * conj (N.eval (conj z)⁻¹) = D.eval z := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)
  have hv := sub_ne_zero.mpr (phase_sq_ne hi)
  have hv' : 1 - w ^ 2 ≠ 0 := sub_ne_zero.mpr (phase_sq_ne hi).symm
  rw [hn, hd, map_div₀, map_sub, map_sub, map_mul, map_one, ← mul_div_assoc,
    mul_sub, mul_left_comm (z ^ n), hp, hq, map_mul, map_pow, conj_unit hw, conj_unit ha,
    inv_pow, inv_eq_one_div, div_sub_one (pow_ne_zero 2 hw0)]
  field_simp
  ring

private theorem outer {N D : ℂ[X]}
    (href : ∀ z : ℂ, z ≠ 0 → z ^ n * conj (N.eval (conj z)⁻¹) = D.eval z)
    (hin : ∀ z : ℂ, ‖z‖ < 1 → ‖N.eval z‖ < ‖D.eval z‖)
    (hne : ∀ z, N.eval z = 0 → D.eval z ≠ 0)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖D.eval z‖ ≤ ‖N.eval z‖ ∧ N.eval z ≠ 0 := by
  have hz0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  suffices h : ‖D.eval z‖ ≤ ‖N.eval z‖ by
    refine ⟨h, fun he => ?_⟩
    rw [he, norm_zero] at h
    exact (norm_pos_iff.mpr (hne z he)).not_ge h
  rw [← href z hz0, norm_mul, norm_pow, Complex.norm_conj]
  rcases hz.eq_or_lt with he | ht
  · rw [← he, one_pow, one_mul, conj_unit he.symm, inv_inv]
  have hi := hin (conj z)⁻¹ (by rw [norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ ht)
  rw [← href _ (inv_ne_zero (by simpa using hz0)), norm_mul, norm_pow, norm_inv,
    Complex.norm_conj, Complex.norm_conj, map_inv₀, starRingEnd_self_apply, inv_inv] at hi
  rw [inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hz0) _), mul_comm] at hi
  exact hi.le

private theorem interior {w a p q : ℂ} (hw : ‖w‖ = 1) (ha : ‖a‖ = 1) (hi : 0 < w.im)
    (hr : (w * p / q).im < 0) :
    ‖(w ^ 2 * p - q) / (w ^ 2 - 1)‖ < ‖(q - p) / (a * (w ^ 2 - 1))‖ := by
  let r := w * p / q
  have hq : q ≠ 0 := by intro h; simp [h] at hr
  have hv := sub_ne_zero.mpr (phase_sq_ne hi)
  have he := norm_diff hw r
  have ht : ‖1 - w * r‖ < ‖w - r‖ := by
    have hh := mul_pos_of_neg_of_neg (show -4 * w.im < 0 by linarith) (show r.im < 0 from hr)
    nlinarith [norm_nonneg (w - r), norm_nonneg (1 - w * r)]
  rw [norm_div, norm_div, norm_mul a, ha, one_mul, div_lt_div_iff_of_pos_right (norm_pos_iff.mpr hv)]
  have h1 : w ^ 2 * p - q = -(1 - w * r) * q := by unfold r; field_simp; ring
  have h2 : w * (q - p) = (w - r) * q := by unfold r; field_simp
  rw [h1, norm_mul, norm_neg, ← one_mul ‖q - p‖, ← hw, ← norm_mul w (q - p), h2, norm_mul (w - r)]
  exact mul_lt_mul_of_pos_right ht (norm_pos_iff.mpr hq)

private theorem boundary {w a p q : ℂ} (hw : ‖w‖ = 1) (ha : ‖a‖ = 1) (hi : 0 < w.im)
    (hd : (q - p) / (a * (w ^ 2 - 1)) ≠ 0)
    (hr : q ≠ 0 → (w * p / q).im = 0 ∧ (w * p / q).re ≤ 0) :
    w.re ≤ (-(a * w)⁻¹ * (((w ^ 2 * p - q) / (w ^ 2 - 1)) /
      ((q - p) / (a * (w ^ 2 - 1))))).re := by
  have ha0 := norm_ne_zero_iff.mp (show ‖a‖ ≠ 0 by rw [ha]; exact one_ne_zero)
  have hw0 := norm_ne_zero_iff.mp (show ‖w‖ ≠ 0 by rw [hw]; exact one_ne_zero)
  have hv := sub_ne_zero.mpr (phase_sq_ne hi)
  have hd' : q - p ≠ 0 := fun h => hd (by rw [h, zero_div])
  by_cases hq : q = 0
  · apply le_of_eq
    congr 1
    subst q
    have hp : p ≠ 0 := by simpa using hd'
    field_simp
    ring
  · obtain ⟨hr1, hr2⟩ := hr hq
    refine (ratio_re hw hi hr1 hr2).trans_eq ?_
    congr 1
    have hne : w - w * p / q ≠ 0 := sub_ne_zero.mpr fun h => by
      have hh := congrArg Complex.im h
      linarith
    field_simp
    ring

set_option maxHeartbeats 800000 in
theorem haliste : HalisteStatement := by
  apply haliste_of_endpoints
  intro n hn t l hl hs hd
  let p := endpointPoly t
  let q := endpointPoly (t + l)
  let a := p.eval 0
  let w := Complex.exp (((∑ i, l i) / 2 : ℝ) * Complex.I)
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ha : ‖a‖ = 1 := unit t
  have hi : 0 < w.im := by
    have hsum : 0 < ∑ i, l i := Finset.sum_pos (fun i _ => hl i)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    rw [show w = _ from rfl, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hv := sub_ne_zero.mpr (phase_sq_ne hi)
  let B := C (w ^ 2 - 1)⁻¹ * (q - p)
  let N := p - B
  let D := C a⁻¹ * B
  have hb : B.natDegree < n :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (IsMonicOfDegree.natDegree_sub_lt
      (by omega) (deg (t + l)) (deg t))
  have hp : p.natDegree = n := (deg t).natDegree_eq
  have hneval (z : ℂ) : N.eval z = (w ^ 2 * p.eval z - q.eval z) / (w ^ 2 - 1) := by
    simp only [N, B, eval_sub, eval_mul, eval_C]
    field_simp
    ring
  have hdeval (z : ℂ) : D.eval z = (q.eval z - p.eval z) / (a * (w ^ 2 - 1)) := by
    simp only [D, B, eval_sub, eval_mul, eval_C, div_eq_mul_inv, mul_inv]
    ring
  have hs0 : q.eval 0 = w ^ 2 * a := shift t l
  have href (z : ℂ) (hz : z ≠ 0) :
      z ^ n * conj (N.eval (conj z)⁻¹) = D.eval z := by
    apply reflection ha hw hi hneval hdeval hz (reflect t hz)
    rw [← hs0]
    exact reflect (t + l) hz
  have hin (z : ℂ) (hz : ‖z‖ < 1) : ‖N.eval z‖ < ‖D.eval z‖ := by
    rw [hneval, hdeval]
    exact interior hw ha hi (endpointRatio_interior hn t l hl hs hd z hz)
  have hne (z : ℂ) (h : N.eval z = 0) : D.eval z ≠ 0 := by
    intro he
    rw [show D = C a⁻¹ * B from rfl, eval_mul, eval_C, mul_eq_zero, inv_eq_zero] at he
    have ha0 := norm_ne_zero_iff.mp (show ‖a‖ ≠ 0 by rw [ha]; exact one_ne_zero)
    have hB := he.resolve_left ha0
    rw [show N = p - B from rfl, eval_sub, hB, sub_zero] at h
    apply separate t l hl hs hd z h
    change q.eval z = 0
    simpa [B, eval_mul, eval_sub, h, hv] using hB
  have hbp : B.natDegree < p.natDegree := hb.trans_eq hp.symm
  let Q : DiskQuotient n := {
    N := N, D := D
    monic := (deg t).monic.sub_of_left (degree_lt_degree hbp)
    at_zero := by rw [hneval, hs0, show p.eval 0 = a from rfl, sub_self, zero_div]
    degree := (natDegree_sub_eq_left_of_natDegree_lt hbp).trans hp
    lower := lt_of_le_of_lt (natDegree_C_mul_le _ _) hb
    inside := hin
    outside := outer href hin hne
    reflect := href }
  refine ⟨Q, -(a * w)⁻¹, by simp [ha, hw], ?_⟩
  intro z hz
  obtain ⟨i, hi'⟩ := Set.mem_iUnion.mp hz
  have hz1 := arc_norm hi'
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
  have he : ‖D.eval z‖ = ‖N.eval z‖ := by
    rw [← href z hz0, norm_mul, norm_pow, Complex.norm_conj, hz1, one_pow, one_mul,
      conj_unit hz1, inv_inv]
  have hD : D.eval z ≠ 0 := norm_ne_zero_iff.mp (by
    rw [he]; exact norm_ne_zero_iff.mpr ((Q.outside z hz1.ge).2))
  refine ⟨hD, ?_, ?_⟩
  · change ‖N.eval z / D.eval z‖ = 1
    rw [norm_div, ← he, div_self (norm_ne_zero_iff.mpr hD)]
  · change _ ≤ (-(a * w)⁻¹ * (N.eval z / D.eval z)).re
    rw [hneval, hdeval, ← Complex.exp_ofReal_mul_I_re]
    rw [hdeval] at hD
    exact boundary hw ha hi hD (endpointRatio_boundary t l hl hs hd z hz)

end
end AnalyticTools.Endpoint
