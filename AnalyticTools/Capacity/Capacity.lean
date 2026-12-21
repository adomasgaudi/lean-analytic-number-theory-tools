import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Dickson

namespace AnalyticTools
open Polynomial
noncomputable section

def CapacityLE (K : Set ℂ) (r : ℝ) : Prop :=
  ∀ t : ℝ, r < t → ∃ p : ℂ[X], p.Monic ∧ 0 < p.natDegree ∧
    ∀ z ∈ K, ‖p.eval z‖ < t ^ p.natDegree

theorem CapacityLE.mono {K L : Set ℂ} {a b : ℝ} (h : CapacityLE L a)
    (hKL : K ⊆ L) (hab : a ≤ b) : CapacityLE K b := by
  intro t ht
  obtain ⟨p, hp, hn, hK⟩ := h t (hab.trans_lt ht)
  exact ⟨p, hp, hn, fun z hz => hK z (hKL hz)⟩

open Polynomial

private theorem double_step {K : Set ℂ} {r : ℝ} {p : ℂ[X]} {m : ℕ}
    (hp : p.Monic) (hm : m < p.natDegree)
    (hb : ∀ z ∈ K, ∃ x : ℝ, p.eval z = z ^ m * x ∧ |x| ≤ 2 * r ^ p.natDegree) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree * 2 ∧
      ∀ z ∈ K, ∃ x : ℝ, q.eval z = z ^ (m * 2) * x ∧ |x| ≤ 2 * r ^ q.natDegree := by
  let c := 2 * r ^ (p.natDegree * 2)
  let u : ℂ[X] := C (c : ℂ) * X ^ (m * 2)
  have hu : u.natDegree < (p ^ 2).natDegree := by
    rw [natDegree_pow]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [natDegree_X_pow]; omega)
  have hd : (p ^ 2 - u).natDegree = p.natDegree * 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hu, natDegree_pow]
    omega
  refine ⟨_, (hp.pow 2).sub_of_left (degree_lt_degree hu), hd, ?_⟩
  intro z hz
  obtain ⟨x, hx, hx'⟩ := hb z hz
  refine ⟨x ^ 2 - c, ?_, ?_⟩
  · simp only [u, eval_sub, eval_pow, eval_mul, eval_C, eval_X, hx, pow_mul,
      Complex.ofReal_sub, Complex.ofReal_pow]
    ring
  · rw [hd, abs_le]
    unfold c
    rw [pow_mul]
    constructor
    · nlinarith [sq_nonneg x]
    · have hsq := pow_le_pow_left₀ (abs_nonneg x) hx' 2
      rw [sq_abs] at hsq
      nlinarith

theorem capacityLE_of_phase {K : Set ℂ} {r : ℝ} {p : ℂ[X]} {m : ℕ}
    (hr : 0 ≤ r) (hp : p.Monic) (hm : m < p.natDegree)
    (hu : ∀ z ∈ K, ‖z ^ m‖ ≤ 1)
    (hb : ∀ z ∈ K, ∃ x : ℝ, p.eval z = z ^ m * x ∧ |x| ≤ 2 * r ^ p.natDegree) :
    CapacityLE K r := by
  have aux (n : ℕ) : ∃ q : ℂ[X], ∃ k : ℕ, q.Monic ∧ k < q.natDegree ∧
      n < q.natDegree ∧ (∀ z ∈ K, ‖z ^ k‖ ≤ 1) ∧
      ∀ z ∈ K, ∃ x : ℝ, q.eval z = z ^ k * x ∧ |x| ≤ 2 * r ^ q.natDegree := by
    induction n with
    | zero => exact ⟨p, m, hp, hm, by omega, hu, hb⟩
    | succ n ih =>
      obtain ⟨q, k, hq, hk, hn, hv, he⟩ := ih
      obtain ⟨Q, hQ, hd, he'⟩ := double_step hq hk he
      refine ⟨Q, k * 2, hQ, by omega, by omega, ?_, he'⟩
      intro z hz
      rw [pow_mul, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hv z hz)
  intro t ht
  have ht0 := hr.trans_lt ht
  have hlt : r / t < 1 := (div_lt_one ht0).2 ht
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num) hlt
  obtain ⟨q, k, hq, hk, hd, hv, he⟩ := aux n
  have hs := (pow_le_pow_of_le_one (div_nonneg hr ht0.le) hlt.le hd.le).trans_lt hn
  rw [div_pow, div_lt_div_iff₀ (pow_pos ht0 _) (by norm_num : (0 : ℝ) < 2)] at hs
  refine ⟨q, hq, by omega, ?_⟩
  intro z hz
  obtain ⟨x, hx, hx'⟩ := he z hz
  rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hv z hz)).trans_lt (hx'.trans_lt (by linarith))

theorem joukowski_unit {z : ℂ} (hz : ‖z‖ = 1) :
    z + z⁻¹ = ((2 * z.re : ℝ) : ℂ) := by
  rw [Complex.inv_eq_conj hz]
  apply Complex.ext <;> simp; ring

theorem capacityLE_arc {a : ℝ} (ha : 0 ≤ a) :
    CapacityLE {z : ℂ | ‖z‖ = 1 ∧ 1 - 2 * a ^ 2 ≤ z.re} a := by
  let c := 2 - 2 * a ^ 2
  let q : ℂ[X] := C (c : ℂ) * X - 1
  have hd : q.natDegree < ((X : ℂ[X]) ^ 2).natDegree := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    rw [natDegree_X_pow]
    exact max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)) (by simp)
  have he : ((X : ℂ[X]) ^ 2 - q).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]
  apply capacityLE_of_phase (m := 1) ha ((monic_X.pow 2).sub_of_left (degree_lt_degree hd))
  · omega
  · rintro z ⟨hz, _⟩
    simp [hz]
  · rintro z ⟨hz, hl⟩
    refine ⟨2 * z.re - c, ?_, ?_⟩
    · have h0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
      simp only [q, eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one,
        pow_one, Complex.ofReal_sub, ← joukowski_unit hz]
      field_simp
      ring
    · rw [he, abs_le]
      have hu := (Complex.re_le_norm z).trans_eq hz
      unfold c
      constructor <;> linarith

theorem dickson_degree (n : ℕ) :
    (dickson 1 (1 : ℂ) n).natDegree ≤ n ∧
    (dickson 1 (1 : ℂ) (n + 1)).Monic ∧ (dickson 1 (1 : ℂ) (n + 1)).natDegree = n + 1 := by
  induction n with
  | zero =>
    simp only [dickson_zero]
    norm_num
  | succ n ih =>
    obtain ⟨hl, hm, hd⟩ := ih
    refine ⟨hd.le, ?_⟩
    rw [dickson_add_two, C_1, one_mul]
    have he := natDegree_X_mul hm.ne_zero
    have hu : (dickson 1 (1 : ℂ) n).natDegree <
        (X * dickson 1 (1 : ℂ) (n + 1)).natDegree := by omega
    exact ⟨(monic_X.mul hm).sub_of_left (degree_lt_degree hu),
      (natDegree_sub_eq_left_of_natDegree_lt hu).trans (by omega)⟩

private def expDist (i n : ℕ) := (i + 1 - n) + (n - (i + 1))

private theorem trace_power {z : ℂ} (hz : z ≠ 0) (i n : ℕ) :
    (dickson 1 (1 : ℂ) (expDist i n)).eval (z + z⁻¹) =
      z * z ^ i / z ^ n + z⁻¹ * (z⁻¹) ^ i / (z⁻¹) ^ n := by
  rw [dickson_one_one_eval_add_inv z _ (mul_inv_cancel₀ hz)]
  unfold expDist
  rcases le_total n (i + 1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, pow_sub₀ _ hz h,
      pow_sub₀ _ (inv_ne_zero hz) h, pow_succ, pow_succ]
    ring
  · rw [Nat.sub_eq_zero_of_le h, zero_add, pow_sub₀ _ hz h,
      pow_sub₀ _ (inv_ne_zero hz) h, pow_succ, pow_succ]
    simp only [inv_pow]
    field_simp
    ring

private theorem trace_poly {n : ℕ} {p : ℂ[X]} (hp : p.Monic) (hd : p.natDegree = 2 * n) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n + 1 ∧ ∀ z : ℂ, z ≠ 0 →
      q.eval (z + z⁻¹) = z * p.eval z / z ^ n + z⁻¹ * p.eval z⁻¹ / (z⁻¹) ^ n := by
  let f := fun i => C (p.coeff i) * dickson 1 (1 : ℂ) (expDist i n)
  refine ⟨∑ i ∈ Finset.range (2 * n + 1), f i, ?_⟩
  have ht : f (2 * n) = dickson 1 (1 : ℂ) (n + 1) := by
    have hc : p.coeff (2 * n) = 1 := hd ▸ hp.coeff_natDegree
    simp only [f, hc, C_1, one_mul, show expDist (2 * n) n = n + 1 by unfold expDist; omega]
  have hl : (∑ i ∈ Finset.range (2 * n), f i).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := Finset.mem_range.mp hi
    exact (natDegree_C_mul_le _ _).trans ((dickson_degree _).1.trans (by unfold expDist; omega))
  obtain ⟨_, hm, he⟩ := dickson_degree n
  have hh : (∑ i ∈ Finset.range (2 * n), f i).natDegree <
      (dickson 1 (1 : ℂ) (n + 1)).natDegree := hl.trans_lt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_range_succ, ht, add_comm]
    exact hm.add_of_left (degree_lt_degree hh)
  · rw [Finset.sum_range_succ, ht, add_comm, natDegree_add_eq_left_of_natDegree_lt hh, he]
  · intro z hz
    rw [eval_finsetSum, eval_eq_sum_range (p := p) z, eval_eq_sum_range (p := p) z⁻¹, hd,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, eval_mul, eval_C, trace_power hz]
    ring

theorem capacityLE_of_weighted {E : Set ℂ} {B r : ℝ} {p : ℂ[X]}
    (h0 : 0 ∉ E) (hi : ∀ z ∈ E, z⁻¹ ∈ E)
    (hB : 0 < B) (hb : ∀ z ∈ E, ‖z‖ ≤ B)
    (hr : 0 ≤ r) (hp : p.Monic) (hd : 0 < p.natDegree)
    (hw : ∀ z ∈ E, ‖p.eval z‖ ^ 2 ≤ ‖z‖ ^ p.natDegree * r ^ p.natDegree) :
    CapacityLE ((fun z : ℂ => z + z⁻¹) '' E) r := by
  intro t ht
  have ht0 := hr.trans_lt ht
  have hlt : r / t < 1 := (div_lt_one ht0).2 ht
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < t / (2 * B) by positivity) hlt
  let n := k * p.natDegree
  have hkn : k ≤ n := Nat.le_mul_of_pos_right _ hd
  have hs := (pow_le_pow_of_le_one (div_nonneg hr ht0.le) hlt.le hkn).trans_lt hk
  rw [div_pow, div_lt_div_iff₀ (pow_pos ht0 _) (by positivity : 0 < 2 * B)] at hs
  have he : ((p ^ k) ^ 2).natDegree = 2 * n := by rw [natDegree_pow, natDegree_pow]
  obtain ⟨q, hq, hdeg, hqz⟩ := trace_poly ((hp.pow k).pow 2) he
  have bound (z : ℂ) (hz : z ∈ E) :
      ‖z * ((p ^ k) ^ 2).eval z / z ^ n‖ ≤ B * r ^ n := by
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
    have hw' := pow_le_pow_left₀ (sq_nonneg _) (hw z hz) k
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm p.natDegree k,
      Nat.mul_comm 2 k] at hw'
    rw [norm_div, norm_mul, norm_pow, eval_pow, eval_pow, norm_pow, norm_pow, ← pow_mul,
      div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz0) _)]
    calc
      _ ≤ B * (‖z‖ ^ n * r ^ n) := mul_le_mul (hb z hz) hw' (by positivity) hB.le
      _ = _ := by ring
  refine ⟨q, hq, by omega, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hqz z (fun h => h0 (h ▸ hz)), hdeg, pow_succ t n]
  exact (norm_add_le _ _).trans_lt
    ((add_le_add (bound z hz) (bound _ (hi z hz))).trans_lt (by linarith))

theorem capacityLE_joukowski_unit {E : Set ℂ} {r : ℝ}
    (hu : ∀ z ∈ E, ‖z‖ = 1) (hi : ∀ z ∈ E, z⁻¹ ∈ E)
    (hr : 0 ≤ r) (h : CapacityLE E r) :
    CapacityLE ((fun z : ℂ => z + z⁻¹) '' E) (r ^ 2) := by
  intro t ht
  have ht0 := (sq_nonneg r).trans_lt ht
  have hs : r < Real.sqrt t := (Real.lt_sqrt hr).mpr ht
  obtain ⟨u, hu1, hu2⟩ := exists_between hs
  obtain ⟨p, hp, hn, hb⟩ := h u hu1
  have h0 : 0 ∉ E := by
    intro hz
    simpa using hu 0 hz
  have hut : u ^ 2 < t := by
    simpa only [Real.sq_sqrt ht0.le] using pow_lt_pow_left₀ hu2 (hr.trans hu1.le) (by decide : 2 ≠ 0)
  refine capacityLE_of_weighted h0 hi zero_lt_one (fun z hz => (hu z hz).le)
    (sq_nonneg u) hp hn ?_ t hut
  intro z hz
  rw [hu z hz, one_pow, one_mul, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb z hz).le 2

open Polynomial Finset

variable {n : ℕ}

private def vand (v : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖v i - v j‖

private def remVand (v : Fin n → ℂ) (i : Fin n) : ℝ :=
  ∏ j ∈ univ.erase i, ∏ k ∈ (univ.erase j).erase i, ‖v j - v k‖

private theorem vand_factor (v : Fin n → ℂ) (i : Fin n) :
    vand v = (∏ j ∈ univ.erase i, ‖v i - v j‖) ^ 2 * remVand v i := by
  unfold vand remVand
  rw [← mul_prod_erase _ _ (mem_univ i), sq, mul_assoc]
  congr 1
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [norm_sub_rev (v i), mul_prod_erase _ (fun k => ‖v j - v k‖) (mem_erase.mpr
    ⟨(ne_of_mem_erase hj).symm, mem_univ _⟩)]

private theorem vand_pos {v : Fin n → ℂ} (hv : Function.Injective v) : 0 < vand v := by
  apply prod_pos
  intro i _
  exact prod_pos fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr (hv.ne (ne_of_mem_erase hj).symm))

private theorem vand_inj {v : Fin n → ℂ} (hv : 0 < vand v) : Function.Injective v := by
  intro i j hij
  by_contra hn
  have he : ∏ k ∈ univ.erase i, ‖v i - v k‖ = 0 :=
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm hn, mem_univ _⟩) (by simp [hij])
  rw [vand_factor v i, he] at hv
  norm_num at hv

private theorem extremal {K : Set ℂ} (hc : IsCompact K) (hi : K.Infinite) (n : ℕ) :
    ∃ v : Fin n → ℂ, Function.Injective v ∧ (∀ i, v i ∈ K) ∧
      ∀ i, ∀ z ∈ K, (∏ j ∈ univ.erase i, ‖z - v j‖) ≤ ∏ j ∈ univ.erase i, ‖v i - v j‖ := by
  let e := Fin.valEmbedding (n := n) |>.trans hi.natEmbedding
  let w := fun i : Fin n => (e i : ℂ)
  have hw : w ∈ Set.pi Set.univ (fun _ => K) := fun i _ => (e i).property
  have hp := vand_pos (v := w) fun i j h => e.injective (Subtype.ext h)
  have hcont : Continuous (vand (n := n)) := by unfold vand; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_univ_pi fun _ : Fin n => hc).exists_isMaxOn
    ⟨w, hw⟩ hcont.continuousOn
  have hvi := vand_inj (hp.trans_le (hmax hw))
  refine ⟨v, hvi, fun i => hv i trivial, ?_⟩
  intro i z hz
  let u := Function.update v i z
  have hu : u ∈ Set.pi Set.univ (fun _ => K) := by
    intro j _
    by_cases h : j = i
    · simpa [u, h] using hz
    · simpa [u, h] using hv j trivial
  have hm : vand u ≤ vand v := hmax hu
  have he : remVand u i = remVand v i := by
    unfold remVand
    apply prod_congr rfl
    intro j hj
    apply prod_congr rfl
    intro k hk
    simp [u, ne_of_mem_erase hj, ne_of_mem_erase hk]
  have hr : 0 < remVand v i := by
    apply prod_pos
    intro j _
    exact prod_pos fun k hk => norm_pos_iff.mpr (sub_ne_zero.mpr
      (hvi.ne (ne_of_mem_erase (mem_of_mem_erase hk)).symm))
  have hu' : (∏ j ∈ univ.erase i, ‖u i - u j‖) = ∏ j ∈ univ.erase i, ‖z - v j‖ := by
    apply prod_congr rfl
    intro j hj
    simp [u, ne_of_mem_erase hj]
  rw [vand_factor u i, vand_factor v i, he, hu'] at hm
  exact le_of_sq_le_sq (le_of_mul_le_mul_right hm hr)
    (prod_nonneg fun _ _ => norm_nonneg _)

theorem fekete_bound {K : Set ℂ} (hc : IsCompact K) (hi : K.Infinite)
    {t : ℝ} (ht : 0 < t)
    (hbad : ∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
      ∃ z ∈ K, t ^ p.natDegree ≤ ‖p.eval z‖) (hn : 2 ≤ n) :
    ∃ v : Fin n → ℂ, (∀ i, v i ∈ K) ∧ ∀ (x : ℂ) (δ : ℝ), 0 < δ →
      (∀ y ∈ K, δ ≤ ‖x - y‖) → δ * t ^ (n - 1) ≤ n * ∏ i, ‖x - v i‖ := by
  obtain ⟨v, hvi, hv, he⟩ := extremal hc hi n
  have hd (i : Fin n) : t ^ (n - 1) ≤ ∏ j ∈ univ.erase i, ‖v i - v j‖ := by
    let q : ℂ[X] := ∏ j ∈ univ.erase i, (X - C (v j))
    have hq : q.natDegree = n - 1 := by
      unfold q
      rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
      simp
    obtain ⟨z, hz, hh⟩ := hbad q (monic_prod_X_sub_C _ _) (by omega)
    rw [hq] at hh
    exact le_trans (by simpa [q, eval_prod, norm_prod] using hh) (he i z hz)
  refine ⟨v, hv, ?_⟩
  intro x δ hδ hx
  have hvx (i : Fin n) : x ≠ v i := sub_ne_zero.mp
    (norm_pos_iff.mp (hδ.trans_le (hx _ (hv i))))
  have hb (i : Fin n) : ‖(Lagrange.basis univ v i).eval x‖ * (δ * t ^ (n - 1)) ≤
      ∏ j, ‖x - v j‖ := by
    rw [Lagrange.eval_basis_not_at_node (mem_univ i) (hvx i), Lagrange.eval_nodal,
      Lagrange.nodalWeight, norm_mul, norm_mul, norm_inv, norm_prod, norm_prod]
    simp only [norm_inv, prod_inv_distrib]
    rw [mul_assoc]
    apply mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _)
    rw [← mul_inv, inv_mul_le_iff₀ (mul_pos ((pow_pos ht _).trans_le (hd i))
      (hδ.trans_le (hx _ (hv i)))), mul_one, mul_comm δ]
    exact mul_le_mul (hd i) (hx _ (hv i)) hδ.le ((pow_pos ht _).trans_le (hd i)).le
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have heval := congrArg (eval x) (Lagrange.sum_basis hvi.injOn
    (univ_nonempty : (univ : Finset (Fin n)).Nonempty))
  rw [eval_finsetSum, eval_one] at heval
  have hs := norm_sum_le univ (fun i => (Lagrange.basis univ v i).eval x)
  rw [heval, norm_one] at hs
  calc
    _ ≤ (∑ i, ‖(Lagrange.basis univ v i).eval x‖) * (δ * t ^ (n - 1)) :=
      le_mul_of_one_le_left (by positivity) hs
    _ ≤ _ := by
      rw [Finset.sum_mul]
      simpa using sum_le_sum (s := univ) (fun i _ => hb i)

open Polynomial Filter Finset

theorem capacityLE_finite {K : Set ℂ} (h : K.Finite) {s : ℝ} (hs : 0 ≤ s) :
    CapacityLE K s := by
  intro t ht
  classical
  let q := ∏ z ∈ h.toFinset, (X - C z)
  have hq : q.Monic := monic_prod_X_sub_C _ _
  refine ⟨X * q, monic_X.mul hq, by rw [natDegree_X_mul hq.ne_zero]; omega, ?_⟩
  intro z hz
  have he : q.eval z = 0 := by
    unfold q
    rw [eval_prod]
    exact prod_eq_zero (h.mem_toFinset.mpr hz) (by simp)
  rw [eval_mul, he, mul_zero, norm_zero]
  exact pow_pos (hs.trans_lt ht) _

theorem select_power {m : ℕ} (hm : 0 < m) {δ s t : ℝ}
    (hδ : 0 < δ) (hs : 0 ≤ s) (ht : s < t) :
    ∃ k : ℕ, 2 ≤ m * k ∧ ((m * k : ℕ) : ℝ) * s ^ (m * k) < δ * t ^ (m * k - 1) := by
  have ht0 := hs.trans_lt ht
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  have hρ := pow_lt_one₀ (div_nonneg hs ht0.le) ((div_lt_one ht0).mpr ht) hm.ne'
  have hlim := tendsto_self_mul_const_pow_of_lt_one (by positivity) hρ
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (m * t) by positivity)))).exists
  change (k : ℝ) * ((s / t) ^ m) ^ k < δ / (m * t) at h
  have hn : 2 ≤ m * k := hk.trans (Nat.le_mul_of_pos_left _ hm)
  refine ⟨k, hn, ?_⟩
  rw [← pow_mul, div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ ht0.le
  rw [mul_assoc δ, ← pow_succ, Nat.sub_add_cancel (by omega), Nat.cast_mul]
  linarith

end
end AnalyticTools
