import AnalyticTools.MahlerMeasure.Trace

open Polynomial

namespace AnalyticTools.Trace

noncomputable section

def auxProduct {ι : Type*} (s : Finset ι) (Q : ι → ℤ[X]) (n : ι → ℕ)
    (N : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((N : ℂ) * z) * ∏ j ∈ s, evalAux (Q j) z ^ n j

structure CircleCaps {ι : Type*} (s : Finset ι) (Q : ι → ℤ[X]) (n : ι → ℕ)
    (N : ℕ) (T F B : ℝ) : Prop where
  inner : ∀ z, ‖z‖ = 1 → ‖auxProduct s Q n N z‖ ≤ Real.exp ((N : ℝ) * F)
  outer : ∀ z, ‖z‖ = Real.exp T → ‖auxProduct s Q n N z‖ ≤ Real.exp ((N : ℝ) * B)

variable {ι : Type*} {s : Finset ι} {Q : ι → ℤ[X]} {n : ι → ℕ} {N : ℕ}

private theorem auxProduct_ne_zero {z : ℂ} (hne : ∀ j ∈ s, evalAux (Q j) z ≠ 0) :
    auxProduct s Q n N z ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (hne j hj))

private theorem log_norm_auxProduct {z : ℂ} (hne : ∀ j ∈ s, evalAux (Q j) z ≠ 0) :
    Real.log ‖auxProduct s Q n N z‖ =
      (N : ℝ) * z.re + ∑ j ∈ s, (n j : ℝ) * Real.log ‖evalAux (Q j) z‖ := by
  have hp : ∀ j ∈ s, evalAux (Q j) z ^ n j ≠ 0 := fun j hj => pow_ne_zero _ (hne j hj)
  rw [auxProduct, norm_mul, Complex.norm_exp, Real.log_mul (Real.exp_ne_zero _)
    (norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mpr hp)), Real.log_exp, norm_prod,
    Real.log_prod fun j hj => norm_ne_zero_iff.mpr (hp j hj)]
  simp [Complex.mul_re, Real.log_pow]

theorem norm_cap_of_log_cap (hn : ∀ j ∈ s, 0 < n j) {z : ℂ} {M : ℝ}
    (hlog : (∀ j ∈ s, evalAux (Q j) z ≠ 0) →
      (N : ℝ) * z.re + ∑ j ∈ s, (n j : ℝ) * Real.log ‖evalAux (Q j) z‖ ≤ (N : ℝ) * M) :
    ‖auxProduct s Q n N z‖ ≤ Real.exp ((N : ℝ) * M) := by
  by_cases h : ∀ j ∈ s, evalAux (Q j) z ≠ 0
  · rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (auxProduct_ne_zero h)), log_norm_auxProduct h]
    exact hlog h
  push Not at h
  obtain ⟨j, hj, hj0⟩ := h
  rw [auxProduct, Finset.prod_eq_zero hj (by rw [hj0, zero_pow (hn j hj).ne']), mul_zero, norm_zero]
  exact (Real.exp_pos _).le

theorem signed_sum_bound {T F B : ℝ} (hN : 0 < N) (hT : 0 < T)
    (caps : CircleCaps s Q n N T F B) {P : ℤ[X]} (hm : P.Monic) (hc : NoCircleRoot P)
    (m : ℕ) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hr : ∀ a ∈ rts P, ‖a‖ ^ m ≤ Real.exp T)
    (hne : ∀ j ∈ s, ∀ a ∈ rts P, evalAux (Q j) ((η : ℂ) * a ^ m) ≠ 0) :
    (η : ℝ) * ((rts P).map (fun a => a ^ m)).sum.re ≤
      (P.natDegree : ℝ) * F + (B - F) / T * ((m : ℝ) * logMahler P) := by
  have hn (a : ℂ) : ‖(η : ℂ) * a ^ m‖ = ‖a‖ ^ m := by rcases hη with rfl | rfl <;> simp [norm_pow]

  let L := (rts P).toList
  let a : Fin L.length → ℂ := fun i => L[i.1]
  have ha (i : Fin L.length) : a i ∈ rts P := Multiset.mem_toList.mp (List.getElem_mem i.isLt)
  have hsum {K : Type} [AddCommMonoid K] (f : ℂ → K) : ∑ i, f (a i) = ((rts P).map f).sum := by
    rw [Fin.sum_univ_fun_getElem L f]; simp [L]

  have htotal := Finset.sum_le_sum (s := Finset.univ) fun i _ => by
    have h := Real.log_le_log (norm_pos_iff.mpr (auxProduct_ne_zero fun j hj => hne j hj _ (ha i)))
      (norm_le_of_circle_caps (f := auxProduct s Q n N) (by unfold auxProduct evalAux; fun_prop) hT
        caps.inner caps.outer (z := (η : ℂ) * a i ^ m) (by rw [hn]; exact hr _ (ha i)))
    rwa [log_norm_auxProduct fun j hj => hne j hj _ (ha i), Real.log_exp] at h

  have haux : 0 ≤ ∑ j ∈ s, ∑ i, (n j : ℝ) * Real.log ‖evalAux (Q j) ((η : ℂ) * a i ^ m)‖ :=
    Finset.sum_nonneg fun j hj => by
      rw [← Finset.mul_sum, hsum fun w => Real.log ‖evalAux (Q j) ((η : ℂ) * w ^ m)‖]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_log_signed_eval_nonneg hm η m (hne j hj))
  have hbase : ∑ i, ((η : ℂ) * a i ^ m).re = (η : ℝ) * ((rts P).map (fun a => a ^ m)).sum.re := by
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
      ← Finset.mul_sum, ← Complex.re_sum]
    rw [hsum (fun a => a ^ m)]
  have hlogs : ∑ i, max 0 (Real.log ‖(η : ℂ) * a i ^ m‖) = (m : ℝ) * logMahler P := by
    rw [hsum fun w => max 0 (Real.log ‖(η : ℂ) * w ^ m‖)]
    simp only [hn, Real.log_pow]
    rw [rts_eq_inside_add_outside hc, Multiset.map_add, Multiset.sum_add, logMahler,
      ← Multiset.sum_map_mul_left, Multiset.map_congr rfl fun a ha => max_eq_left
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (Real.log_nonpos (norm_nonneg a)
          (Multiset.mem_filter.mp ha).2.le)), Multiset.map_congr rfl fun a ha => max_eq_right
        (mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (Multiset.mem_filter.mp ha).2.le))]
    simp

  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  rw [Finset.sum_comm (s := Finset.univ) (t := s), hbase, hlogs] at htotal
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show L.length = P.natDegree by simp [L, card_rts hm]] at htotal
  rw [show (N * B - N * F) / T * (m * logMahler P) = N * ((B - F) / T * (m * logMahler P)) by ring]
    at htotal
  exact le_of_mul_le_mul_left (by linarith) (by exact_mod_cast hN : (0 : ℝ) < N)

theorem normalized_trace_bound {C U F B : ℝ} (hN : 0 < N) (hC : 0 < C) (hU : 0 < U)
    (hFB : F ≤ B) (caps : CircleCaps s Q n N (C * U) F B)
    {P : ℤ[X]} (hm : P.Monic) (hc : NoCircleRoot P) {m : ℕ} (hm0 : 0 < m)
    (hmk : m ≤ kIn P) (hu : (m : ℝ) / P.natDegree ≤ U)
    (hr : ∀ a ∈ rts P, ‖a‖ ≤ Real.exp (C / P.natDegree))
    (hne : ∀ η : ℤ, (η = 1 ∨ η = -1) →
      ∀ j ∈ s, ∀ a ∈ rts P, evalAux (Q j) ((η : ℂ) * a ^ m) ≠ 0) :
    |((rts P).map (fun a => a ^ m)).sum.re| / P.natDegree ≤
      F + (B - F) * (1 - (m : ℝ) / P.natDegree) * ((m : ℝ) / P.natDegree) / U := by
  have hd : (0 : ℝ) < P.natDegree := by exact_mod_cast hm0.trans_le (hmk.trans (kIn_le hm))
  have hr' (a) (ha : a ∈ rts P) : ‖a‖ ^ m ≤ Real.exp (C * U) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hr a ha) _).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu hC.le
  have hM : logMahler P ≤ ((P.natDegree : ℝ) - m) * (C / P.natDegree) := by
    have hsum : logMahler P ≤ (outsideRoots P).card • (C / P.natDegree) := by
      rw [logMahler, ← Multiset.card_map (f := fun a => Real.log ‖a‖)]
      refine Multiset.sum_le_card_nsmul _ _ fun y hy => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
      rw [Real.log_le_iff_le_exp (one_pos.trans (Multiset.mem_filter.mp ha).2)]
      exact hr _ (Multiset.mem_of_mem_filter ha)
    rw [nsmul_eq_mul, card_outsideRoots hm hc, Nat.cast_sub (kIn_le hm)] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_right (by gcongr) (div_nonneg hC.le hd.le))
  have hp := signed_sum_bound hN (mul_pos hC hU) caps hm hc m (Or.inl rfl) hr' (hne 1 (Or.inl rfl))
  have hn := signed_sum_bound hN (mul_pos hC hU) caps hm hc m (Or.inr rfl) hr' (hne (-1) (Or.inr rfl))
  push_cast at hp hn
  rw [div_le_iff₀ hd]
  calc _ ≤ (P.natDegree : ℝ) * F + (B - F) / (C * U) * ((m : ℝ) * logMahler P) :=
        abs_le'.mpr ⟨by linarith, by linarith⟩
    _ ≤ (P.natDegree : ℝ) * F + (B - F) / (C * U) *
        ((m : ℝ) * (((P.natDegree : ℝ) - m) * (C / P.natDegree))) := by
        gcongr
    _ = _ := by field_simp

end
end AnalyticTools.Trace
