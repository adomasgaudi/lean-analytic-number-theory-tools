import AnalyticTools.Capacity.Haliste
import AnalyticTools.SlitDisc.Rays
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Disjoint arcs of the unit circle with prescribed gaps. -/

namespace AnalyticTools

open Real
noncomputable section

def prune (gs : List ℝ) : List ℝ :=
  let xs := gs.filter (· != 0)
  if xs = [] then [0] else xs

theorem prune_sum (gs : List ℝ) : (prune gs).sum = gs.sum := by
  have he : (gs.filter (· != 0)).sum = gs.sum := by
    induction gs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : x = 0 <;> simp [h, ih]
  unfold prune
  dsimp only
  split
  · rename_i h
    rw [h] at he
    simpa using he
  · exact he

structure GapChart (gs : List ℝ) where
  nonempty : 1 ≤ gs.length
  nonneg : ∀ t ∈ gs, 0 ≤ t
  start : Fin ((prune gs).length + 1) → ℝ
  span : start (Fin.last _) = start 0 + 1
  sep : ∀ i : Fin (prune gs).length, start i.castSucc + (prune gs).get i ≤ start i.succ

namespace GapChart

variable {gs : List ℝ} (g : GapChart gs)

abbrev J (_g : GapChart gs) := (prune gs).length

theorem pos : 1 ≤ g.J := by
  unfold J prune
  dsimp only
  split
  · simp
  · rename_i h
    exact List.length_pos_iff.mpr h

theorem count : g.J ≤ gs.length := by
  unfold J prune
  dsimp only
  split
  · exact g.nonempty
  · exact List.length_filter_le _ _

theorem width_pos (hn : 1 < g.J) (i : Fin g.J) : 0 < (prune gs).get i := by
  have hm := List.get_mem (prune gs) i
  have hw : ∀ x ∈ prune gs, 0 < x := by
    unfold J at hn
    unfold prune at hn ⊢
    dsimp only at hn ⊢
    split
    · rename_i he
      simp [he] at hn
    intro x hx
    obtain ⟨hx, hne⟩ := List.mem_filter.mp hx
    exact lt_of_le_of_ne (g.nonneg x hx) (Ne.symm (by simpa using hne))
  exact hw _ hm

def t (i : Fin g.J) : ℝ := 2 * π * (g.start i.castSucc + (prune gs).get i)

def len (i : Fin g.J) : ℝ := 2 * π * (g.start i.succ - g.start i.castSucc - (prune gs).get i)

theorem len_nonneg (i : Fin g.J) : 0 ≤ g.len i :=
  mul_nonneg (by positivity) (by have h := g.sep i; unfold J at *; linarith)

theorem total : ∑ i, g.len i = 2 * π * (1 - gs.sum) := by
  have he : (∑ i : Fin g.J, g.start i.succ) - (∑ i : Fin g.J, g.start i.castSucc) = 1 := by
    have h := (Fin.sum_univ_succ g.start).symm.trans (Fin.sum_univ_castSucc g.start)
    unfold J
    linarith [g.span]
  have hw : ∑ i : Fin g.J, (prune gs).get i = gs.sum := by
    rw [← List.sum_ofFn, List.ofFn_get, prune_sum]
  unfold len
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, he, hw]

theorem arc_end (i : Fin g.J) : g.t i + g.len i = 2 * π * g.start i.succ := by
  unfold t len
  ring

private theorem disjoint_of_lt {i j : Fin g.J} (h : i < j) :
    Disjoint (arc (g.t i) (g.len i)) (arc (g.t j) (g.len j)) := by
  have hn : 1 < g.J := by omega
  have hm : Monotone g.start := Fin.monotone_iff_le_succ.mpr fun k =>
    (le_add_of_nonneg_right (g.width_pos hn k).le).trans (g.sep k)
  have hp := mul_pos two_pos pi_pos
  have ht (k : Fin g.J) : 2 * π * g.start k.castSucc < g.t k :=
    mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (g.width_pos hn k)) hp
  apply Set.disjoint_left.mpr
  rintro z ⟨u, ⟨hu, hu'⟩, rfl⟩ ⟨v, ⟨hv, hv'⟩, he⟩
  rw [g.arc_end] at hu' hv'
  have huv : u < v := lt_of_le_of_lt (hu'.trans (mul_le_mul_of_nonneg_left
    (hm (show i.succ ≤ j.castSucc from h)) hp.le)) ((ht j).trans_le hv)
  have h0 := (mul_le_mul_of_nonneg_left (hm (Fin.zero_le i.castSucc)) hp.le).trans_lt
    ((ht i).trans_le hu)
  have h1 := hv'.trans (mul_le_mul_of_nonneg_left (hm (Fin.le_last j.succ)) hp.le)
  rw [g.span] at h1
  have heq : Circle.exp u = Circle.exp v := Subtype.ext he
  exact huv.ne (Circle.exp_injOn_Icc (a := u) (b := v) (by linarith)
    ⟨le_rfl, huv.le⟩ ⟨huv.le, le_rfl⟩ heq)

theorem disjoint : Pairwise (fun i j => Disjoint (arc (g.t i) (g.len i)) (arc (g.t j) (g.len j))) := by
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact g.disjoint_of_lt h
  · exact (g.disjoint_of_lt h).symm

def image : Set ℂ := ⋃ i, arc (g.t i) (g.len i)

theorem norm_eq_one {z : ℂ} (hz : z ∈ g.image) : ‖z‖ = 1 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  exact arc_norm hi

private theorem prune_nonneg (hn : ∀ t ∈ gs, 0 ≤ t) : ∀ x ∈ prune gs, 0 ≤ x := by
  unfold prune
  dsimp only
  split
  · simp
  · exact fun x hx => hn x (List.mem_filter.mp hx).1

private theorem start_mono : Monotone g.start :=
  Fin.monotone_iff_le_succ.mpr fun i =>
    (le_add_of_nonneg_right (prune_nonneg g.nonneg _ (List.get_mem _ i))).trans (g.sep i)

private theorem lift_turn {z : ℂ} (hz : ‖z‖ = 1) (a : ℝ) :
    ∃ u : ℝ, a < u ∧ u ≤ a + 1 ∧ z = Complex.exp (((2 * π * u : ℝ) : ℂ) * Complex.I) := by
  have hp := mul_pos two_pos pi_pos
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc hp z.arg (2 * π * a)
  rw [zsmul_eq_mul] at hk
  let v := z.arg - k * (2 * π)
  refine ⟨v / (2 * π), (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact hk.1),
    (div_le_iff₀ hp).mpr (by rw [mul_comm, mul_add, mul_one]; exact hk.2), ?_⟩
  rw [mul_div_cancel₀ _ hp.ne']
  have he : z = Complex.exp (z.arg * Complex.I) := by
    simpa [hz] using (Complex.norm_mul_exp_arg_mul_I z).symm
  calc
    _ = _ := he
    _ = _ := by
      apply Complex.exp_eq_exp_iff_exists_int.mpr
      exact ⟨k, by unfold v; push_cast; ring⟩

private theorem covers {u : ℝ} (hu : g.start 0 < u) (hv : u ≤ g.start 0 + 1) :
    ∃ i : Fin g.J, g.start i.castSucc < u ∧ u ≤ g.start i.succ := by
  rw [← g.span] at hv
  suffices hh : ∀ j, u ≤ g.start j → ∃ i : Fin g.J, g.start i.castSucc < u ∧ u ≤ g.start i.succ
    from hh _ hv
  intro j
  induction j using Fin.induction with
  | zero => exact fun h => (hu.not_ge h).elim
  | succ i ih =>
    intro h
    rcases lt_or_ge (g.start i.castSucc) u with he | he
    · exact ⟨i, he, h⟩
    · exact ih he

theorem notMem_iff {z : ℂ} (hz : ‖z‖ = 1) :
    z ∉ g.image ↔ ∃ u : ℝ, z = rayPoint u ∧
      ∃ i : Fin (prune gs).length, g.start i.castSucc < u ∧ u < g.start i.castSucc + (prune gs).get i := by
  have hp := mul_pos two_pos pi_pos
  constructor
  · intro hn
    obtain ⟨u, hu, hv, he⟩ := lift_turn hz (g.start 0)
    obtain ⟨i, hi, hi'⟩ := g.covers hu hv
    refine ⟨u, he, i, hi, ?_⟩
    by_contra! h
    apply hn
    apply Set.mem_iUnion.mpr
    refine ⟨i, 2 * π * u, ⟨mul_le_mul_of_nonneg_left h hp.le, ?_⟩, he⟩
    rw [g.arc_end]
    exact mul_le_mul_of_nonneg_left hi' hp.le
  · rintro ⟨u, rfl, i, hl, hr⟩ hmem
    obtain ⟨j, v, ⟨hv, hv'⟩, he⟩ := Set.mem_iUnion.mp hmem
    rw [g.arc_end] at hv'
    have hm := g.start_mono
    have hu0 := (hm (Fin.zero_le i.castSucc)).trans_lt hl
    have hu1 := (hr.trans_le (g.sep i)).trans_le (hm (Fin.le_last i.succ))
    rw [g.span] at hu1
    have hv1 := hv'.trans (mul_le_mul_of_nonneg_left (hm (Fin.le_last j.succ)) hp.le)
    rw [g.span] at hv1
    have hw := prune_nonneg g.nonneg _ (List.get_mem _ j)
    unfold t at hv
    have hv0 := (mul_le_mul_of_nonneg_left
      ((hm (Fin.zero_le j.castSucc)).trans (le_add_of_nonneg_right hw)) hp.le).trans hv
    have heq : Circle.exp (2 * π * u) = Circle.exp v := Subtype.ext he
    have h0 := mul_lt_mul_of_pos_left hu0 hp
    have h1 := mul_lt_mul_of_pos_left hu1 hp
    have eq : 2 * π * u = v := by
      rcases le_total (2 * π * u) v with h | h
      · exact Circle.exp_injOn_Icc (a := 2 * π * u) (b := v) (by linarith)
          ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ heq
      · exact Circle.exp_injOn_Icc (a := v) (b := 2 * π * u) (by linarith)
          ⟨h, le_rfl⟩ ⟨le_rfl, h⟩ heq
    rw [← eq] at hv hv'
    have hv2 := (mul_le_mul_iff_right₀ hp).mp hv
    have hv3 := (mul_le_mul_iff_right₀ hp).mp hv'
    rcases lt_trichotomy j i with h | h | h
    · exact hl.not_ge (hv3.trans (hm (show j.succ ≤ i.castSucc from h)))
    · subst j
      exact hr.not_ge hv2
    · exact hr.not_ge (((g.sep i).trans (hm (show i.succ ≤ j.castSucc from h))).trans
        ((le_add_of_nonneg_right hw).trans hv2))

end GapChart

structure Placed (x y : ℝ) (gs : List ℝ) where
  starts : Fin gs.length → ℝ
  lower : ∀ i, x ≤ starts i
  upper : ∀ i, starts i + gs.get i ≤ y
  sep : ∀ i j, i < j → starts i + gs.get i ≤ starts j

namespace Placed
variable {x y u : ℝ} {gs : List ℝ}

def nil (x y : ℝ) : Placed x y [] :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

def extend (p : Placed u y gs) (h : x ≤ u) : Placed x y gs :=
  ⟨p.starts, fun i => h.trans (p.lower i), p.upper, p.sep⟩

def cons (p : Placed u y gs) (h : x ≤ u) (hu : u ≤ y) {d : ℝ} (hd : x + d ≤ u) :
    Placed x y (d :: gs) where
  starts := Fin.cons x p.starts
  lower i := by
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact h.trans (p.lower i)
  upper i := by
    cases i using Fin.cases with
    | zero => exact hd.trans hu
    | succ i => exact p.upper i
  sep i j hij := by
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_lt_zero i.val hij)
    | succ j =>
      cases i using Fin.cases with
      | zero => exact hd.trans (p.lower j)
      | succ i => exact p.sep i j (Fin.succ_lt_succ_iff.mp hij)

def Hole (p : Placed x y gs) (a : ℝ) : Prop :=
  ∃ i, p.starts i < a ∧ a < p.starts i + gs.get i

@[simp] theorem hole_extend (p : Placed u y gs) (h : x ≤ u) (a : ℝ) :
    (p.extend h).Hole a ↔ p.Hole a := Iff.rfl

@[simp] theorem hole_cons (p : Placed u y gs) (h : x ≤ u) (hu : u ≤ y) {d : ℝ}
    (hd : x + d ≤ u) (a : ℝ) : (p.cons h hu hd).Hole a ↔ (x < a ∧ a < x + d) ∨ p.Hole a := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨i, hi⟩
  · rintro (ha | ⟨i, hi⟩)
    · exact ⟨0, ha⟩
    · exact ⟨i.succ, hi⟩

@[simp] theorem hole_nil (p : Placed x y []) (a : ℝ) : ¬p.Hole a := by
  rintro ⟨i, _⟩
  exact i.elim0

def prependWithHole (p : Placed u y (gs.filter (· != 0))) (h : x ≤ u) (hu : u ≤ y)
    {d : ℝ} (hd : x + d ≤ u) :
    {q : Placed x y ((d :: gs).filter (· != 0)) //
      ∀ a, q.Hole a ↔ (x < a ∧ a < x + d) ∨ p.Hole a} := by
  rw [List.filter_cons]
  by_cases he : (d != 0) = true
  · rw [if_pos he]
    exact ⟨p.cons h hu hd, fun _ => hole_cons _ _ _ _ _⟩
  · rw [if_neg he]
    have hz : d = 0 := by simpa using he
    refine ⟨p.extend h, fun a => ?_⟩
    rw [hole_extend, hz, add_zero, or_iff_right (fun ha => ha.1.not_ge ha.2.le)]

def prepend (p : Placed u y (gs.filter (· != 0))) (h : x ≤ u) (hu : u ≤ y)
    {d : ℝ} (hd : x + d ≤ u) : Placed x y ((d :: gs).filter (· != 0)) :=
  (p.prependWithHole h hu hd).1

@[simp] theorem hole_prepend (p : Placed u y (gs.filter (· != 0))) (h : x ≤ u) (hu : u ≤ y)
    {d : ℝ} (hd : x + d ≤ u) (a : ℝ) :
    (p.prepend h hu hd).Hole a ↔ (x < a ∧ a < x + d) ∨ p.Hole a :=
  (p.prependWithHole h hu hd).2 a

def retainWithHole (p : Placed x (x + 1) (gs.filter (· != 0))) :
    {q : Placed x (x + 1) (prune gs) // ∀ a, q.Hole a ↔ p.Hole a} := by
  unfold prune
  dsimp only
  by_cases h : gs.filter (· != 0) = []
  · rw [if_pos h]
    refine ⟨(nil x (x + 1)).cons le_rfl (by linarith) (by linarith), fun a => ?_⟩
    have hne : ¬p.Hole a := by
      rintro ⟨i, _⟩
      have := i.isLt
      simp [h] at this
    rw [hole_cons]
    simp [hne]
    <;> exact le_of_lt
  · rw [if_neg h]
    exact ⟨p, fun _ => Iff.rfl⟩

def retain (p : Placed x (x + 1) (gs.filter (· != 0))) : Placed x (x + 1) (prune gs) :=
  p.retainWithHole.1

@[simp] theorem hole_retain (p : Placed x (x + 1) (gs.filter (· != 0))) (a : ℝ) :
    p.retain.Hole a ↔ p.Hole a := p.retainWithHole.2 a

def chart (p : Placed x (x + 1) (prune gs)) (hne : 1 ≤ gs.length)
    (hn : ∀ t ∈ gs, 0 ≤ t) : GapChart gs := by
  have hp : 0 < (prune gs).length := by
    unfold prune
    dsimp only
    split
    · simp
    · rename_i h
      exact List.length_pos_iff.mpr h
  letI : NeZero (prune gs).length := ⟨hp.ne'⟩
  refine ⟨hne, hn, Fin.snoc p.starts (p.starts 0 + 1), ?_, ?_⟩
  · rw [Fin.snoc_last, Fin.snoc_apply_zero]
  intro i
  rw [Fin.snoc_castSucc]
  cases he : i.succ using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact (p.upper i).trans (add_le_add_left (p.lower 0) 1)
  | cast j =>
    rw [Fin.snoc_castSucc]
    exact p.sep i j (by
      have hv := congrArg Fin.val he
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      exact Nat.lt_of_succ_le hv.le)

theorem hole_chart (p : Placed x (x + 1) (prune gs)) (hne : 1 ≤ gs.length)
    (hn : ∀ t ∈ gs, 0 ≤ t) (a : ℝ) :
    (∃ i : Fin (prune gs).length, (p.chart hne hn).start i.castSucc < a ∧
      a < (p.chart hne hn).start i.castSucc + (prune gs).get i) ↔ p.Hole a := by
  simp only [chart, Fin.snoc_castSucc, Hole]

end Placed

end

end AnalyticTools
