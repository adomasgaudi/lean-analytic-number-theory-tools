import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Branch of `√((z - a)(z - b))` off the cut joining `a` and `b`, and products of such branches. -/

namespace AnalyticTools

open Polynomial
noncomputable section

def pairCut (a b u : ℂ) : Set ℂ :=
  {z | z = b ∨ u * (z - a) / (z - b) ∉ Complex.slitPlane}

private theorem sqrt_sq (x : ℂ) : x.sqrt ^ 2 = x := by
  simpa only [Complex.sqrt, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow x (n := 2) (by decide)

def pairBranch (a b u z : ℂ) : ℂ :=
  (z - b) * Complex.sqrt (u * (z - a) / (z - b)) * Complex.sqrt u⁻¹

theorem pairBranch_sq {a b u z : ℂ} (hu : u ≠ 0) (hz : z ∉ pairCut a b u) :
    pairBranch a b u z ^ 2 = (z - a) * (z - b) := by
  have hb : z - b ≠ 0 := sub_ne_zero.mpr fun h => hz (.inl h)
  rw [pairBranch, mul_pow, mul_pow, sqrt_sq, sqrt_sq]
  field_simp

theorem pairBranch_diff {a b u z : ℂ} (hz : z ∉ pairCut a b u) :
    DifferentiableAt ℂ (pairBranch a b u) z := by
  have hb : z - b ≠ 0 := sub_ne_zero.mpr fun h => hz (.inl h)
  have hr : u * (z - a) / (z - b) ∈ Complex.slitPlane :=
    Classical.byContradiction fun h => hz (.inr h)
  let f := fun w : ℂ => u * (w - a) / (w - b)
  have hd : DifferentiableAt ℂ f z := by
    unfold f
    fun_prop (disch := assumption)
  have hs : DifferentiableAt ℂ (fun w => Complex.sqrt (f w)) z :=
    (Complex.differentiableAt_sqrt (z := f z) hr).comp z hd
  change DifferentiableAt ℂ (fun w => (w - b) * Complex.sqrt (f w) * Complex.sqrt u⁻¹) z
  exact ((show DifferentiableAt ℂ (fun w : ℂ => w - b) z by fun_prop).mul hs).mul_const _

structure Pairing (D : ℤ[X]) (E : Set ℂ) where
  n : ℕ
  a : Fin n → ℂ
  b : Fin n → ℂ
  u : Fin n → ℂ
  phase : ∀ i, u i ≠ 0
  cuts : ∀ i, pairCut (a i) (b i) (u i) ⊆ E
  factors : ∀ z : ℂ, aeval z D = ∏ i, (z - a i) * (z - b i)

theorem Pairing.branch {D : ℤ[X]} {E : Set ℂ} (p : Pairing D E) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Eᶜ ∧ ∀ z ∈ Eᶜ, F z ^ 2 = aeval z D := by
  refine ⟨fun z => ∏ i, pairBranch (p.a i) (p.b i) (p.u i) z, ?_, ?_⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_finsetProd
    exact fun i _ => pairBranch_diff fun h => hz (p.cuts i h)
  · intro z hz
    rw [← Finset.prod_pow, p.factors]
    exact Finset.prod_congr rfl fun i _ => pairBranch_sq (p.phase i) fun h => hz (p.cuts i h)

open Set Metric
open scoped Topology

theorem pairCut_closed (a b u : ℂ) : IsClosed (pairCut a b u) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hn : z ≠ b := fun he => hz (.inl he)
  have he : u * (z - a) / (z - b) ∈ Complex.slitPlane :=
    Classical.byContradiction fun h => hz (.inr h)
  have hc : ContinuousAt (fun w : ℂ => u * (w - a) / (w - b)) z := by
    fun_prop (disch := exact sub_ne_zero.mpr hn)
  have hu := hc.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds he)
  filter_upwards [hu, isOpen_compl_singleton.mem_nhds (show z ∈ ({b} : Set ℂ)ᶜ from hn)] with w hw hne
  exact fun h => h.elim hne (fun hf => hf hw)

end

end AnalyticTools
