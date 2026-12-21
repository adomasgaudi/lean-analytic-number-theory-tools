import AnalyticTools.CertifiedArithmetic.PolyValue

namespace CertCheck

open Polynomial

noncomputable def hornerC (hs : List ℚ) (z : ℂ) : ℂ := hs.foldr (fun (h : ℚ) (acc : ℂ) => (h : ℂ) + z * acc) 0

theorem aeval_poly_cons (a : ℤ) (xs : List ℤ) (z : ℂ) :
    aeval z (Schur.poly (a :: xs)) = a + z * aeval z (Schur.poly xs) := by
  simp [Schur.poly]

theorem aeval_poly_scaled : ∀ (ks : List ℤ) (hs : List ℚ),
    ks.map (fun k : ℤ => (k : ℚ)) = hs.map (fun q => 200000000 * q) → ∀ z : ℂ,
    aeval z (Schur.poly ks) = 200000000 * hornerC hs z
  | [], [], _, z => by simp [Schur.poly, hornerC]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | k :: ks, q :: hs, h, z => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [aeval_poly_cons, aeval_poly_scaled ks hs h.2 z]
    have hk := congrArg (fun x : ℚ => (x : ℂ)) h.1
    push_cast at hk
    simp only [hornerC, List.foldr_cons]
    rw [hk]
    ring

theorem sum_horner : ∀ (hs : List ℚ) (k : ℕ) (z : ℂ),
    ∑ i ∈ Finset.range hs.length, ((hs[i]?.getD 0 : ℚ) : ℂ) * z ^ (i + k) = z ^ k * hornerC hs z
  | [], k, z => by simp [hornerC]
  | q :: hs, k, z => by
    rw [List.length_cons, Finset.sum_range_succ']
    have ih := sum_horner hs (k + 1) z
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, zero_add]
    simp only [hornerC, List.foldr_cons] at ih ⊢
    rw [show (fun i => ((hs[i]?.getD 0 : ℚ) : ℂ) * z ^ (i + 1 + k)) =
        (fun i => ((hs[i]?.getD 0 : ℚ) : ℂ) * z ^ (i + (k + 1))) by
      funext i; rw [Nat.add_right_comm, Nat.add_assoc]]
    rw [ih]
    ring

end CertCheck
