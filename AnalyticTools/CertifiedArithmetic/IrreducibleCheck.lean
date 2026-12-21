import AnalyticTools.CertifiedArithmetic.FiniteFactors

namespace CertCheck

open CertCheck Polynomial FiniteFactors

section Arith
variable {q : ℕ}

def trim (as : List (ZMod q)) : List (ZMod q) :=
  (as.reverse.dropWhile (· == 0)).reverse

def powN (x : ZMod q) : ℕ → ZMod q
  | 0 => 1
  | n + 1 => x * powN x n

def divmod (f : List (ZMod q)) : ℕ → List (ZMod q) → List (ZMod q) × List (ZMod q)
  | 0, a => ([], a)
  | n + 1, a =>
    let a := trim a
    if a.length < f.length then ([], a) else
      let t := a.getD (a.length - 1) 0 * powN (f.getD (f.length - 1) 0) (q - 2)
      let m := List.replicate (a.length - f.length) 0 ++ [t]
      let (qu, r) := divmod f n (add a (mul (m.map (- ·)) f))
      (add qu m, r)

def xgcd : ℕ → List (ZMod q) → List (ZMod q) → List (ZMod q) → List (ZMod q) →
    List (ZMod q) → List (ZMod q) → List (ZMod q) × List (ZMod q) × List (ZMod q)
  | 0, r₀, s₀, t₀, _, _, _ => (r₀, s₀, t₀)
  | n + 1, r₀, s₀, t₀, r₁, s₁, t₁ =>
    if (trim r₁).isEmpty then (r₀, s₀, t₀) else
      let (qu, r) := divmod (trim r₁) (r₀.length + 1) r₀
      let nq := qu.map (- ·)
      xgcd n r₁ s₁ t₁ r (add s₀ (mul nq s₁)) (add t₀ (mul nq t₁))

def genSteps (f : List (ZMod q)) (d : ℕ) : ℕ → ℕ → List (ZMod q) → List (Step q)
  | 0, _, _ => []
  | n + 1, i, a =>
    let (qu, r) := divmod f (q * a.length + 1) (pow a q)
    let (g, s, t) := xgcd (f.length + 1) f [1] [] (add r [0, -1]) [] [1]
    let c := powN ((trim g).getD 0 0) (q - 2)
    let st := if i + 1 ∣ d ∧ i + 1 ≠ d then (s.map (c * ·), t.map (c * ·)) else ([], [])
    ⟨r, qu, st.1, st.2⟩ :: genSteps f d n (i + 1) r
end Arith

def factorOK (q : ℕ) (f : List (ZMod q)) : Bool :=
  f.getD (f.length - 1) 0 != 0 &&
    if f.length = 2 then f.getD 1 0 == 1 else
      decide (0 < f.length - 1) &&
        let ss := genSteps f (f.length - 1) (f.length - 1) 0 [0, 1]
        decide (ss.length = f.length - 1) && checkSteps q (f.length - 1) 0 f [0, 1] ss

theorem factorOK_sound {q : ℕ} [Fact q.Prime] {f : List (ZMod q)} (h : factorOK q f = true) :
    f.getD (f.length - 1) 0 ≠ 0 ∧ Irreducible (poly f) := by
  simp only [factorOK, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, ?_⟩
  split at h
  · rename_i hl
    match f, hl with
    | [a, b], _ =>
      have hb : b = 1 := by simpa using h.2
      subst hb
      exact irreducible_linear a
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact irreducible_of_steps f h.1 h.2.1 _ h.2.2.1 h.2.2.2

structure ModCert where
  q : ℕ
  unit : ℕ
  fs : List (List ℕ)

def ModCert.factors (m : ModCert) : List (List (ZMod m.q)) := m.fs.map (·.map (↑))

def modOK (as : List ℤ) (m : ModCert) : Bool :=
  decide (Nat.Prime m.q) && (m.unit : ZMod m.q) != 0 &&
    (as.getD (as.length - 1) 0 : ZMod m.q) != 0 && m.factors.all (factorOK m.q) &&
    equal (as.map (Int.castRingHom (ZMod m.q))) (mul [(m.unit : ZMod m.q)] (product m.factors))

theorem modOK_sound {as : List ℤ} {m : ModCert} (hl : as.getD (as.length - 1) 0 ≠ 0)
    (h : modOK as m = true) : ModDegreePattern (Schur.poly as) (m.fs.map (·.length - 1)) := by
  simp only [modOK, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hu⟩, hlm⟩, hf⟩, he⟩ := h
  haveI : Fact m.q.Prime := ⟨hp⟩
  have := checked_pattern as (m.unit : ZMod m.q) m.factors hl hlm hu
    (fun f hf' => factorOK_sound (hf f hf')) he
  simpa [ModCert.factors, List.map_map, Function.comp_def] using this

def xgcdZ : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0, _, _ => (1, 0)
  | n + 1, x, y => if y = 0 then (1, 0) else
      let (s, t) := xgcdZ n y (x % y); (t, s - (x / y) * t)

def primOK (as : List ℤ) : Bool :=
  (List.range as.length).any fun i => (List.range as.length).any fun j =>
    let x := as.getD i 0; let y := as.getD j 0; let st := xgcdZ 64 x y
    st.1 * x + st.2 * y == 1

theorem primOK_sound {as : List ℤ} (h : primOK as = true) : (Schur.poly as).IsPrimitive := by
  simp only [primOK, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨i, -, j, -, h⟩ := h
  exact integer_primitive_of_coeffs (i := i) (j := j) (by rwa [Schur.coeff_poly, Schur.coeff_poly])

def irrOK (as : List ℤ) (cs : List ModCert) (skip : List ℕ) : Bool :=
  as.getD (as.length - 1) 0 != 0 && decide (0 < as.length - 1) && primOK as && cs.all (modOK as) &&
    (List.range' 1 ((as.length - 1) / 2)).all fun k =>
      decide (k ∈ skip) || cs.any fun m => decide (k ∉ degreeSums (m.fs.map (·.length - 1)))

theorem irr_of_check {as : List ℤ} {cs : List ModCert} {skip : List ℕ}
    (hs : ∀ a b : ℤ[X], Schur.poly as = a * b → a.natDegree ∈ skip → False)
    (h : irrOK as cs skip = true) :
    (Schur.poly as).IsPrimitive ∧ Irreducible ((Schur.poly as).map (algebraMap ℤ ℚ)) := by
  simp only [irrOK, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hl, hd⟩, hp⟩, hm⟩, hk⟩ := h
  have hp' := primOK_sound hp
  have hdeg := Schur.degree_poly hl
  refine ⟨hp', irreducible_of_no_small_factor hp' (by rw [hdeg]; omega) ?_⟩
  intro a b hab hpos hsmall
  rw [hdeg] at hsmall
  rcases hk a.natDegree (List.mem_range'_1.mpr ⟨hpos, by omega⟩) with hsk | ⟨m, hmc, hnot⟩
  · exact hs a b hab hsk
  · exact hnot (modOK_sound hl (hm m hmc) a b hab)

end CertCheck
