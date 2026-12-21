import AnalyticTools.CertifiedArithmetic.BallArith
import AnalyticTools.CertifiedArithmetic.PolyValue

namespace CertCheck

open CertCheck
open scoped ComplexConjugate

local notation "U" => ((Taylor.unit : ℤ) : ℝ)

noncomputable def weightedLogs (ws : Weights) (z : ℂ) : ℝ :=
  (ws.map fun (p, w) => (w : ℝ) * Real.log (‖polyValue p z‖ ^ 2)).sum

namespace Taylor

abbrev FixedPoly.Rep (p : FixedPoly) (vs : List ℝ) : Prop := List.Forall₂ Ball.Holds p vs

noncomputable def horner (ps : List ℝ) (x : ℝ) : ℝ := ps.foldl (fun y a => y * x + a) 0

noncomputable def LogData (ws : List (FixedPoly × ℕ)) (data : List (List ℝ × ℕ)) : Prop :=
  List.Forall₂ (fun (p, k) (q, v) => k = v ∧ FixedPoly.Rep p q) ws data

noncomputable def logTerms (qs : List (List ℝ × ℕ)) (t : ℝ) : ℝ :=
  (qs.map fun (p, w) => (w : ℝ) * Real.log (horner p t)).sum

private noncomputable def ascEval (ps : List ℝ) (x : ℝ) : ℝ := ps.foldr (fun a y => a + x * y) 0

private theorem horner_reverse (ps : List ℝ) (x : ℝ) : horner ps.reverse x = ascEval ps x := by
  simp [horner, ascEval, List.foldl_reverse, mul_comm, add_comm]

private theorem ascEval_add (ps qs : List ℝ) (x : ℝ) :
    ascEval (polyAdd (· + ·) ps qs) x = ascEval ps x + ascEval qs x := by
  induction ps generalizing qs with
  | nil => simp [polyAdd, ascEval]
  | cons p ps ih =>
    cases qs with
    | nil => simp [polyAdd, ascEval]
    | cons q qs =>
      change p + q + x * ascEval (polyAdd (· + ·) ps qs) x = (p + x * ascEval ps x) + (q + x * ascEval qs x)
      rw [ih]; ring

private theorem ascEval_scale (ps : List ℝ) (b x : ℝ) :
    ascEval (ps.map (b*·)) x = b * ascEval ps x := by
  induction ps with
  | nil => simp [ascEval]
  | cons p ps ih =>
    change b * p + x * ascEval (ps.map (b*·)) x = b * (p + x * ascEval ps x)
    rw [ih]; ring

private theorem rep_add {ps qs : FixedPoly} {p q : List ℝ}
    (hp : FixedPoly.Rep ps p) (hq : FixedPoly.Rep qs q) :
    FixedPoly.Rep (polyAdd ballAdd ps qs) (polyAdd (· + ·) p q) := by
  induction hp generalizing qs q with
  | nil => exact hq
  | cons hp _ ih =>
    cases hq with
    | nil => exact List.Forall₂.cons hp ‹List.Forall₂ _ _ _›
    | cons hq hqs => exact List.Forall₂.cons (ball_add hp hq) (ih hqs)

private noncomputable def realCoeffs (p : List ℤ) : List ℝ := p.map (fun k : ℤ => (k : ℝ))

private theorem realCoeffs_add (p q : List ℤ) :
    realCoeffs (polyAdd (· + ·) p q) = polyAdd (· + ·) (realCoeffs p) (realCoeffs q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      simp only [realCoeffs, polyAdd, List.map_cons, Int.cast_add] at ih ⊢
      rw [ih]

private theorem realCoeffs_scale (p : List ℤ) (k : ℤ) :
    realCoeffs (p.map (k*·)) = (realCoeffs p).map ((k : ℝ)*·) := by
  simp only [realCoeffs, List.map_map, Function.comp_def, Int.cast_mul]

private theorem cheb_step (n : Nat) :
    cheb (n + 2) = polyAdd (· + ·) (0 :: (cheb (n + 1)).map (2*·)) ((cheb n).map (-·)) := by
  unfold cheb; rw [chebPair, chebPair]

private theorem unit_char {z : ℂ} (hz : ‖z‖ = 1) : z^2 = (2 * (z.re : ℂ)) * z - 1 := by
  have h := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at h
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith only [h]

theorem cheb_eval {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ n : ℕ, ascEval (realCoeffs (cheb n)) z.re = (z^n).re
  | 0 => by norm_num [cheb, chebPair, realCoeffs, ascEval]
  | 1 => by norm_num [cheb, chebPair, realCoeffs, ascEval]
  | n + 2 => by
    have hrec : z^(n + 2) = (2 * (z.re : ℂ)) * z^(n + 1) - z^n := by
      rw [pow_add z n 2, unit_char hz, pow_succ z n]; ring
    have hshift : ascEval (realCoeffs (0 :: (cheb (n + 1)).map (2*·))) z.re =
        z.re * ascEval (realCoeffs ((cheb (n + 1)).map (2*·))) z.re := by simp [realCoeffs, ascEval]
    rw [cheb_step, realCoeffs_add, ascEval_add, hshift,
      show (cheb n).map (-·) = (cheb n).map ((-1 : ℤ)*·) by simp, realCoeffs_scale, ascEval_scale,
      realCoeffs_scale, ascEval_scale, cheb_eval hz n, cheb_eval hz (n + 1), hrec]
    simp [Complex.mul_re]; ring

private abbrev RealTerms := List (ℝ × ℕ)

private def TermsRep (is : List (Ball × ℕ)) (rs : RealTerms) : Prop :=
  List.Forall₂ (fun (b, i) (a, j) => i=j ∧ Ball.Holds b a) is rs

private noncomputable def harmonicTerms (r : ℝ) (k : ℕ) : List ℤ → RealTerms
  | [] => []
  | a::ps => ((a : ℝ) * r^k, k) :: harmonicTerms r (k + 1) ps

private theorem harmonicsTerms_rep {R : Ball} {r : ℝ} (hr : Ball.Holds R r) (k : ℕ) (ps : List ℤ) :
    TermsRep (harmonicsTerms R k ps) (harmonicTerms r k ps) := by
  induction ps generalizing k with
  | nil => exact List.Forall₂.nil
  | cons a ps ih => exact List.Forall₂.cons ⟨rfl, ball_scale (ball_pow hr k) a⟩ (ih (k + 1))

private noncomputable def realGram (as bs : RealTerms) : RealTerms :=
  as.flatMap fun (a, i) => bs.map fun (b, j) => (a * b, (i - j) + (j - i))

private theorem gram_rep {as bs : List (Ball × ℕ)} {as' bs' : RealTerms}
    (ha : TermsRep as as') (hb : TermsRep bs bs') :
    TermsRep (as.flatMap fun (a, i) => bs.map fun (b, j) => (ballMul a b, (i - j) + (j - i)))
      (realGram as' bs') := by
  have row (a : Ball) (a' : ℝ) (i : ℕ) (h : Ball.Holds a a') :
      TermsRep (bs.map fun (b, j) => (ballMul a b, (i - j) + (j - i)))
        (bs'.map fun (b, j) => (a' * b, (i - j) + (j - i))) := by
    induction hb with
    | nil => exact List.Forall₂.nil
    | @cons b b' bs bs' h' _ ih' =>
      rcases b with ⟨b, j⟩
      rcases b' with ⟨b', j'⟩
      obtain ⟨rfl, h'⟩ := h'
      exact List.Forall₂.cons ⟨rfl, ball_mul h h'⟩ ih'
  induction ha with
  | nil => exact List.Forall₂.nil
  | @cons a a' as as' h _ ih =>
    rcases a with ⟨a, i⟩
    rcases a' with ⟨a', i'⟩
    obtain ⟨rfl, h⟩ := h
    simp only [realGram, List.flatMap_cons] at *
    exact List.rel_append (row a a' i h) ih

private noncomputable def termsEval (ts : RealTerms) (w : ℂ) : ℂ :=
  (ts.map fun (y, n) => (y : ℂ) * w^n).sum

private noncomputable def realWave (ts : RealTerms) (w : ℂ) : ℝ :=
  (ts.map fun (y, n) => y * (w^n).re).sum

private theorem eval_terms_re (ts : RealTerms) (w : ℂ) : (termsEval ts w).re = realWave ts w := by
  induction ts with
  | nil => simp [realWave, termsEval]
  | cons t ts ih =>
    simpa [termsEval, realWave, Complex.mul_re, Complex.add_re] using congrArg (t.1 * (w^t.2).re + ·) ih

private theorem term_harmonics (r : ℝ) (w : ℂ) (k : ℕ) (p : List ℤ) :
    termsEval (harmonicTerms r k p) w = ((r : ℂ) * w)^k * polyValue p ((r : ℂ) * w) := by
  induction p generalizing k with
  | nil => simp [termsEval, harmonicTerms, polyValue, Schur.poly]
  | cons a p ih =>
    have hrest : (List.map (fun (y, n) => (y : ℂ) * w^n) (harmonicTerms r (k + 1) p)).sum =
        termsEval (harmonicTerms r (k + 1) p) w := rfl
    have hconst : Polynomial.eval₂ (Int.castRingHom ℂ) ((r : ℂ) * w) (a : Polynomial ℤ) = (a : ℂ) := by
      rw [← Polynomial.C_eq_intCast, Polynomial.eval₂_C]; rfl
    simp only [termsEval, harmonicTerms, List.map_cons, List.sum_cons]
    rw [hrest, ih]
    simp [polyValue, Schur.poly, pow_succ _ k, mul_pow, Polynomial.aeval_def, hconst]
    ring

private theorem re_pow_pair (w : ℂ) (hw : ‖w‖ = 1) (i j : ℕ) :
    (w^i * conj (w^j)).re = (w^((i - j) + (j - i))).re := by
  have hconj : w * conj w = 1 := by rw [Complex.mul_conj', hw]; norm_num
  have h (k l : ℕ) (hkl : l ≤ k) : w^k * conj (w^l) = w^(k - l) := by
    calc w^k * conj (w^l) = (w^(k - l) * w^l) * conj (w^l) := by rw [← pow_add, Nat.sub_add_cancel hkl]
      _ = w^(k - l) * (w * conj w)^l := by rw [map_pow, mul_pow, mul_assoc]
      _ = w^(k - l) := by simp [hconj]
  rcases le_total j i with hij|hji
  · rw [h i j hij, Nat.sub_eq_zero_of_le hij, Nat.add_zero]
  · rw [Nat.sub_eq_zero_of_le hji, Nat.zero_add, ← Complex.conj_re (w^i * conj (w^j)), map_mul,
      Complex.conj_conj, mul_comm, h j i hji]

private theorem realGram_eval (as bs : RealTerms) (w : ℂ) (hw : ‖w‖ = 1) :
    realWave (realGram as bs) w = (termsEval as w * conj (termsEval bs w)).re := by
  have hterm (a b : ℝ) (i j : ℕ) :
      a * b * (w^((i - j) + (j - i))).re = (((a : ℂ) * w^i) * conj ((b : ℂ) * w^j)).re := by
    rw [← re_pow_pair w hw i j, map_mul, Complex.conj_ofReal,
      show ((a : ℂ) * w^i) * ((b : ℂ) * conj (w^j)) = ((a * b : ℝ) : ℂ) * (w^i * conj (w^j)) by push_cast; ring]
    simp [Complex.mul_re]
  have hrow (a : ℝ) (i : ℕ) (bs : RealTerms) :
      realWave (bs.map fun (b, j) => (a * b, (i - j) + (j - i))) w = (((a : ℂ) * w^i) * conj (termsEval bs w)).re := by
    induction bs with
    | nil => simp [realWave, termsEval]
    | cons b bs ih =>
      simp only [realWave, termsEval, List.map_cons, List.sum_cons, map_add, mul_add,
        Complex.add_re] at ih ⊢
      rw [hterm, ih]
  induction as with
  | nil => simp [realGram, realWave, termsEval]
  | cons a as ih =>
    simp only [realGram, realWave, termsEval, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, add_mul, Complex.add_re] at ih ⊢
    simpa only [realWave, realGram, termsEval, ← ih] using
      congrArg (fun z => z + (List.map (fun (y, n) => y * (w^n).re) (realGram as bs)).sum) (hrow a.1 a.2 bs)

private theorem cosinePoly_rep {bs : List (Ball × ℕ)} {rs : RealTerms} (h : TermsRep bs rs)
    (w : ℂ) (hw : ‖w‖ = 1) : ∃ cs : List ℝ,
      FixedPoly.Rep (cosinePoly bs).reverse cs ∧ horner cs w.re = realWave rs w := by
  suffices ∃ cs : List ℝ, FixedPoly.Rep (cosinePoly bs) cs ∧ ascEval cs w.re = realWave rs w by
    obtain ⟨cs, hcs, he⟩ := this
    exact ⟨cs.reverse, List.rel_reverse hcs, (horner_reverse cs _).trans he⟩
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons a b bs rs hr _ ih =>
    rcases a with ⟨a, k⟩
    rcases b with ⟨b, j⟩
    obtain ⟨rfl, hr⟩ := hr
    obtain ⟨cs, hcs, he⟩ := ih
    let centre := (a.1 : ℝ) / unit
    let bias := (b - centre) * (w^k).re
    have hcentre : Ball.Holds (a.1, 0) centre := by simp [Ball.Holds, centre]
    have hT : |(w^k).re| ≤ 1 := by simpa [norm_pow, hw] using Complex.abs_re_le_norm (w^k)
    have hbias : Ball.Holds (0, a.2) bias := by
      simp only [Ball.Holds, Int.cast_zero, zero_div, sub_zero, bias, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hT).trans hr
    have hcheb : FixedPoly.Rep ((cheb k).map (ballScale (a.1, 0))) ((realCoeffs (cheb k)).map (centre*·)) := by
      induction cheb k with
      | nil => exact List.Forall₂.nil
      | cons n p ih => exact List.Forall₂.cons (by simpa [mul_comm] using ball_scale hcentre n) ih
    refine ⟨polyAdd (· + ·) (polyAdd (· + ·) ((realCoeffs (cheb k)).map (centre*·)) [bias]) cs,
      rep_add (rep_add hcheb (List.Forall₂.cons hbias List.Forall₂.nil)) hcs, ?_⟩
    rw [ascEval_add, ascEval_add, he, ascEval_scale, cheb_eval hw]
    change centre * (w^k).re + ascEval [bias] w.re + realWave rs w = b * (w^k).re + realWave rs w
    simp [ascEval, bias]; ring

theorem harmonicData_sound {R : Ball} {r : ℝ} (hr : Ball.Holds R r) (w : ℂ) (hw : ‖w‖ = 1)
    (gs : List ℤ) : ∃ cs, FixedPoly.Rep (harmonicData R gs) cs ∧
      horner cs w.re = (polyValue gs ((r : ℂ) * w)).re := by
  obtain ⟨cs, hc, hval⟩ := cosinePoly_rep (harmonicsTerms_rep hr 0 gs) w hw
  refine ⟨cs, hc, ?_⟩
  rw [hval, ← eval_terms_re, term_harmonics, pow_zero, one_mul]

theorem normData_sound {R : Ball} {r : ℝ} (hr : Ball.Holds R r) (w : ℂ) (hw : ‖w‖ = 1)
    (ps : List ℤ) : ∃ cs, FixedPoly.Rep (normData R ps) cs ∧
      horner cs w.re = ‖polyValue ps ((r : ℂ) * w)‖^2 := by
  have h := harmonicsTerms_rep hr 0 ps
  obtain ⟨cs, hc, hval⟩ := cosinePoly_rep (gram_rep h h) w hw
  refine ⟨cs, hc, ?_⟩
  rw [hval, realGram_eval _ _ w hw, term_harmonics, pow_zero, one_mul, Complex.mul_conj']
  simp [← Complex.ofReal_pow]

theorem weightData_sound {R : Ball} {r : ℝ} (hr : Ball.Holds R r) (w : ℂ) (hw : ‖w‖ = 1)
    (ws : Weights) (hne : ∀ p ∈ ws, polyValue p.1 ((r : ℂ) * w) ≠ 0) :
    ∃ qs, LogData (weightData R ws) qs ∧
      logTerms qs w.re = weightedLogs ws ((r : ℂ) * w) ∧ ∀ q ∈ qs, 0 < horner q.1 w.re := by
  induction ws with
  | nil => exact ⟨[], List.Forall₂.nil, rfl, by simp⟩
  | cons p ps ih =>
    obtain ⟨q, hq, hval⟩ := normData_sound hr w hw p.1
    obtain ⟨qs, hqs, hlog, hpos⟩ := ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))
    refine ⟨(q, p.2)::qs, List.Forall₂.cons ⟨rfl, hq⟩ hqs, ?_, ?_⟩
    · change (p.2 : ℝ) * Real.log (horner q w.re) + logTerms qs w.re =
        (p.2 : ℝ) * Real.log (‖polyValue p.1 ((r : ℂ) * w)‖ ^ 2) + weightedLogs ps ((r : ℂ) * w)
      rw [hlog, hval]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · rw [hval]; exact pow_pos (norm_pos_iff.mpr (hne _ List.mem_cons_self)) _
      · exact hpos _ hs

end CertCheck.Taylor
