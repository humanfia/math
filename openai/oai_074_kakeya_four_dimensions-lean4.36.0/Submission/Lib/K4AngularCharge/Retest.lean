/- Adapted from: here:o107 (session x0359, branch x0359-libcharge, commit dbbe0acd). -/
import Mathlib
import Submission.Lib.K4XInterface

/-!
# A path chart with a new test

`gchart_retest`: the improved time charts of paper Prop. 4.11 keep a path chart's frame and
dyadic block and replace its test by a finer one at a new depth, on sub-assignments in format.
Together with `Submission.Lib.K4XInterface.gchart_reframe` (strip outputs) and
`xOutput_of_family` this builds both kinds of excluded improvement of the interface X.
-/

namespace Submission.Lib.K4AngularCharge

open Submission.Lib.K4XInterface

/-- A path chart with a new test `R'` at a new depth `r'`, on measurable sub-assignments in
format: the frame and block are kept (the improved time charts of paper Prop. 4.11). -/
theorem gchart_retest {Nk : ℝ} {M M' D D' : ℕ} {κ κ' : ℝ} {T : ℕ} {j r Bv : ℝ}
    {Ev : Set ((ℕ × (Fin 6 → ℝ)) × ℝ)} {c u : EuclideanSpace ℝ (Fin 2)}
    {Q : Matrix (Fin 2) (Fin 2) ℝ} {R : MvPolynomial (Fin 4) ℝ} {A A' : Set (ℕ × (Fin 6 → ℝ))}
    {F F' : Set ((ℕ × (Fin 6 → ℝ)) × ℝ)} {ex ex' : Prop}
    (h : gchart Nk M D κ T j r Bv Ev c u Q R A F ex) (hNk : 1 ≤ Nk) (hM : M ≤ M')
    (hκκ : κ ≤ κ') (R' : MvPolynomial (Fin 4) ℝ) (r' : ℝ) (hdeg : R'.totalDegree ≤ 2)
    (hcoef : ∀ e, |R'.coeff e| ≤ Nk ^ M')
    (htest : ∀ l ∈ A', ∀ t ∈ Set.Icc (j / (2 : ℝ) ^ T) ((j + 1) / (2 : ℝ) ^ T),
      |MvPolynomial.eval (gx l t) R'| ≤ κ' * gδ Nk r' ∧
      |MvPolynomial.eval (gx l t) (MvPolynomial.pderiv (3 : Fin 4) R')| ≤ κ' * Bv ∧
      |MvPolynomial.eval (gx l t)
          (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) R'))| ≤
        κ' * Bv ^ 2 / gδ Nk r')
    (hlow : ∀ p ∈ F', Bv / κ' ≤
      |MvPolynomial.eval (gx p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) R')|)
    (hA : A' ⊆ A) (hF : F' ⊆ F) (hF'A' : ∀ p ∈ F', p.1 ∈ A')
    (hmA : MeasurableSet A') (hmF : MeasurableSet F')
    (hfmt : ∀ i, gfmt 6 (Nk ^ M') D' {x | (i, x) ∈ A'} ∧
      gfmt 7 (Nk ^ M') D' {x₁ : Fin 7 → ℝ | ((i, fun j₁ : Fin 6 => x₁ j₁.castSucc), x₁ 6) ∈ F'})
    (hex : ex') : gchart Nk M' D' κ' T j r' Bv Ev c u Q R' A' F' ex' := by
  have hpow : Nk ^ M ≤ Nk ^ M' := pow_le_pow_right₀ hNk hM
  have h2 : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  obtain ⟨hQ, hcu, hQQ, hQs, -, -, -, -, -, hAl, hFp, -⟩ := h
  refine ⟨hQ, hcu.trans hpow, hQQ.trans hpow, hQs.trans (div_le_div_of_nonneg_right hκκ h2.le),
    hdeg, hcoef, hmA, hmF, hfmt, ?_, ?_, hex⟩
  · intro l hl
    obtain ⟨h1, h2', h3⟩ := hAl l (hA hl)
    exact ⟨h1.trans hpow, fun e => (h2' e).trans hpow, fun t ht =>
      ⟨(h3 t ht).1.trans hκκ, htest l hl t ht⟩⟩
  · intro p hp
    obtain ⟨b1, -, b3, -⟩ := hFp p (hF hp)
    exact ⟨b1, hF'A' p hp, b3, hlow p hp⟩

end Submission.Lib.K4AngularCharge
