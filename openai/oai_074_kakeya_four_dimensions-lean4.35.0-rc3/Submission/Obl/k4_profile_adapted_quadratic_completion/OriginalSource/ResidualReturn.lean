/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/ResidualReturn.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/ResidualReturn.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface
import Submission.Lib.K4ContactNormalization.HomogeneousCorrection

/-! Return of a common-intercept quadratic residual in the original coordinates. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4ContactNormalization
open scoped ENNReal

noncomputable section

abbrev DirectCandidate :=
  Submission.Obl.k4_quadratic_finite_greedy_cover.candidate

/-- The test subtracts the common base potential and the selected intercept.
This definition includes constant and zero potentials. -/
def residualTest (R : Poly) (P : MvPolynomial (Fin 3) ℝ) (c : ℝ) : Poly :=
  baseCalibratedTest R (P + C c)

theorem residualTest_degree {R : Poly} {P : MvPolynomial (Fin 3) ℝ}
    (hR : R.totalDegree ≤ 2) (hP : P.totalDegree ≤ 2) (c : ℝ) :
    (residualTest R P c).totalDegree ≤ 2 := by
  apply baseCalibratedTest_degree hR
  exact (totalDegree_add _ _).trans (max_le hP (by simp))

theorem residualTest_coeff_bound (R : Poly) (P : MvPolynomial (Fin 3) ℝ)
    {H₀ H₁ H₂ c : ℝ} (hH₁ : 0 ≤ H₁)
    (hR : ∀ e, |R.coeff e| ≤ H₀) (hP : ∀ e, |P.coeff e| ≤ H₁)
    (hc : |c| ≤ H₂) (e : Fin 4 →₀ ℕ) :
    |(residualTest R P c).coeff e| ≤ H₀ + H₁ + H₂ := by
  classical
  have hH₂ : 0 ≤ H₂ := (abs_nonneg c).trans hc
  have hC (d : Fin 3 →₀ ℕ) : |(C c : MvPolynomial (Fin 3) ℝ).coeff d| ≤ H₂ := by
    by_cases hd : d = 0
    · simpa [hd] using hc
    · simpa [coeff_C, hd, Ne.symm hd] using hH₂
  have hG (d : Fin 3 →₀ ℕ) : |(P + C c).coeff d| ≤ H₁ + H₂ := by
    change |P.coeff d + (C c : MvPolynomial (Fin 3) ℝ).coeff d| ≤ H₁ + H₂
    exact (abs_add_le _ _).trans (add_le_add (hP d) (hC d))
  have hrename := coeff_rename_base_le (P + C c) (add_nonneg hH₁ hH₂) hG e
  calc
    _ ≤ |R.coeff e| + |(rename Fin.castSucc (P + C c)).coeff e| := by
      simpa only [residualTest, baseCalibratedTest, coeff_sub] using
        abs_sub (R.coeff e) ((rename Fin.castSucc (P + C c)).coeff e)
    _ ≤ H₀ + (H₁ + H₂) := add_le_add (hR e) hrename
    _ = _ := by ring

theorem eval_residualTest (R : Poly) (P : MvPolynomial (Fin 3) ℝ)
    (c : ℝ) (x : Fin 4 → ℝ) :
    eval x (residualTest R P c) = eval x R - eval (x ∘ Fin.castSucc) P - c := by
  rw [residualTest, eval_baseCalibratedTest, eval_add, eval_C]
  ring

/-- The full original reference floor for a common intercept group returns
the exact direct alternative. No prior of the smaller group replaces `ν (A b)`. -/
theorem direct_candidate_of_common_intercept
    {Nk L : ℝ} {W Mc Cn : ℕ} (ν : Fin W → Measure Trajectory) (B : Fin W → ℝ)
    (d₁ ρ Ξ ε : ℝ) (r : ℕ → ℝ) (T : ℕ → ℕ)
    (lev : Fin Cn → ℕ) (γ : Fin Cn → Fin W) (j : Fin Cn → ℕ)
    (A : Fin Cn → Set Trajectory) (H : Fin W → Set Incidence)
    (b : Fin Cn) (ag : ℝ) (R : Poly) (P : MvPolynomial (Fin 3) ℝ)
    (intercept : Trajectory → ℝ) (c : ℝ) (A' : Set Trajectory)
    {H₀ H₁ H₂ fitError binError : ℝ}
    (hgain : Ξ ≤ ag) (hag : ag ≤ 1 / 8)
    (hroom : r (lev b) + 2 * ag * L ≤ L)
    (hRdeg : R.totalDegree ≤ 2) (hPdeg : P.totalDegree ≤ 2)
    (hH₁ : 0 ≤ H₁) (hRcoeff : ∀ e, |R.coeff e| ≤ H₀)
    (hPcoeff : ∀ e, |P.coeff e| ≤ H₁) (hc : |c| ≤ H₂)
    (hcoeff : H₀ + H₁ + H₂ ≤ Nk ^ Mc)
    (hA : MeasurableSet A') (hAsub : A' ⊆ A b)
    (hfit : ∀ l ∈ A', ∀ t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
      (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
      |eval (point l t) R - eval (point l t ∘ Fin.castSucc) P - intercept l| ≤ fitError)
    (hbin : ∀ l ∈ A', |intercept l - c| ≤ binError)
    (herror : fitError + binError ≤
      Nk ^ (ρ * Ξ * L + ε) * delta Nk (r (lev b) + ag * L))
    (hfirst : ∀ l ∈ A', ∀ t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
      (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
      |eval (point l t) (pderiv (3 : Fin 4) R)| ≤ Nk ^ (ρ * Ξ * L + ε) * B (γ b))
    (hsecond : ∀ l ∈ A', ∀ t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
      (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
      |eval (point l t) (pderiv (3 : Fin 4) (pderiv 3 R))| ≤
        Nk ^ (ρ * Ξ * L + ε) * B (γ b) ^ 2 / delta Nk (r (lev b) + ag * L))
    (hmass : ENNReal.ofReal
      (Nk ^ (-((d₁ * ag + ρ * Ξ) * L) - ε) / (2 : ℝ) ^ T (lev b)) * ν (γ b) (A b) ≤
        ((ν (γ b)).prod volume) {p | p ∈ H (γ b) ∧ p.1 ∈ A' ∧
          p.2 ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
            (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
          B (γ b) / Nk ^ (ρ * Ξ * L + ε) ≤
            |eval (point p.1 p.2) (pderiv (3 : Fin 4) R)|}) :
    DirectCandidate Nk L W ν B Mc d₁ ρ Ξ ε r T Cn lev γ j A H := by
  refine ⟨b, ag, hgain, hag, hroom, residualTest R P c, A',
    residualTest_degree hRdeg hPdeg c, ?_, hA, hAsub, ?_, ?_⟩
  · intro e
    exact (residualTest_coeff_bound R P hH₁ hRcoeff hPcoeff hc e).trans hcoeff
  · intro l hl t ht
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_residualTest]
      calc
        _ = |(eval (point l t) R - eval (point l t ∘ Fin.castSucc) P - intercept l) +
            (intercept l - c)| := by congr 1; ring
        _ ≤ |eval (point l t) R - eval (point l t ∘ Fin.castSucc) P - intercept l| +
            |intercept l - c| := abs_add_le _ _
        _ ≤ fitError + binError := add_le_add (hfit l hl t ht) (hbin l hl)
        _ ≤ _ := herror
    · simpa only [residualTest, pderiv_baseCalibratedTest] using hfirst l hl t ht
    · simpa only [residualTest, pderiv_baseCalibratedTest] using hsecond l hl t ht
  · simpa only [residualTest, pderiv_baseCalibratedTest] using hmass

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
