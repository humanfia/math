/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/RealNormalPrediction.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/RealNormalPrediction.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.BoundedSlopePrediction
import Submission.Obl.br3_selected_profile_affine_block_laws.ScalarPrefixPrediction

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset Filter Topology
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped Classical

/-- Original projective frame agreement predicts the actual bounded
real-normal prefix from the earlier raw label. Only the scalar prefix
alphabet is charged, including on the original exceptional event. -/
theorem real_normal_prefix_recovery_of_agreement
    {Ω J : ℕ → Type*} [∀ n, Fintype (Ω n)] [∀ n, DecidableEq (J n)]
    (p : ∀ n, Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (base : ∀ n, Ω n → J n) (source : ∀ n, Ω n → ℂ) (predictor : ∀ n, J n → ℂ)
    (hsource : ∀ n ω, ‖source n ω‖ = 1) (hpredictor : ∀ n j, ‖predictor n j‖ = 1)
    (hchart : ∀ n ω, 0 < p n ω → |(source n ω).im| ≤ |(source n ω).re|)
    (ρ d : ℕ → ℝ) {K : ℝ}
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hρlim : Tendsto ρ atTop (𝓝 0))
    (hd : ∀ n, 0 ≤ d n) (hdK : ∀ n, d n ≤ K)
    (hbad : Tendsto (fun n => ∑ ω,
      if (ρ n) ^ (d n) ≤ |(source n ω * star (predictor n (base n ω))).im|
      then p n ω else 0) atTop (𝓝 0)) :
    Tendsto (fun n => Obs.condEnt (p n)
      (fun ω => scalarDepthBin (ρ n) (d n) (boundedUnitSlope (source n ω))) (base n) /
        Real.log (1 / ρ n)) atTop (𝓝 0) := by
  let bad := fun n ω =>
    if (ρ n) ^ (d n) ≤ |(source n ω * star (predictor n (base n ω))).im| then true else false
  have hbad' : Tendsto (fun n => ∑ ω, if bad n ω then p n ω else 0) atTop (𝓝 0) := by
    convert hbad using 1
    funext n
    apply sum_congr rfl
    intro ω _
    by_cases h : (ρ n) ^ (d n) ≤ |(source n ω * star (predictor n (base n ω))).im|
    · simp only [bad, h, ite_true, ↓reduceIte]
    · simp only [bad, h, ite_false, Bool.false_eq_true, ↓reduceIte]
  apply scalar_prefix_recovery_of_prediction p hp hp1 base
    (fun n ω => boundedUnitSlope (source n ω)) (fun n j => boundedUnitSlope (predictor n j))
    (fun n ω => boundedUnitSlope_abs _) ρ d hρ hρ1 hρlim hd hdK bad ?_ hbad'
  intro n ω hω hgood
  have hnear : |(source n ω * star (predictor n (base n ω))).im| < (ρ n) ^ (d n) := by
    by_contra! hh
    simp only [bad, hh, ite_true, Bool.true_eq_false] at hgood
  exact (boundedUnitSlope_difference_le_sine (hsource n ω) (hpredictor n _) (hchart n ω hω)).trans
    (mul_le_mul_of_nonneg_left hnear.le (by norm_num : (0 : ℝ) ≤ 8))

end Submission.Obl.br3_selected_profile_affine_block_laws
