import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_block_gradient_moment.Integrability
import Submission.Obl.Forrelation__gaussian_block_gradient_moment.Representation
import Submission.Obl.Forrelation__gaussian_block_gradient_moment.DiscreteEnergy
import Submission.Obl.Forrelation__gaussian_block_gradient_moment.Gradient
import Submission.Obl.Forrelation__gaussian_block_gradient_moment.Jensen
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_block_gradient_moment`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_block_gradient_moment`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_block_gradient_moment/`
belong to this obligation.
-/

open MeasureTheory Submission.Lib.ForrelationSupport
open Submission.Obl.Forrelation__gaussian_block_gradient_moment

theorem Submission.Forrelation.gaussian_block_gradient_moment : ∀ (k t : ℕ), (fun (H : Fin (4 ^ t) → Fin (4 ^ t) → ℝ) => (fun (g : ℝ → ℝ) => (fun (b : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → Fin (k + 2) × Fin (4 ^ t) → ℝ) => (fun (Φ : (Fin (k + 2) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (F : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (γ : MeasureTheory.Measure (Fin (k + 1) × Fin (4 ^ t) → ℝ)) => MeasureTheory.Integrable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => ∑ hj : Fin (k + 2) × Fin (4 ^ t), (fderiv ℝ Φ (b G) (Pi.single hj 1)) ^ 2) γ ∧ (∫ G, (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => ∑ hj : Fin (k + 2) × Fin (4 ^ t), (fderiv ℝ Φ (b G) (Pi.single hj 1)) ^ 2) G ∂γ) ≤ (k + 2 : ℝ) / (4 : ℝ) ^ t) (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) ((fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => Φ (b G)))) ((fun z : Fin (k + 2) × Fin (4 ^ t) → ℝ => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), z (h, p h)) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) ((fun (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (hj : Fin (k + 2) × Fin (4 ^ t)) => (if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))))) ((fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2))) ((fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t)) := by
  intro k t
  change Integrable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ =>
      ∑ hj : Fin (k + 2) × Fin (4 ^ t),
        (fderiv ℝ (smoothForm k t) (fun x => gaussianBias k t G x.1 x.2)
          (Pi.single hj 1)) ^ 2)
      (Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) ∧
    (∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
      (∑ hj : Fin (k + 2) × Fin (4 ^ t),
        (fderiv ℝ (smoothForm k t) (fun x => gaussianBias k t G x.1 x.2)
          (Pi.single hj 1)) ^ 2)
      ∂Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
        ProbabilityTheory.gaussianReal 0 1)) ≤ (k + 2 : ℝ) / (4 : ℝ) ^ t
  refine ⟨integrable_gradient_sq k t, ?_⟩
  simp_rw [sum_gradient_sq_eq_extension]
  exact (RoundingJensen.integral_coordinate_energy_le k t (forrelation k t)).trans
    (gaussianLaw_halfDifference_energy k t).le
