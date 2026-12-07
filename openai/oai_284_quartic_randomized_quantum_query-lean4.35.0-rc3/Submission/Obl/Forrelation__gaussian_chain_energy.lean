import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_chain_differential
import Submission.Obl.Forrelation__gaussian_block_gradient_moment
import Submission.Obl.Forrelation__gaussian_chain_energy.Definitions
import Submission.Obl.Forrelation__gaussian_chain_energy.Transfer
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_chain_energy`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_chain_energy`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_chain_energy/`
belong to this obligation.
-/

open Submission.Obl.Forrelation__gaussian_chain_energy

theorem Submission.Forrelation.gaussian_chain_energy : ∀ (k t : ℕ), (fun (H : Fin (4 ^ t) → Fin (4 ^ t) → ℝ) => (fun (g : ℝ → ℝ) => (fun (b : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → Fin (k + 2) × Fin (4 ^ t) → ℝ) => (fun (Φ : (Fin (k + 2) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (F : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (γ : MeasureTheory.Measure (Fin (k + 1) × Fin (4 ^ t) → ℝ)) => ContDiff ℝ 1 F ∧ (∀ G, |F G| ≤ 1) ∧ MeasureTheory.Integrable (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => ∑ i : Fin (k + 1) × Fin (4 ^ t), (fderiv ℝ F G (Pi.single i 1)) ^ 2) γ ∧ (∫ G, (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => ∑ i : Fin (k + 1) × Fin (4 ^ t), (fderiv ℝ F G (Pi.single i 1)) ^ 2) G ∂γ) ≤ (4 * (k + 2 : ℝ)) / (4 : ℝ) ^ t) (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) ((fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => Φ (b G)))) ((fun z : Fin (k + 2) × Fin (4 ^ t) → ℝ => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), z (h, p h)) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) ((fun (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (hj : Fin (k + 2) × Fin (4 ^ t)) => (if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))))) ((fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2))) ((fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t)) := by
  intro k t
  change ContDiff ℝ 1 (latent k t) ∧ (∀ G, |latent k t G| ≤ 1) ∧
    MeasureTheory.Integrable (latentEnergy k t) (gaussian k t) ∧
    (∫ G, latentEnergy k t G ∂(gaussian k t)) ≤
      (4 * (k + 2 : ℝ)) / (4 : ℝ) ^ t
  have hcalculus : ContDiff ℝ 1 (latent k t) ∧
      (∀ G, |latent k t G| ≤ 1) ∧
      (∀ G, latentEnergy k t G ≤ 4 * blockEnergy k t G) :=
    Submission.Forrelation.gaussian_chain_differential k t
  have hmoment : MeasureTheory.Integrable (blockEnergy k t) (gaussian k t) ∧
      (∫ G, blockEnergy k t G ∂(gaussian k t)) ≤
        (k + 2 : ℝ) / (4 : ℝ) ^ t :=
    Submission.Forrelation.gaussian_block_gradient_moment k t
  obtain ⟨hI, hE⟩ := energy_transfer (latent k t) (blockEnergy k t)
    (gaussian k t) ((k + 2 : ℝ) / (4 : ℝ) ^ t)
    hcalculus.1 hcalculus.2.2 hmoment.1 hmoment.2
  refine ⟨hcalculus.1, hcalculus.2.1, hI, ?_⟩
  simpa only [latentEnergy, mul_div_assoc] using hE
