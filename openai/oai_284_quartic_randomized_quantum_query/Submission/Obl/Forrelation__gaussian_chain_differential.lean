import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_chain_differential.Differential

set_option autoImplicit false

open Submission.Obl.Forrelation__gaussian_chain_differential

theorem Submission.Forrelation.gaussian_chain_differential : ∀ (k t : ℕ), (fun (H : Fin (4 ^ t) → Fin (4 ^ t) → ℝ) => (fun (g : ℝ → ℝ) => (fun (b : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → Fin (k + 2) × Fin (4 ^ t) → ℝ) => (fun (Φ : (Fin (k + 2) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (F : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (γ : MeasureTheory.Measure (Fin (k + 1) × Fin (4 ^ t) → ℝ)) => ContDiff ℝ 1 F ∧ (∀ G, |F G| ≤ 1) ∧ (∀ G, (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => ∑ i : Fin (k + 1) × Fin (4 ^ t), (fderiv ℝ F G (Pi.single i 1)) ^ 2) G ≤ 4 * (fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => ∑ hj : Fin (k + 2) × Fin (4 ^ t), (fderiv ℝ Φ (b G) (Pi.single hj 1)) ^ 2) G)) (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) ((fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => Φ (b G)))) ((fun z : Fin (k + 2) × Fin (4 ^ t) → ℝ => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), z (h, p h)) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) ((fun (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (hj : Fin (k + 2) × Fin (4 ^ t)) => (if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))))) ((fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2))) ((fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t)) := by
  intro k t
  exact ⟨latent_contDiff k t, latent_abs_le_one k t, latent_pointwise_energy k t⟩
