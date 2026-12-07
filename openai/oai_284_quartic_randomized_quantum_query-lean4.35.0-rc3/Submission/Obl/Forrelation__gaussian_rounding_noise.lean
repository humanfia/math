import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_rounding_noise.Glue
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_rounding_noise`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_rounding_noise`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_rounding_noise/`
belong to this obligation.
-/

theorem Submission.Forrelation.gaussian_rounding_noise : ∀ (k t : ℕ), (fun (H : Fin (4 ^ t) → Fin (4 ^ t) → ℝ) => (fun (g : ℝ → ℝ) => (fun (b : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → Fin (k + 2) × Fin (4 ^ t) → ℝ) => (fun (Φ : (Fin (k + 2) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (F : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ) => (fun (γ : MeasureTheory.Measure (Fin (k + 1) × Fin (4 ^ t) → ℝ)) => (fun (q : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => (fun (φ : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ) => (∫ G, (∑ a : Fin ((k + 2) * (4 ^ t)) → Bool, q G a * (φ a - F G) ^ 2) ∂γ) ≤ (k + 2 : ℝ) / (4 : ℝ) ^ t) ((fun a : Fin ((k + 2) * (4 ^ t)) → Bool => Φ (fun hj => if a (finProdFinEquiv hj) then (-1 : ℝ) else 1)))) ((fun (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (a : Fin ((k + 2) * (4 ^ t)) → Bool) => ∏ hj : Fin (k + 2) × Fin (4 ^ t), (1 + (if a (finProdFinEquiv hj) then (-1 : ℝ) else 1) * b G hj) / 2))) (MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) ((fun G : Fin (k + 1) × Fin (4 ^ t) → ℝ => Φ (b G)))) ((fun z : Fin (k + 2) × Fin (4 ^ t) → ℝ => (∑ p : Fin (k + 2) → Fin (4 ^ t), (∏ h : Fin (k + 2), z (h, p h)) * (∏ h : Fin (k + 1), ∏ b : Fin (2 * t), if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) / ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))))) ((fun (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (hj : Fin (k + 2) × Fin (4 ^ t)) => (if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ i : Fin (4 ^ t), H i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))))) ((fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2))) ((fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t)) := by
  intro k t
  exact Submission.Obl.Forrelation__gaussian_rounding_noise.integrated_variance_bound k t
