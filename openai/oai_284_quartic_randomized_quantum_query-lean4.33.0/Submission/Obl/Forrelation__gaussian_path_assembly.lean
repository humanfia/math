import Mathlib
import ChallengeDeps
import Submission.Obl.Forrelation__gaussian_path_assembly.Assembly
set_option linter.unusedVariables false

/-!
# `Submission.Forrelation.gaussian_path_assembly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Forrelation__gaussian_path_assembly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Forrelation__gaussian_path_assembly/`
belong to this obligation.
-/

open Submission.Obl.Forrelation__gaussian_path_assembly
open Submission.Lib.ForrelationSupport Submission.Lib.GaussianStein

theorem Submission.Forrelation.gaussian_path_assembly : ∀ (k t : ℕ) (f : (Fin ((k + 2) * (4 ^ t)) → Bool) → ℝ), ((fun (H : Fin (4 ^ t) → Fin (4 ^ t) → ℝ) => ((fun (g : ℝ → ℝ) => ((fun (q : ℝ → ℝ) => ((fun (D : (Fin ((k + 2) * (4 ^ t)) → ℝ) → Finset (Fin ((k + 2) * (4 ^ t))) → ℝ) => ((fun (w : ℝ → (Fin (k + 1) × Fin (4 ^ t) → ℝ) → (Fin ((k + 2) * (4 ^ t)) → ℝ)) => (∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ (h : Fin (k + 1)) (j : Fin (4 ^ t)) (S : Finset (Fin ((k + 2) * (4 ^ t)))), finProdFinEquiv (h.castSucc, j) ∈ S → ∀ A : (Fin (k + 1) × Fin (4 ^ t) → ℝ) → ℝ, Continuous A → (∃ M : ℝ, ∀ G, |A G| ≤ M) → (∀ (G : (Fin (k + 1) × Fin (4 ^ t) → ℝ)) (x : ℝ), A (Function.update G (h, j) x) = A G) → (∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), A G * g (G (h, j)) * D (w s G) S ∂(MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) = ∑ b ∈ (Finset.univ : Finset (Fin (4 ^ t))).filter (fun b => finProdFinEquiv (h.succ, b) ∉ S), H j b * (∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), A G * q (G (h, j)) * ProbabilityTheory.gaussianPDFReal 0 1 (∑ i : Fin (4 ^ t), H i b * G (h, i)) * (if h.val = k then 1 else g (G (Fin.ofNat (k + 1) (h.val + 1), b))) * D (w s G) (insert (finProdFinEquiv (h.succ, b)) S) ∂(MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1)))) → ∀ B : ℝ, 0 ≤ B → (∀ y : Fin ((k + 2) * (4 ^ t)) → ℝ, (∀ i, |y i| ≤ (1 / 2 : ℝ)) → (∑ S ∈ (Finset.univ : Finset (Fin ((k + 2) * (4 ^ t)))).powersetCard (k + 2), |D y S|) ≤ B) → |(∫ G : (Fin (k + 1) × Fin (4 ^ t) → ℝ), D (w 1 G) ∅ ∂(MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) => ProbabilityTheory.gaussianReal 0 1))) - D (fun _ => 0) ∅| ≤ (1 / (2 : ℝ) ^ (t + 1)) ^ (k + 1) * B) (fun (s : ℝ) (G : (Fin (k + 1) × Fin (4 ^ t) → ℝ)) (i : Fin ((k + 2) * (4 ^ t))) => ((fun hj : Fin (k + 2) × Fin (4 ^ t) => (if hj.1.val = 0 then s else 1) * ((if hj.1.val = k + 1 then 1 else g (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) * (if hj.1.val = 0 then 1 else g (∑ j : Fin (4 ^ t), H j hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), j))))) (finProdFinEquiv.symm i))))) (fun (y : Fin ((k + 2) * (4 ^ t)) → ℝ) (S : Finset (Fin ((k + 2) * (4 ^ t)))) => (∑ a : Fin ((k + 2) * (4 ^ t)) → Bool, f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1) * (∏ i ∈ Finset.univ \ S, (1 + (if a i then (-1 : ℝ) else 1) * y i))) / (2 : ℝ) ^ ((k + 2) * (4 ^ t))))) (fun x : ℝ => (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x * (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) / (2 * ProbabilityTheory.gaussianPDFReal 0 1 x)))) (fun x : ℝ => ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2))) (fun (i j : Fin (4 ^ t)) => (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) / (2 : ℝ) ^ t)) := by
  intro k t f hT B hB hlevel
  have htransfer : Transfer k t f := by
    simpa only [Transfer, extension_eq, Fintype.card_fin, point, chainPoint, chainBias,
      chainRow, gaussianCDF, cdfSteinKernel, walsh, γ] using hT
  have hlev : ∀ y : Coord k t → ℝ, (∀ i, |y i| ≤ 1 / 2) →
      derivativeLevel (k + 2) f y ≤ B := by
    simpa only [derivativeLevel, extension_eq, Fintype.card_fin] using hlevel
  have hc := expectation_comparison k t f htransfer B hB hlev
  simpa only [extension_eq, Fintype.card_fin, point, chainPoint, chainBias, chainRow,
    gaussianCDF, walsh, γ, coeffBound] using hc
