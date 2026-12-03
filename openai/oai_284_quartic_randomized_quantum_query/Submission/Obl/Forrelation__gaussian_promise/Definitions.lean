import ChallengeDeps
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Powerset

namespace Submission.Obl.Forrelation__gaussian_promise

abbrev Input (k t : ℕ) := Fin ((k + 2) * (4 ^ t)) → Bool

noncomputable def walsh (t : ℕ) (i j : Fin (4 ^ t)) : ℝ :=
  (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) /
    (2 : ℝ) ^ t

noncomputable def phi (k t : ℕ) (a : Input k t) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), if a (finProdFinEquiv (h, p h)) then (-1 : ℝ) else 1) *
    (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
      if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

noncomputable def promise (k t : ℕ) (a : Input k t) : Option Bool :=
  if 1 / (2 : ℝ) ^ (5 * (k + 2)) ≤ phi k t a then some true
  else if |phi k t a| ≤ 1 / (2 : ℝ) ^ (5 * (k + 2) + 1) then some false else none

noncomputable def gaussianCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2

noncomputable def gaussianBias (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) (h : Fin (k + 2)) (j : Fin (4 ^ t)) : ℝ :=
  (if h.val = k + 1 then 1 else gaussianCDF (G (Fin.ofNat (k + 1) h.val, j))) *
  (if h.val = 0 then 1 else gaussianCDF
    (∑ i : Fin (4 ^ t), walsh t i j * G (Fin.ofNat (k + 1) (h.val - 1), i)))

noncomputable def gaussianLaw (k t : ℕ) (a : Input k t) : ℝ :=
  ∫ G : Fin (k + 1) × Fin (4 ^ t) → ℝ,
    (∏ hj : Fin (k + 2) × Fin (4 ^ t),
      (1 + (if a (finProdFinEquiv hj) then (-1 : ℝ) else 1) *
        gaussianBias k t G hj.1 hj.2) / 2)
    ∂MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
      ProbabilityTheory.gaussianReal 0 1)

abbrev GaussianSpace (k t : ℕ) := Fin (k + 1) × Fin (4 ^ t) → ℝ

noncomputable def gaussianMeasure (k t : ℕ) : MeasureTheory.Measure (GaussianSpace k t) :=
  MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
    ProbabilityTheory.gaussianReal 0 1)

scoped instance gaussianMeasure_probability (k t : ℕ) :
    MeasureTheory.IsProbabilityMeasure (gaussianMeasure k t) := by
  unfold gaussianMeasure
  infer_instance

noncomputable def pathForm (k t : ℕ) (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), z (h, p h)) *
    (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
      if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

noncomputable def latent (k t : ℕ) (G : GaussianSpace k t) : ℝ :=
  pathForm k t (fun hj => gaussianBias k t G hj.1 hj.2)

noncomputable def gradientEnergy {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) → ℝ) (G : I → ℝ) : ℝ :=
  ∑ i, (fderiv ℝ f G (Pi.single i 1)) ^ 2

end Submission.Obl.Forrelation__gaussian_promise
