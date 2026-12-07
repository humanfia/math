import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_rounding_noise

abbrev Coord (k t : ℕ) := Fin (k + 2) × Fin (4 ^ t)
abbrev Input (k t : ℕ) := Fin ((k + 2) * (4 ^ t)) → Bool
abbrev GaussianSpace (k t : ℕ) := Fin (k + 1) × Fin (4 ^ t) → ℝ

noncomputable def walsh (t : ℕ) (i j : Fin (4 ^ t)) : ℝ :=
  (∏ b : Fin (2 * t), if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) /
    (2 : ℝ) ^ t

noncomputable def gaussianCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2

noncomputable def bias (k t : ℕ) (G : GaussianSpace k t) (x : Coord k t) : ℝ :=
  (if x.1.val = k + 1 then 1 else gaussianCDF (G (Fin.ofNat (k + 1) x.1.val, x.2))) *
  (if x.1.val = 0 then 1 else gaussianCDF
    (∑ i : Fin (4 ^ t), walsh t i x.2 * G (Fin.ofNat (k + 1) (x.1.val - 1), i)))

noncomputable def pathForm (k t : ℕ) (z : Coord k t → ℝ) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), z (h, p h)) *
    (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
      if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1)) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

noncomputable def pathCoeff (k t : ℕ) (p : Fin (k + 2) → Fin (4 ^ t)) : ℝ :=
  (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
    if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val then (-1 : ℝ) else 1) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

def signs (k t : ℕ) (a : Input k t) (x : Coord k t) : ℝ :=
  if a (finProdFinEquiv x) then -1 else 1

noncomputable def roundingMass {r m : ℕ} (b : Fin r × Fin m → ℝ)
    (a : Fin (r * m) → Bool) : ℝ :=
  ∏ x : Fin r × Fin m, (1 + (if a (finProdFinEquiv x) then (-1 : ℝ) else 1) * b x) / 2

noncomputable def density (k t : ℕ) (G : GaussianSpace k t) (a : Input k t) : ℝ :=
  roundingMass (bias k t G) a

noncomputable abbrev gaussianMeasure (k t : ℕ) : MeasureTheory.Measure (GaussianSpace k t) :=
  MeasureTheory.Measure.pi (fun _ : Fin (k + 1) × Fin (4 ^ t) =>
    ProbabilityTheory.gaussianReal 0 1)

noncomputable def coordinateDifference (k t : ℕ) (h : Fin (k + 2))
    (j : Fin (4 ^ t)) (a : Input k t) : ℝ :=
  (pathForm k t (Function.update (signs k t a) (h, j) 1) -
    pathForm k t (Function.update (signs k t a) (h, j) (-1))) / 2

noncomputable def average (k t : ℕ) (f : Input k t → ℝ) (G : GaussianSpace k t) : ℝ :=
  ∑ a : Input k t, density k t G a * f a

noncomputable def roundingVariance (k t : ℕ) (G : GaussianSpace k t) : ℝ :=
  ∑ a : Input k t, density k t G a *
    (pathForm k t (signs k t a) - pathForm k t (bias k t G)) ^ 2

end Submission.Obl.Forrelation__gaussian_rounding_noise
