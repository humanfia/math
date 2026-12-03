import Mathlib
import ChallengeDeps

set_option autoImplicit false

namespace Submission.Obl.Forrelation__gaussian_chain_energy

noncomputable def walsh (t : ℕ) (i j : Fin (4 ^ t)) : ℝ :=
  (∏ b : Fin (2 * t),
    if i.val.testBit b.val && j.val.testBit b.val then (-1 : ℝ) else 1) /
      (2 : ℝ) ^ t

noncomputable def centeredCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x - 1 / 2

noncomputable def bias (k t : ℕ) (G : Fin (k + 1) × Fin (4 ^ t) → ℝ)
    (hj : Fin (k + 2) × Fin (4 ^ t)) : ℝ :=
  (if hj.1.val = k + 1 then 1
   else centeredCDF (G (Fin.ofNat (k + 1) hj.1.val, hj.2))) *
  (if hj.1.val = 0 then 1
   else centeredCDF (∑ i : Fin (4 ^ t),
     walsh t i hj.2 * G (Fin.ofNat (k + 1) (hj.1.val - 1), i)))

noncomputable def pathPolynomial (k t : ℕ)
    (z : Fin (k + 2) × Fin (4 ^ t) → ℝ) : ℝ :=
  (∑ p : Fin (k + 2) → Fin (4 ^ t),
    (∏ h : Fin (k + 2), z (h, p h)) *
    (∏ h : Fin (k + 1), ∏ b : Fin (2 * t),
      if (p h.castSucc).val.testBit b.val && (p h.succ).val.testBit b.val
      then (-1 : ℝ) else 1)) /
    ((4 : ℝ) ^ t * (2 : ℝ) ^ (t * (k + 1)))

noncomputable def latent (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  pathPolynomial k t (bias k t G)

noncomputable def gaussian (k t : ℕ) :
    MeasureTheory.Measure (Fin (k + 1) × Fin (4 ^ t) → ℝ) :=
  MeasureTheory.Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 1)

noncomputable def latentEnergy (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1) × Fin (4 ^ t),
    (fderiv ℝ (latent k t) G (Pi.single i 1)) ^ 2

noncomputable def blockEnergy (k t : ℕ)
    (G : Fin (k + 1) × Fin (4 ^ t) → ℝ) : ℝ :=
  ∑ hj : Fin (k + 2) × Fin (4 ^ t),
    (fderiv ℝ (pathPolynomial k t) (bias k t G) (Pi.single hj 1)) ^ 2

end Submission.Obl.Forrelation__gaussian_chain_energy
