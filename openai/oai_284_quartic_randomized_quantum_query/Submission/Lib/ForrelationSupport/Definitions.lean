/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import ChallengeDeps
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Finset.Powerset

namespace Submission.Lib.ForrelationSupport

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

noncomputable def budget (k t : ℕ) : ℕ :=
  Nat.floor (((4 : ℝ) ^ t) ^ (1 - 1 / (k + 2 : ℝ)) / (t + 1 : ℝ) ^ 2)

noncomputable def uniform (n : ℕ) (_a : Fin n → Bool) : ℝ := 1 / (2 : ℝ) ^ n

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

noncomputable def fourierLevel (n ell : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ell,
    |(∑ a : Fin n → Bool, f a * (∏ i ∈ S, if a i then (-1 : ℝ) else 1)) / (2 : ℝ) ^ n|

def restrictInput {n : ℕ} (rho : Fin n → Option Bool) (a : Fin n → Bool) : Fin n → Bool :=
  fun i => (rho i).getD (a i)

end Submission.Lib.ForrelationSupport
