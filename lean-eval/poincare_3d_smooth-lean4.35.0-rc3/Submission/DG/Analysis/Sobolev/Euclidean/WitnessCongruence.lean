-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/WitnessCongruence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added.
import Submission.DG.External.DeGiorgi.SobolevSpace.Witnesses
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic

set_option maxSynthPendingDepth 3


noncomputable section
open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def MemW1pWitness.congr
    {p : ℝ≥0∞} {Ω : Set V} {u v : V → ℝ}
    (hu : MemW1pWitness p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    MemW1pWitness p v Ω where
  memLp := MemLp.ae_eq huv hu.memLp
  weakGrad := hu.weakGrad
  weakGrad_component_memLp := hu.weakGrad_component_memLp
  isWeakGrad := fun j => (hu.isWeakGrad j).congr_ae huv Filter.EventuallyEq.rfl

theorem MemW1pWitness.congr_weakGrad
    {p : ℝ≥0∞} {Ω : Set V} {u v : V → ℝ}
    (hu : MemW1pWitness p u Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    (hu.congr huv).weakGrad = hu.weakGrad := rfl

end DeGiorgi
