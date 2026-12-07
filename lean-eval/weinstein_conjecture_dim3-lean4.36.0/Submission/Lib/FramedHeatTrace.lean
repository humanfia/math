import Submission.Lib.FramedHessianL2
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # Gaussian traces of a framed Hessian in physical real L² -/

noncomputable section

namespace Submission.Lib.FramedHeatTrace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2
open MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- An orthonormal basis in the physical Hilbert space, indexed by smooth
sections satisfying the pointwise Hessian eigenvalue equation. -/
structure Modes (r : ℝ) (u : Configuration I M) (s : ℝ) where
  carrier : Set (M → Variation)
  basis : HilbertBasis carrier ℝ (SectionL2 g)
  ev : carrier → ℝ
  eigen : ∀ i, Eigen g r u s (ev i) i.val
  represents : ∀ i, (fun x => basis i x) =ᵐ[g.vol] fun x => fiberEquiv (i.val x)

variable {g} {r s : ℝ} {u : Configuration I M}

/-- The physical matrix element of the derivative along the straight path
with potential sP and zero spinor. -/
def potentialElement (g : Background a c) (P : OneForm I (M := M))
    (v w : M → Variation) : ℝ :=
  ∫ x, realPair (FramedWeitzenbock.spinCliffImag (g.frame.components P x) (v x).2.1)
    (w x).2.1 ∂g.vol

/-- The normalized real trace of the potential insertion at Gaussian width W. -/
def Modes.insertedTrace (m : Modes g r u s) (P : OneForm I (M := M)) (W : ℝ) : ℝ :=
  ∑' i : m.carrier, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-((m.ev i / W) ^ 2))) *
    (W⁻¹ * potentialElement g P i.val i.val)

end Submission.Lib.FramedHeatTrace
