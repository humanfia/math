-- Adapted from: here:o018
import Submission.Lib.FramedMonopole

/-! # Weak eigenvectors of the framed Hessian

The real Hilbert norm on a variation gives unit weight to each of the three
one-form components, the two complex spinor components and the gauge scalar.
The fiber identification is from o018/x0034, Realization.lean at 33ffcac.
-/

noncomputable section

namespace Submission.Lib.FramedHessianL2

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open MeasureTheory
open scoped Manifold ContDiff

abbrev Fiber := WithLp 2 (EuclideanSpace ℝ (Fin 3) × WithLp 2 (WithLp 2 Spinor × ℝ))

/-- The same physical components with the Euclidean fiber metric. -/
def fiberEquiv : Variation ≃L[ℝ] Fiber :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.prodCongr
    ((((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm))).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

abbrev SectionL2 := Lp Fiber 2 g.vol

/-- The distributional first-order eigenvalue equation tested on smooth variations. -/
def WeakEigen (r : ℝ) (u : Configuration I M) (t e : ℝ) (w : SectionL2 g) : Prop :=
  ∀ v : M → Variation, ContMDiff I 𝓘(ℝ, Variation) ∞ v →
    (∫ x, inner ℝ (w x) (fiberEquiv (hessian g r u t v x)) ∂g.vol) =
      e * ∫ x, inner ℝ (w x) (fiberEquiv (v x)) ∂g.vol

end Submission.Lib.FramedHessianL2
