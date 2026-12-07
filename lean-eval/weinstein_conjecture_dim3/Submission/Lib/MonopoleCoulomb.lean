import Submission.Lib.FramedHessianL2

/-! # The affine Coulomb slice at a framed monopole -/

noncomputable section

namespace Submission.Lib.MonopoleCoulomb

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedHessianL2 MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- A smooth unit phase relates the spinors and potentials and preserves curvature.
The real change in potential is −Im(conj(q) dq). -/
def PhaseRelated (w v : Configuration I M) : Prop :=
  ∃ q : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ q ∧ (∀ x, q x * star (q x) = 1) ∧
    v.curvature = w.curvature ∧ (∀ x, v.spinor x = q x • w.spinor x) ∧
    ∀ x (X : TangentSpace I x), v.potential x X = w.potential x X +
      ((q x).im * mvfderiv I (fun y => (q y).re) x X -
       (q x).re * mvfderiv I (fun y => (q y).im) x X)

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}

/-- The physical field displacement satisfies the center's affine Coulomb
condition and has endpoint Hessian graph norm smaller than ε. -/
def InGraphSlice (g : Background a c) (r : ℝ) (u : Configuration I M)
    (s : ℝ) (v : Configuration I M) (ε : ℝ) : Prop :=
  let ξ : M → Variation := fun x =>
    (g.frame.components v.potential x - g.frame.components u.potential x,
     Real.sqrt (2 * s) • v.spinor x - Real.sqrt (2 * r) • u.spinor x, 0)
  let Lξ := hessian g r u 1 ξ
  (∀ x, (Lξ x).2.2 = 0) ∧
    (∫ x, ‖fiberEquiv (ξ x)‖ ^ 2 + ‖fiberEquiv (Lξ x)‖ ^ 2 ∂g.vol) < ε ^ 2

end Submission.Lib.MonopoleCoulomb
