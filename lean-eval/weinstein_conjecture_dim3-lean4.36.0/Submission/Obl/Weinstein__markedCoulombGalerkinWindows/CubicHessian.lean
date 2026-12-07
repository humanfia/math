-- Adapted from this LOT tree, o070/x0171 at deb4397, CubicHessian.lean.
import Mathlib

/-! Differentiation of a force that is affine plus quadratic in the field,
with the test vector paired in the measured inner product. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows

open scoped RealInnerProductSpace
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y]

theorem cubic_hessian (J T : V →L[ℝ] Y) (B : V →L[ℝ] V →L[ℝ] Y) (p : Y) (f : V → ℝ)
    (grad : ∀ x, HasFDerivAt f ((innerSL ℝ (T x + B x x + p)).comp J) x) (x v w : V) :
    fderiv ℝ (fderiv ℝ f) x v w = ⟪T v + B x v + B v x, J w⟫ := by
  let R : Y →L[ℝ] V →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ V Y ℝ).flip J).comp (innerSL ℝ)
  have he : fderiv ℝ f = fun z => R (T z + B z z + p) := funext fun z => (grad z).fderiv
  have d := R.hasFDerivAt.comp x
    ((T.hasFDerivAt.add (B.hasFDerivAt.clm_apply (hasFDerivAt_id x))).add_const p)
  rw [he]
  change HasFDerivAt (fun z => R (T z + B z z + p)) _ x at d
  rw [d.fderiv]
  change ⟪T v + (_+_),J w⟫ = _
  congr 1
  change T v + (B x v + B v x) = _
  abel

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
