-- Adapted from this LOT tree, o070/x0171 at deb4397, ReferenceQuadratic.lean.
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The Hessian of a real symmetric energy in arbitrary linear coordinates. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows

open scoped RealInnerProductSpace
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem half_hessian (A : V →L[ℝ] V) (hA : A.toLinearMap.IsSymmetric) (L : U →L[ℝ] V) (x v w : U) :
    fderiv ℝ (fderiv ℝ (fun y => (1/2:ℝ)*⟪A (L y),L y⟫)) x v w = ⟪A (L v),L w⟫ := by
  let T := A.comp L
  let R := ((ContinuousLinearMap.compL ℝ U V ℝ).flip L).comp ((innerSL ℝ).comp T)
  have grad (y : U) : fderiv ℝ (fun z => (1/2:ℝ)*⟪A (L z),L z⟫) y = R y := by
    have hd := ((T.hasFDerivAt (x := y)).inner ℝ L.hasFDerivAt).const_mul (1/2:ℝ)
    change fderiv ℝ (fun z => (1/2:ℝ)*⟪T z,L z⟫) y = _
    rw [hd.fderiv]
    ext z
    change (1/2:ℝ)*(⟪A (L y),L z⟫ + ⟪A (L z),L y⟫) = ⟪A (L y),L z⟫
    rw [show ⟪A (L z),L y⟫ = ⟪A (L y),L z⟫ from (hA _ _).trans (real_inner_comm _ _)]
    ring
  rw [funext grad,R.fderiv]
  rfl

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
