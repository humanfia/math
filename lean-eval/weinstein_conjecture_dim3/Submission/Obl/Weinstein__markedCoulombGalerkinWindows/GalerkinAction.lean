-- Adapted from this LOT tree, o070/x0171 at deb4397, GalerkinAction.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, GalerkinAction.lean.
-- Adapted from this LOT tree, o060/x0156 at 502c950, GalerkinAction.lean.
-- Adapted from this LOT tree, o060/x0157 at ba890a6, GalerkinAction.lean.
-- Adapted from this LOT tree, o058/x0147 at 93e7fb6, GalerkinAction.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, GalerkinAction.lean.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic

/-! # Gradient of the cubic action on a linear trial space -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinAction

open scoped RealInnerProductSpace Gradient

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (J T : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)

/-- Quadratic plus cubic energy in graph coordinates, with measured linear forcing. -/
def energy (f : Y) (x : X) : ℝ :=
  (1/2:ℝ)*⟪T x,J x⟫ + (1/3:ℝ)*⟪B x x,J x⟫ + ⟪f,J x⟫

variable (symm : ∀ v x, ⟪T v,J x⟫ = ⟪T x,J v⟫)
  (cubic : ∀ v x, ⟪B x v + B v x,J x⟫ = 2 * ⟪B x x,J v⟫)
include symm cubic

/-- The derivative is the measured equation paired with the value of the variation. -/
theorem derivative (f : Y) (x : X) :
    HasFDerivAt (energy J T B f) ((innerSL ℝ (T x + B x x + f)).comp J) x := by
  have h₂ := ((T.hasFDerivAt (x := x)).inner ℝ J.hasFDerivAt).const_mul (1/2:ℝ)
  have h₃ := (((B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).inner ℝ J.hasFDerivAt)).const_mul (1/3:ℝ)
  have h₁ := (innerSL ℝ f |>.comp J).hasFDerivAt (x := x)
  convert (h₂.add h₃).add h₁ using 1
  · rfl
  ext v
  change ⟪T x + B x x + f,J v⟫ =
    (1/2:ℝ)*(⟪T x,J v⟫ + ⟪T v,J x⟫) +
    (1/3:ℝ)*(⟪B x x,J v⟫ + ⟪B x v + B v x,J x⟫) + ⟪f,J v⟫
  rw [inner_add_left,inner_add_left,symm,cubic]
  ring

/-- On a trial space carrying the measured metric, the gradient is the
adjoint of the measured inclusion applied to the physical equation. -/
theorem trial_gradient {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [CompleteSpace Y] (L : V →L[ℝ] X) (f : Y) (z : V) :
    HasGradientAt (fun w => energy J T B f (L w))
      ((J.comp L).adjoint (T (L z) + B (L z) (L z) + f)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (derivative J T B symm cubic f (L z)).comp z L.hasFDerivAt using 1
  · rfl
  ext v
  change ⟪(J.comp L).adjoint _,v⟫ = ⟪_,(J.comp L) v⟫
  rw [ContinuousLinearMap.adjoint_inner_left]

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.GalerkinAction
