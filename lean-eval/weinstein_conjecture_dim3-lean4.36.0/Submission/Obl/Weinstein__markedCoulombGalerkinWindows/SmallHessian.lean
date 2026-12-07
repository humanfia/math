-- Adapted from this LOT tree, o070/x0171 at deb4397, SmallHessian.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HarmonicPenalty

/-! Diagonal Hessian bounds in the physical metric. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows

open scoped RealInnerProductSpace ContDiff Gradient
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Hessian of the radial harmonic height is uniformly bounded on the whole window. -/
theorem projection_height_bound (K : Submodule ℝ V) [FiniteDimensional ℝ K] (x v : V) :
    |fderiv ℝ (fderiv ℝ (fun y => HarmonicPenalty.height (K.orthogonalProjectionOnto y))) x v v| ≤
      2 * ‖v‖^2 := by
  let P := K.orthogonalProjectionOnto
  let R : K →L[ℝ] V →L[ℝ] ℝ := ((ContinuousLinearMap.compL ℝ V K ℝ).flip P).comp (innerSL ℝ)
  have first : fderiv ℝ (fun y => HarmonicPenalty.height (P y)) = fun y => R (HarmonicPenalty.force (P y)) :=
    funext fun y => ((HarmonicPenalty.height_derivative (P y)).comp y P.hasFDerivAt).fderiv
  let T := fderiv ℝ (HarmonicPenalty.force : K → K) (P x)
  have df : HasFDerivAt HarmonicPenalty.force T (P x) := (HarmonicPenalty.force_derivative (P x)).differentiableAt.hasFDerivAt
  have du := R.hasFDerivAt.comp x (df.comp x P.hasFDerivAt)
  change |fderiv ℝ (fderiv ℝ (fun y => HarmonicPenalty.height (P y))) x v v| ≤ _
  rw [first,show fderiv ℝ (fun y => R (HarmonicPenalty.force (P y))) x = _ from du.fderiv]
  change |⟪T (P v),P v⟫| ≤ _
  have hn : ‖P v‖ ≤ ‖v‖ := (P.le_opNorm v).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right K.orthogonalProjectionOnto_norm_le (norm_nonneg v))
  have op : ‖T‖ ≤ 2 := HarmonicPenalty.norm_force_derivative _
  calc
    _ ≤ ‖T (P v)‖ * ‖P v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖T‖*‖P v‖)*‖P v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
    _ ≤ (2*‖v‖)*‖v‖ := by gcongr
    _ = _ := by ring

variable [CompleteSpace V]

/-- An operator-norm estimate for the physical gradient derivative controls
the quadratic form on every direction, with the physical norm in both slots. -/
theorem gradient_hessian_bound (m : V → ℝ) (hm : ContDiff ℝ ∞ m) (x v : V) :
    |fderiv ℝ (fderiv ℝ m) x v v| ≤ ‖fderiv ℝ (∇ m) x‖ * ‖v‖^2 := by
  have first : fderiv ℝ m = fun y => innerSL ℝ (∇ m y) := by
    funext y
    exact ((hm.differentiable (by simp) y).hasGradientAt.hasFDerivAt).fderiv
  have smooth : ContDiff ℝ ∞ (∇ m) := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp
    (hm.fderiv_right (m := ∞) (by simp))
  have dh := (innerSL ℝ (E := V)).hasFDerivAt.comp x ((smooth.differentiable (by simp) x).hasFDerivAt)
  rw [first,show fderiv ℝ (fun y => innerSL ℝ (∇ m y)) x = _ from dh.fderiv]
  change |⟪fderiv ℝ (∇ m) x v,v⟫| ≤ _
  apply (abs_real_inner_le_norm _ _).trans
  simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right ((fderiv ℝ (∇ m) x).le_opNorm v) (norm_nonneg v)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
