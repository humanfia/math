/-
Adapted from: here:o204
x0706, FramePhysicalPotential.lean; exact native-to-physical coordinate lift.
-/
import Submission.Lib.K4OriginalGeometricReference.BasePotentialPullback
import Submission.Lib.K4ChartLifting.NormDensity

/-! Lift a native-base potential to the original physical base. The frame
may be a narrowed frame; no isotropic determinant window is assumed. -/

namespace Submission.Lib.K4OriginalGeometricReference.Analytic

open MvPolynomial
open Submission.Lib.K4ChartLifting

noncomputable section

def physicalBaseCoordinates (F : Frame) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  affineBaseCoordinates (fun j => F.obsBase 0 j) F.obsMatrix

theorem physicalBaseCoordinates_degree (F : Frame) (i : Fin 3) :
    (physicalBaseCoordinates F i).totalDegree ≤ 1 :=
  affineBaseCoordinates_degree _ _ _

/-- The physical coordinate polynomials give the SAME original frame's
native base, including its time shift and drift. -/
theorem physicalBaseCoordinates_eval (F : Frame) (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    eval (fun j => z j) (physicalBaseCoordinates F i) = F.obsBase z i := by
  rw [physicalBaseCoordinates, affineBaseCoordinates_eval]
  have hh := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) (F.obsBase_eq z)
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, add_comm] using hh.symm

def physicalBasePotential (F : Frame) (signalScale : ℝ) (P : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  basePotentialPullback (physicalBaseCoordinates F) signalScale P

/-- Lifting a native potential preserves its degree, even for a skew or
narrowed old frame. -/
theorem physicalBasePotential_degree (F : Frame) (signalScale : ℝ)
    (P : MvPolynomial (Fin 3) ℝ) :
    (physicalBasePotential F signalScale P).totalDegree ≤ P.totalDegree :=
  basePotentialPullback_degree _ (physicalBaseCoordinates_degree F) _ _

/-- The signal scaling and the physical-to-native base change are exact.
No potential derivative or height bound is used. -/
theorem physicalBasePotential_eval (F : Frame) (signalScale : ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    eval (fun j => z j) (physicalBasePotential F signalScale P) =
      signalScale * eval (fun j => F.obsBase z j) P := by
  simp only [physicalBasePotential, basePotentialPullback_eval, physicalBaseCoordinates_eval]

end

end Submission.Lib.K4OriginalGeometricReference.Analytic
