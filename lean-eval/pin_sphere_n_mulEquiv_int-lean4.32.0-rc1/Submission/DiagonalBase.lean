import Submission.CircleFundamentalGroup
import Submission.HomotopyMap

noncomputable section

namespace Submission.DiagonalBase

abbrev RealCircle :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The standard real-linear isometry from `ℝ²` to `ℂ`. -/
def complexOfEuclideanPlane :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The real two-coordinate model of the unit circle is homeomorphic to
Mathlib's complex unit circle. -/
def realCircleHomeomorph : RealCircle ≃ₜ Circle :=
  complexOfEuclideanPlane.toHomeomorph.subtype fun v => by
    change dist v 0 = 1 ↔ dist (complexOfEuclideanPlane v) 0 = 1
    simp only [dist_zero_right]
    rw [complexOfEuclideanPlane.norm_map]

/-- The first homotopy group of the concrete real circle is infinite cyclic
at every basepoint. -/
def piOneRealCircleMulEquivInt (x : RealCircle) :
    HomotopyGroup.Pi 1 RealCircle x ≃* Multiplicative ℤ :=
  (HomotopyMap.homotopyGroupMulEquiv
      (N := Fin 1) realCircleHomeomorph rfl).trans <|
    HomotopyGroup.pi1MulEquivFundamentalGroup.trans <|
      CircleFundamentalGroup.circleFundamentalGroupMulEquivInt
        (realCircleHomeomorph x)

theorem piOneRealCircleNonemptyMulEquivInt (x : RealCircle) :
    Nonempty (HomotopyGroup.Pi 1 RealCircle x ≃* Multiplicative ℤ) :=
  ⟨piOneRealCircleMulEquivInt x⟩

end Submission.DiagonalBase
