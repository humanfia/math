import Submission.KlainSymmetricApproximation
import Submission.SimpleValuationOne

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise

namespace Submission

theorem negBody_intervalBody (center : ℝ) (radius : ℝ≥0) :
    negBody (intervalBody center radius) = intervalBody (-center) radius := by
  apply ConvexBody.ext
  ext point
  change point ∈ -(intervalBody center radius : Set (E 1)) ↔
    point ∈ intervalBody (-center) radius
  rw [Set.mem_neg]
  constructor
  · intro hpoint
    have hpoint' := (mem_intervalBody_iff center radius (-point)).mp hpoint
    apply (mem_intervalBody_iff (-center) radius point).mpr
    simp only [PiLp.neg_apply] at hpoint'
    constructor <;> linarith [hpoint'.1, hpoint'.2]
  · intro hpoint
    have hpoint' := (mem_intervalBody_iff (-center) radius point).mp hpoint
    apply (mem_intervalBody_iff center radius (-point)).mpr
    simp only [PiLp.neg_apply]
    constructor <;> linarith [hpoint'.1, hpoint'.2]

theorem convexBodyDualSupport_intervalBody_coordinate
    (center : ℝ) (radius : ℝ≥0) :
    convexBodyDualSupport (intervalBody center radius)
      (EuclideanSpace.proj 0) = center + radius := by
  apply le_antisymm
  · have hpoint := convexBodySupportPoint_mem
      (intervalBody center radius) (EuclideanSpace.proj 0)
    rw [mem_intervalBody_iff] at hpoint
    exact hpoint.2
  · let endpoint : E 1 := EuclideanSpace.single 0 (center + radius)
    have hendpoint : endpoint ∈ intervalBody center radius := by
      rw [mem_intervalBody_iff]
      change center - (radius : ℝ) ≤ center + radius ∧
        center + radius ≤ center + radius
      exact ⟨by linarith [radius.coe_nonneg], le_rfl⟩
    have hle := le_convexBodyDualSupport
      (intervalBody center radius) (EuclideanSpace.proj 0) hendpoint
    change endpoint 0 ≤
      convexBodyDualSupport (intervalBody center radius)
        (EuclideanSpace.proj 0) at hle
    simpa only [endpoint, PiLp.single_apply, if_pos] using hle

theorem intervalBody_center_eq_zero_of_negBody_eq
    (center : ℝ) (radius : ℝ≥0)
    (hsymmetric : negBody (intervalBody center radius) =
      intervalBody center radius) :
    center = 0 := by
  have hsupport := congrArg
    (fun body : ConvexBody (E 1) =>
      convexBodyDualSupport body (EuclideanSpace.proj 0)) hsymmetric
  rw [negBody_intervalBody,
    convexBodyDualSupport_intervalBody_coordinate,
    convexBodyDualSupport_intervalBody_coordinate] at hsupport
  linarith

theorem strongDual_norm_eq_abs_basis_one
    (functional : StrongDual ℝ (E 1)) :
    ‖functional‖ =
      |functional (EuclideanSpace.single (0 : Fin 1) 1)| := by
  apply le_antisymm
  · apply functional.opNorm_le_bound (abs_nonneg _)
    intro point
    have hpoint : point = point 0 •
        EuclideanSpace.single (0 : Fin 1) 1 := by
      apply PiLp.ext
      intro coordinate
      have hcoordinate : coordinate = 0 := Subsingleton.elim _ _
      subst coordinate
      simp
    rw [hpoint, map_smul, norm_smul, norm_smul, Real.norm_eq_abs]
    simp only [PiLp.norm_single, norm_one]
    rw [Real.norm_eq_abs]
    rw [mul_one, mul_comm]
  · have hle := functional.le_opNorm
      (EuclideanSpace.single (0 : Fin 1) 1)
    simpa only [Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one] using hle

theorem intervalBody_zero_eq_centeredSegmentBody (radius : ℝ≥0) :
    intervalBody 0 radius =
      centeredSegmentBody
        ((radius : ℝ) • EuclideanSpace.single (0 : Fin 1) 1) := by
  apply convexBody_eq_of_dualSupport_eq
  intro functional
  rw [intervalBody_zero_eq_smul_unitBall,
    convexBodyDualSupport_scaledUnitBall,
    convexBodyDualSupport_centeredSegmentBody,
    map_smul, strongDual_norm_eq_abs_basis_one]
  simp only [smul_eq_mul, abs_mul, abs_of_nonneg radius.coe_nonneg]

theorem originSymmetric_isSmoothCenteredCosineApproximable_zero
    (body : ConvexBody (E 0)) :
    IsSmoothCenteredCosineApproximable body := by
  rw [Subsingleton.elim body (0 : ConvexBody (E 0))]
  exact (isSmoothCenteredCosineBody_zero 0).isApproximable

theorem originSymmetric_isSmoothCenteredCosineApproximable_one
    (body : ConvexBody (E 1)) (hsymmetric : negBody body = body) :
    IsSmoothCenteredCosineApproximable body := by
  obtain ⟨center, radius, rfl⟩ := exists_eq_intervalBody body
  have hcenter := intervalBody_center_eq_zero_of_negBody_eq
    center radius hsymmetric
  subst center
  rw [intervalBody_zero_eq_centeredSegmentBody]
  exact centeredSegmentBody_isSmoothCenteredCosineApproximable _

theorem normalizeSimpleValuation_originSymmetric_eq_zero_one
    (hlower : NormalizedSimpleClassification 0) (f : valuations 1)
    (hsimple : IsSimpleValuation (f : ConvexBody (E 1) → ℝ))
    (body : ConvexBody (E 1)) (hsymmetric : negBody body = body) :
    (normalizeSimpleValuation f : ConvexBody (E 1) → ℝ) body = 0 := by
  exact normalizeSimpleValuation_smoothCenteredCosineApproximable_eq_zero
    hlower f hsimple body
      (originSymmetric_isSmoothCenteredCosineApproximable_one body hsymmetric)

end Submission
