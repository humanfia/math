import Submission.ConvexCutTree
import Submission.ZeroDimensional

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

def NormalizedSimpleClassification (n : ℕ) : Prop :=
  ∀ f : valuations n,
    IsSimpleValuation (f : ConvexBody (E n) → ℝ) →
    (f : ConvexBody (E n) → ℝ) (coordinateUnitCube n) = 0 →
    ∀ K : ConvexBody (E n), (f : ConvexBody (E n) → ℝ) K = 0

theorem normalizedSimpleClassification_zero : NormalizedSimpleClassification 0 := by
  intro f _ hcube K
  rw [Subsingleton.elim K (coordinateUnitCube 0)]
  exact hcube

noncomputable def orientedRightCylinder {n : ℕ}
    (e : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) (K : ConvexBody (E n))
    (h : ℝ≥0) (t : E (n + 1)) : ConvexBody (E (n + 1)) :=
  translateBody (linearIsometryBody e (verticalCylinder K h)) t

@[simp] theorem coe_orientedRightCylinder {n : ℕ}
    (e : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) (K : ConvexBody (E n))
    (h : ℝ≥0) (t : E (n + 1)) :
    (orientedRightCylinder e K h t : Set (E (n + 1))) =
      (fun x => x + t) '' (e '' (verticalCylinder K h : Set (E (n + 1)))) := rfl

@[simp] theorem valuation_orientedRightCylinder {n : ℕ} (f : valuations (n + 1))
    (e : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) (K : ConvexBody (E n))
    (h : ℝ≥0) (t : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ) (orientedRightCylinder e K h t) =
      (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K h) := by
  rw [orientedRightCylinder, valuation_translateBody, valuation_linearIsometryBody]

theorem simpleValuation_orientedRightCylinder_eq_zero_of_lower_classification {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ) (coordinateUnitCube (n + 1)) = 0)
    (e : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) (K : ConvexBody (E n))
    (h : ℝ≥0) (t : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ) (orientedRightCylinder e K h t) = 0 := by
  rw [valuation_orientedRightCylinder]
  exact simpleValuation_verticalCylinder_eq_zero_of_lower_classification f hsimple hcube
    hlower K h

theorem normalizeSimpleValuation_orientedRightCylinder_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (e : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) (K : ConvexBody (E n))
    (h : ℝ≥0) (t : E (n + 1)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
      (orientedRightCylinder e K h t) = 0 :=
  simpleValuation_orientedRightCylinder_eq_zero_of_lower_classification hlower
    (normalizeSimpleValuation f) (normalizeSimpleValuation_isSimple f hsimple)
    (normalizeSimpleValuation_cube f) e K h t

end Submission
