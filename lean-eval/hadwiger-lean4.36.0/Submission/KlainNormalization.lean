import Submission.SimplexRefinement

open LeanEval.ConvexGeometry
open MeasureTheory
open scoped Classical Pointwise RealInnerProductSpace

namespace Submission

noncomputable def negBody {n : ℕ} (K : ConvexBody (E n)) : ConvexBody (E n) where
  carrier := -(K : Set (E n))
  convex' := K.convex.neg
  isCompact' := K.isCompact.neg
  nonempty' := Set.nonempty_neg.mpr K.nonempty

@[simp] theorem coe_negBody {n : ℕ} (K : ConvexBody (E n)) :
    (negBody K : Set (E n)) = -(K : Set (E n)) := rfl

theorem negBody_image {n : ℕ} (K : ConvexBody (E n)) :
    (negBody K : Set (E n)) =
      (LinearIsometryEquiv.neg ℝ) '' (K : Set (E n)) := by
  rw [coe_negBody, LinearIsometryEquiv.coe_neg, Set.image_neg_eq_neg]

@[simp] theorem valuation_negBody {n : ℕ} (f : valuations n)
    (K : ConvexBody (E n)) :
    (f : ConvexBody (E n) → ℝ) (negBody K) =
      (f : ConvexBody (E n) → ℝ) K := by
  rcases f.2 with ⟨_, _, hinvariant, _⟩
  exact hinvariant K (negBody K) (LinearIsometryEquiv.neg ℝ) (negBody_image K)

@[simp] theorem convexBodyVolume_negBody {n : ℕ} (K : ConvexBody (E n)) :
    Helpers.convexBodyVolume (negBody K) = Helpers.convexBodyVolume K :=
  Helpers.convexBodyVolume_linearIsometry_invariant K (negBody K)
    (LinearIsometryEquiv.neg ℝ) (negBody_image K)

noncomputable def coordinateUnitCube (n : ℕ) : ConvexBody (E n) where
  carrier := parallelepiped (EuclideanSpace.basisFun (Fin n) ℝ)
  convex' := convex_parallelepiped _
  isCompact' := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.parallelepiped.isCompact
  nonempty' := by
    rcases (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.parallelepiped.interior_nonempty with
      ⟨x, hx⟩
    exact ⟨x, interior_subset hx⟩

@[simp] theorem coe_coordinateUnitCube (n : ℕ) :
    (coordinateUnitCube n : Set (E n)) =
      parallelepiped (EuclideanSpace.basisFun (Fin n) ℝ) := rfl

@[simp] theorem convexBodyVolume_coordinateUnitCube (n : ℕ) :
    Helpers.convexBodyVolume (coordinateUnitCube n) = 1 := by
  unfold Helpers.convexBodyVolume Measure.real
  change (volume (parallelepiped (EuclideanSpace.basisFun (Fin n) ℝ))).toReal = 1
  rw [(EuclideanSpace.basisFun (Fin n) ℝ).volume_parallelepiped]
  rfl

noncomputable def volumeValuation (n : ℕ) : valuations n :=
  intrinsicValuation n (Fin.last n)

@[simp] theorem volumeValuation_apply {n : ℕ} (K : ConvexBody (E n)) :
    (volumeValuation n : ConvexBody (E n) → ℝ) K =
      Helpers.convexBodyVolume K := by
  rw [volumeValuation, intrinsicValuation_apply, intrinsicVolumeCandidate_top]

theorem volumeValuation_isSimple (n : ℕ) :
    IsSimpleValuation (volumeValuation n : ConvexBody (E n) → ℝ) := by
  simpa [volumeValuation] using intrinsicValuation_top_isSimple n

noncomputable def normalizeSimpleValuation {n : ℕ} (f : valuations n) : valuations n :=
  f - ((f : ConvexBody (E n) → ℝ) (coordinateUnitCube n)) • volumeValuation n

@[simp] theorem normalizeSimpleValuation_apply {n : ℕ} (f : valuations n)
    (K : ConvexBody (E n)) :
    (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) K =
      (f : ConvexBody (E n) → ℝ) K -
        (f : ConvexBody (E n) → ℝ) (coordinateUnitCube n) *
          Helpers.convexBodyVolume K := by
  simp [normalizeSimpleValuation]

@[simp] theorem normalizeSimpleValuation_cube {n : ℕ} (f : valuations n) :
    (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) (coordinateUnitCube n) = 0 := by
  simp

theorem normalizeSimpleValuation_isSimple {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ)) :
    IsSimpleValuation (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) := by
  intro K hK
  rw [normalizeSimpleValuation_apply, hsimple K hK,
    convexBodyVolume_eq_zero_of_affineSpan_ne_top K hK]
  ring

@[simp] theorem normalizeSimpleValuation_negBody {n : ℕ} (f : valuations n)
    (K : ConvexBody (E n)) :
    (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) (negBody K) =
      (normalizeSimpleValuation f : ConvexBody (E n) → ℝ) K := by
  simp [valuation_negBody, convexBodyVolume_negBody]

end Submission
