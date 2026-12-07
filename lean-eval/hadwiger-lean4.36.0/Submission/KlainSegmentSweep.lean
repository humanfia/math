import Submission.KlainSlabSubdivision

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

theorem slantVector_neg {n : ℕ} (horizontal : E n) (height : ℝ) :
    slantVector (-horizontal) (-height) = -slantVector horizontal height := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem slantedPrism_reverse {n : ℕ} (root : ConvexBody (E n))
    (horizontal : E n) (height : ℝ) :
    slantedPrism root horizontal height =
      translateBody (slantedPrism root (-horizontal) (-height))
        (slantVector horizontal height) := by
  ext y
  rw [coe_translateBody]
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    change x ∈ root at hx
    change t ∈ Set.Icc (0 : ℝ) 1 at ht
    have hrev : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨slantedPrismLinearMap n (-horizontal) (-height) (x, 1 - t), ?_, ?_⟩
    · exact ⟨(x, 1 - t), ⟨hx, hrev⟩, rfl⟩
    · rw [slantedPrismLinearMap_apply, slantedPrismLinearMap_apply, slantVector_neg]
      module
  · rintro ⟨_, ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, rfl⟩
    change x ∈ root at hx
    change t ∈ Set.Icc (0 : ℝ) 1 at ht
    have hrev : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨(x, 1 - t), ⟨hx, hrev⟩, ?_⟩
    rw [slantedPrismLinearMap_apply, slantedPrismLinearMap_apply, slantVector_neg]
    module

theorem slantedPrism_height_zero_affineSpan_ne_top {n : ℕ}
    (root : ConvexBody (E n)) (horizontal : E n) :
    affineSpan ℝ (slantedPrism root horizontal 0 : Set (E (n + 1))) ≠ ⊤ := by
  have hsubset : (slantedPrism root horizontal 0 : Set (E (n + 1))) ⊆
      boxCoordinateHyperplane (Fin.last n) 0 := by
    rintro y ⟨⟨x, t⟩, ⟨_, _⟩, rfl⟩
    apply (mem_boxCoordinateHyperplane_iff (Fin.last n) 0 _).2
    simp [slantedPrismLinearMap_apply]
  have hle : affineSpan ℝ (slantedPrism root horizontal 0 : Set (E (n + 1))) ≤
      boxCoordinateHyperplane (Fin.last n) 0 := affineSpan_le.mpr hsubset
  intro htop
  apply boxCoordinateHyperplane_ne_top (Fin.last n) 0
  apply top_unique
  rw [← htop]
  exact hle

theorem simpleValuation_slantedPrism_eq_zero_all_heights {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ) :
    (f : ConvexBody (E (n + 1)) → ℝ)
      (slantedPrism root horizontal height) = 0 := by
  rcases lt_trichotomy height 0 with hneg | hzero | hpos
  · calc
      (f : ConvexBody (E (n + 1)) → ℝ)
          (slantedPrism root horizontal height) =
          (f : ConvexBody (E (n + 1)) → ℝ)
            (translateBody (slantedPrism root (-horizontal) (-height))
              (slantVector horizontal height)) := by
        apply congrArg (f : ConvexBody (E (n + 1)) → ℝ)
        exact slantedPrism_reverse root horizontal height
      _ = (f : ConvexBody (E (n + 1)) → ℝ)
          (slantedPrism root (-horizontal) (-height)) :=
        valuation_translateBody f _ _
      _ = 0 := simpleValuation_slantedPrism_eq_zero_of_lower_classification
        hlower f hsimple hcube root (-horizontal) (-height) (neg_pos.mpr hneg)
  · subst height
    exact hsimple _ (slantedPrism_height_zero_affineSpan_ne_top root horizontal)
  · exact simpleValuation_slantedPrism_eq_zero_of_lower_classification
      hlower f hsimple hcube root horizontal height hpos

noncomputable def framedFacetPrism {n : ℕ}
    (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (translation : E (n + 1)) : ConvexBody (E (n + 1)) :=
  translateBody
    (linearIsometryBody ambientFrame
      (slantedPrism (linearIsometryBody baseFrame root) horizontal height))
    translation

@[simp] theorem valuation_framedFacetPrism {n : ℕ} (f : valuations (n + 1))
    (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (translation : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ)
        (framedFacetPrism baseFrame ambientFrame root horizontal height translation) =
      (f : ConvexBody (E (n + 1)) → ℝ)
        (slantedPrism (linearIsometryBody baseFrame root) horizontal height) := by
  rw [framedFacetPrism, valuation_translateBody, valuation_linearIsometryBody]

theorem simpleValuation_framedFacetPrism_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (translation : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ)
      (framedFacetPrism baseFrame ambientFrame root horizontal height translation) = 0 := by
  rw [valuation_framedFacetPrism]
  exact simpleValuation_slantedPrism_eq_zero_all_heights
    hlower f hsimple hcube (linearIsometryBody baseFrame root) horizontal height

noncomputable def facetPrismHorizontal {n : ℕ}
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (segment : E (n + 1)) : E n :=
  hyperplaneProjectionLinearMap n (ambientFrame.symm segment)

noncomputable def facetPrismHeight {n : ℕ}
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (segment : E (n + 1)) : ℝ :=
  ambientFrame.symm segment (Fin.last n)

theorem ambientFrame_slantVector_facetCoordinates {n : ℕ}
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (segment : E (n + 1)) :
    ambientFrame
        (slantVector (facetPrismHorizontal ambientFrame segment)
          (facetPrismHeight ambientFrame segment)) = segment := by
  have hdecomposition := cylinder_decomposition n (ambientFrame.symm segment)
  rw [← ambientFrame.apply_symm_apply segment]
  apply congrArg ambientFrame
  simpa [slantVector, cylinderLinearMap, facetPrismHorizontal, facetPrismHeight]
    using hdecomposition

noncomputable def facetPrism {n : ℕ}
    (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (segment translation : E (n + 1)) :
    ConvexBody (E (n + 1)) :=
  framedFacetPrism baseFrame ambientFrame root
    (facetPrismHorizontal ambientFrame segment)
    (facetPrismHeight ambientFrame segment) translation

@[simp] theorem coe_facetPrism {n : ℕ}
    (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (segment translation : E (n + 1)) :
    (facetPrism baseFrame ambientFrame root segment translation :
        Set (E (n + 1))) =
      (fun p : E n × ℝ =>
        ambientFrame (hyperplaneEmbedding n (baseFrame p.1)) +
          p.2 • segment + translation) ''
        ((root : Set (E n)) ×ˢ Set.Icc 0 1) := by
  rw [facetPrism, framedFacetPrism, coe_translateBody, coe_linearIsometryBody,
    coe_slantedPrism, coe_linearIsometryBody]
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨x, s⟩, ⟨⟨x₀, hx₀, rfl⟩, hs⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(x₀, s), ⟨hx₀, hs⟩, ?_⟩
    rw [slantedPrismLinearMap_apply, map_add, map_smul,
      ambientFrame_slantVector_facetCoordinates]
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    refine ⟨ambientFrame (slantedPrismLinearMap n
        (facetPrismHorizontal ambientFrame segment)
        (facetPrismHeight ambientFrame segment) (baseFrame x, s)), ?_, ?_⟩
    · refine ⟨slantedPrismLinearMap n
          (facetPrismHorizontal ambientFrame segment)
          (facetPrismHeight ambientFrame segment) (baseFrame x, s), ?_, rfl⟩
      exact ⟨(baseFrame x, s), ⟨⟨x, hx, rfl⟩, hs⟩, rfl⟩
    · rw [slantedPrismLinearMap_apply, map_add, map_smul,
        ambientFrame_slantVector_facetCoordinates]

theorem simpleValuation_facetPrism_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (segment translation : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ)
      (facetPrism baseFrame ambientFrame root segment translation) = 0 :=
  simpleValuation_framedFacetPrism_eq_zero hlower f hsimple hcube
    baseFrame ambientFrame root (facetPrismHorizontal ambientFrame segment)
    (facetPrismHeight ambientFrame segment) translation

structure FramedFacetPrismRefinement (n : ℕ) where
  body : ConvexBody (E (n + 1))
  tree : ConvexCutTree body
  framed : ∃ (baseFrame : E n ≃ₗᵢ[ℝ] E n)
    (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
    (root : ConvexBody (E n)) (segment translation : E (n + 1)),
    body = facetPrism baseFrame ambientFrame root segment translation

noncomputable def framedFacetPrismRefinementLeaves {n : ℕ}
    (fringe : List (FramedFacetPrismRefinement n)) :
    List (ConvexBody (E (n + 1))) :=
  fringe.flatMap fun cell => cell.tree.leaves

theorem FramedFacetPrismRefinement.simpleValuation_eq_zero {n : ℕ}
    (cell : FramedFacetPrismRefinement n)
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0) :
    (f : ConvexBody (E (n + 1)) → ℝ) cell.body = 0 := by
  obtain ⟨baseFrame, ambientFrame, root, segment, translation, hframed⟩ := cell.framed
  rw [hframed]
  exact simpleValuation_facetPrism_eq_zero hlower f hsimple hcube
    baseFrame ambientFrame root segment translation

theorem framedFacetPrismRefinementLeaves_simpleValuation_sum_eq_zero {n : ℕ}
    (fringe : List (FramedFacetPrismRefinement n))
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0) :
    ((framedFacetPrismRefinementLeaves fringe).map
      (f : ConvexBody (E (n + 1)) → ℝ)).sum = 0 := by
  induction fringe with
  | nil => simp [framedFacetPrismRefinementLeaves]
  | cons cell fringe ih =>
      rw [show framedFacetPrismRefinementLeaves (cell :: fringe) =
          cell.tree.leaves ++ framedFacetPrismRefinementLeaves fringe by rfl,
        List.map_append, List.sum_append,
        ← cell.tree.simpleValuation_eq_sum f hsimple,
        cell.simpleValuation_eq_zero hlower f hsimple hcube, ih, add_zero]

structure SegmentSweepCertificate {n : ℕ}
    (base swept : ConvexBody (E (n + 1))) where
  sweptTree : ConvexCutTree swept
  baseTree : ConvexCutTree base
  fringe : List (FramedFacetPrismRefinement n)
  leaves_perm : sweptTree.leaves.Perm
    (baseTree.leaves ++ framedFacetPrismRefinementLeaves fringe)

theorem SegmentSweepCertificate.simpleValuation_eq_base {n : ℕ}
    {base swept : ConvexBody (E (n + 1))}
    (certificate : SegmentSweepCertificate base swept)
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0) :
    (f : ConvexBody (E (n + 1)) → ℝ) swept =
      (f : ConvexBody (E (n + 1)) → ℝ) base := by
  rw [certificate.sweptTree.simpleValuation_eq_sum f hsimple]
  calc
    (certificate.sweptTree.leaves.map
        (f : ConvexBody (E (n + 1)) → ℝ)).sum =
        ((certificate.baseTree.leaves ++
            framedFacetPrismRefinementLeaves certificate.fringe).map
          (f : ConvexBody (E (n + 1)) → ℝ)).sum :=
      (certificate.leaves_perm.map (f : ConvexBody (E (n + 1)) → ℝ)).sum_eq
    _ = (certificate.baseTree.leaves.map
          (f : ConvexBody (E (n + 1)) → ℝ)).sum +
        ((framedFacetPrismRefinementLeaves certificate.fringe).map
          (f : ConvexBody (E (n + 1)) → ℝ)).sum := by simp
    _ = (f : ConvexBody (E (n + 1)) → ℝ) base + 0 := by
      rw [← certificate.baseTree.simpleValuation_eq_sum f hsimple,
        framedFacetPrismRefinementLeaves_simpleValuation_sum_eq_zero
          certificate.fringe hlower f hsimple hcube]
    _ = (f : ConvexBody (E (n + 1)) → ℝ) base := add_zero _

theorem SegmentSweepCertificate.normalizeSimpleValuation_eq_base {n : ℕ}
    {base swept : ConvexBody (E (n + 1))}
    (certificate : SegmentSweepCertificate base swept)
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) swept =
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) base :=
  certificate.simpleValuation_eq_base hlower (normalizeSimpleValuation f)
    (normalizeSimpleValuation_isSimple f hsimple) (normalizeSimpleValuation_cube f)

end Submission
