import Submission.KlainSegmentAddition

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable def polytopeSupportValue {n : ℕ} (vertices : Finset (E n))
    (hvertices : vertices.Nonempty) (normal : E n) : ℝ :=
  vertices.sup' hvertices (fun vertex => ⟪normal, vertex⟫)

noncomputable def polytopeSupportVertices {n : ℕ} (vertices : Finset (E n))
    (hvertices : vertices.Nonempty) (normal : E n) : Finset (E n) :=
  vertices.filter fun vertex =>
    ⟪normal, vertex⟫ = polytopeSupportValue vertices hvertices normal

theorem inner_le_polytopeSupportValue_of_mem {n : ℕ}
    {vertices : Finset (E n)} (hvertices : vertices.Nonempty)
    (normal : E n) {vertex : E n} (hvertex : vertex ∈ vertices) :
    ⟪normal, vertex⟫ ≤ polytopeSupportValue vertices hvertices normal :=
  Finset.le_sup' (fun point : E n => ⟪normal, point⟫) hvertex

@[simp] theorem mem_polytopeSupportVertices_iff {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal vertex : E n) :
    vertex ∈ polytopeSupportVertices vertices hvertices normal ↔
      vertex ∈ vertices ∧
        ⟪normal, vertex⟫ = polytopeSupportValue vertices hvertices normal := by
  simp [polytopeSupportVertices]

theorem polytopeSupportVertices_nonempty {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) :
    (polytopeSupportVertices vertices hvertices normal).Nonempty := by
  obtain ⟨vertex, hvertex, hmax⟩ :=
    Finset.exists_mem_eq_sup' hvertices (fun point : E n => ⟪normal, point⟫)
  refine Finset.filter_nonempty_iff.mpr ⟨vertex, hvertex, ?_⟩
  exact hmax.symm

noncomputable def polytopeExposedFace {n : ℕ} (vertices : Finset (E n))
    (hvertices : vertices.Nonempty) (normal : E n) : ConvexBody (E n) :=
  polytopeBody (polytopeSupportVertices vertices hvertices normal)
    (polytopeSupportVertices_nonempty vertices hvertices normal)

@[simp] theorem coe_polytopeExposedFace {n : ℕ} (vertices : Finset (E n))
    (hvertices : vertices.Nonempty) (normal : E n) :
    (polytopeExposedFace vertices hvertices normal : Set (E n)) =
      convexHull ℝ (polytopeSupportVertices vertices hvertices normal : Set (E n)) :=
  rfl

theorem isPolytopeBody_polytopeExposedFace {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) :
    IsPolytopeBody (polytopeExposedFace vertices hvertices normal) :=
  ⟨polytopeSupportVertices vertices hvertices normal,
    polytopeSupportVertices_nonempty vertices hvertices normal, rfl⟩

theorem polytopeExposedFace_subset_polytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) :
    (polytopeExposedFace vertices hvertices normal : Set (E n)) ⊆
      polytopeBody vertices hvertices := by
  rw [coe_polytopeExposedFace, coe_polytopeBody]
  apply convexHull_mono
  intro vertex hvertex
  exact (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp hvertex |>.1

theorem polytopeExposedFace_inner_eq {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) {x : E n}
    (hx : x ∈ polytopeExposedFace vertices hvertices normal) :
    ⟪normal, x⟫ = polytopeSupportValue vertices hvertices normal := by
  rw [show x ∈ polytopeExposedFace vertices hvertices normal ↔
      x ∈ (polytopeExposedFace vertices hvertices normal : Set (E n)) by rfl,
    coe_polytopeExposedFace] at hx
  apply convexHull_min ?_ (convex_hyperplane (innerSL ℝ normal).toLinearMap.isLinear _ ) hx
  intro vertex hvertex
  exact (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp hvertex |>.2

theorem inner_le_polytopeSupportValue_of_mem_polytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) {x : E n} (hx : x ∈ polytopeBody vertices hvertices) :
    ⟪normal, x⟫ ≤ polytopeSupportValue vertices hvertices normal := by
  rw [show x ∈ polytopeBody vertices hvertices ↔
      x ∈ (polytopeBody vertices hvertices : Set (E n)) by rfl,
    coe_polytopeBody] at hx
  apply convexHull_min ?_
    (convex_halfSpace_le (innerSL ℝ normal).toLinearMap.isLinear _) hx
  intro vertex hvertex
  exact inner_le_polytopeSupportValue_of_mem hvertices normal hvertex

theorem mem_polytopeExposedFace_of_mem_polytopeBody_of_inner_eq {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) {x : E n} (hxbody : x ∈ polytopeBody vertices hvertices)
    (hxinner : ⟪normal, x⟫ = polytopeSupportValue vertices hvertices normal) :
    x ∈ polytopeExposedFace vertices hvertices normal := by
  rw [show x ∈ polytopeBody vertices hvertices ↔
      x ∈ (polytopeBody vertices hvertices : Set (E n)) by rfl,
    coe_polytopeBody, Finset.mem_convexHull'] at hxbody
  obtain ⟨weights, hweights_nonneg, hweights_sum, hweighted_sum⟩ := hxbody
  have hinner_sum :
      ∑ vertex ∈ vertices, weights vertex * ⟪normal, vertex⟫ = ⟪normal, x⟫ := by
    rw [← hweighted_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro vertex _
    exact (inner_smul_right normal vertex (weights vertex)).symm
  have hgap_sum :
      ∑ vertex ∈ vertices,
          weights vertex *
            (polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫) = 0 := by
    calc
      ∑ vertex ∈ vertices,
          weights vertex *
            (polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫) =
          polytopeSupportValue vertices hvertices normal *
              (∑ vertex ∈ vertices, weights vertex) -
            ∑ vertex ∈ vertices, weights vertex * ⟪normal, vertex⟫ := by
              simp_rw [mul_sub]
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
              apply congrArg₂ (· - ·) ?_ rfl
              apply Finset.sum_congr rfl
              intro vertex _
              ring
      _ = 0 := by rw [hweights_sum, hinner_sum, hxinner]; ring
  have hgap_nonneg : ∀ vertex ∈ vertices,
      0 ≤ weights vertex *
        (polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫) := by
    intro vertex hvertex
    exact mul_nonneg (hweights_nonneg vertex hvertex)
      (sub_nonneg.mpr (inner_le_polytopeSupportValue_of_mem hvertices normal hvertex))
  have hgap_term_zero :=
    (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hgap_sum
  have hweights_zero : ∀ vertex ∈ vertices,
      vertex ∉ polytopeSupportVertices vertices hvertices normal → weights vertex = 0 := by
    intro vertex hvertex hvertex_not_support
    have hinner_ne :
        ⟪normal, vertex⟫ ≠ polytopeSupportValue vertices hvertices normal := by
      intro hinner
      apply hvertex_not_support
      exact (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mpr
        ⟨hvertex, hinner⟩
    have hinner_lt :
        ⟪normal, vertex⟫ < polytopeSupportValue vertices hvertices normal :=
      lt_of_le_of_ne (inner_le_polytopeSupportValue_of_mem hvertices normal hvertex) hinner_ne
    have hgap_pos :
        0 < polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫ :=
      sub_pos.mpr hinner_lt
    exact (mul_eq_zero.mp (hgap_term_zero vertex hvertex)).resolve_right hgap_pos.ne'
  rw [show x ∈ polytopeExposedFace vertices hvertices normal ↔
      x ∈ (polytopeExposedFace vertices hvertices normal : Set (E n)) by rfl,
    coe_polytopeExposedFace, Finset.mem_convexHull']
  refine ⟨weights, ?_, ?_, ?_⟩
  · intro vertex hvertex
    exact hweights_nonneg vertex
      ((mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp hvertex).1
  · calc
      ∑ vertex ∈ polytopeSupportVertices vertices hvertices normal, weights vertex =
          ∑ vertex ∈ vertices, weights vertex := by
            apply Finset.sum_subset
            · exact fun _ hvertex =>
                (mem_polytopeSupportVertices_iff vertices hvertices normal _).mp hvertex |>.1
            · exact hweights_zero
      _ = 1 := hweights_sum
  · calc
      ∑ vertex ∈ polytopeSupportVertices vertices hvertices normal,
          weights vertex • vertex =
          ∑ vertex ∈ vertices, weights vertex • vertex := by
            apply Finset.sum_subset
            · exact fun _ hvertex =>
                (mem_polytopeSupportVertices_iff vertices hvertices normal _).mp hvertex |>.1
            · intro vertex hvertex hvertex_not_support
              rw [hweights_zero vertex hvertex hvertex_not_support, zero_smul]
      _ = x := hweighted_sum

theorem coe_polytopeExposedFace_eq_supportSection {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) :
    (polytopeExposedFace vertices hvertices normal : Set (E n)) =
      {x | x ∈ polytopeBody vertices hvertices ∧
        ⟪normal, x⟫ = polytopeSupportValue vertices hvertices normal} := by
  ext x
  constructor
  · intro hx
    exact ⟨polytopeExposedFace_subset_polytopeBody vertices hvertices normal hx,
      polytopeExposedFace_inner_eq vertices hvertices normal hx⟩
  · rintro ⟨hxbody, hxinner⟩
    exact mem_polytopeExposedFace_of_mem_polytopeBody_of_inner_eq
      vertices hvertices normal hxbody hxinner

noncomputable def innerAffineHyperplane {n : ℕ} (normal point : E n) :
    AffineSubspace ℝ (E n) :=
  AffineSubspace.mk' point (LinearMap.ker (innerSL ℝ normal).toLinearMap)

@[simp] theorem mem_innerAffineHyperplane_iff {n : ℕ}
    (normal point x : E n) :
    x ∈ innerAffineHyperplane normal point ↔ ⟪normal, x⟫ = ⟪normal, point⟫ := by
  rw [innerAffineHyperplane, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change ⟪normal, x - point⟫ = 0 ↔ _
  rw [inner_sub_right]
  exact sub_eq_zero

theorem innerAffineHyperplane_ne_top {n : ℕ} {normal : E n}
    (hnormal : normal ≠ 0) (point : E n) :
    innerAffineHyperplane normal point ≠ ⊤ := by
  have houtside : point + normal ∉ innerAffineHyperplane normal point := by
    rw [mem_innerAffineHyperplane_iff, inner_add_right]
    intro heq
    apply ((inner_self_ne_zero (𝕜 := ℝ)).mpr hnormal)
    linarith
  intro htop
  apply houtside
  rw [htop]
  exact AffineSubspace.mem_top ℝ _ _

theorem polytopeExposedFace_affineSpan_ne_top {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    {normal : E n} (hnormal : normal ≠ 0) :
    affineSpan ℝ (polytopeExposedFace vertices hvertices normal : Set (E n)) ≠ ⊤ := by
  let point := (polytopeSupportVertices_nonempty vertices hvertices normal).choose
  have hpoint :=
    (polytopeSupportVertices_nonempty vertices hvertices normal).choose_spec
  have hpoint_inner :
      ⟪normal, point⟫ = polytopeSupportValue vertices hvertices normal :=
    (mem_polytopeSupportVertices_iff vertices hvertices normal point).mp hpoint |>.2
  have hsubset :
      (polytopeExposedFace vertices hvertices normal : Set (E n)) ⊆
        innerAffineHyperplane normal point := by
    intro x hx
    change x ∈ innerAffineHyperplane normal point
    rw [mem_innerAffineHyperplane_iff, hpoint_inner]
    exact polytopeExposedFace_inner_eq vertices hvertices normal hx
  have hle :
      affineSpan ℝ (polytopeExposedFace vertices hvertices normal : Set (E n)) ≤
        innerAffineHyperplane normal point :=
    affineSpan_le.mpr hsubset
  intro htop
  apply innerAffineHyperplane_ne_top hnormal point
  apply top_unique
  rw [← htop]
  exact hle

theorem exists_framed_hyperplaneBody_of_affineSpan_ne_top {n : ℕ}
    (base : ConvexBody (E (n + 1)))
    (hbase : affineSpan ℝ (base : Set (E (n + 1))) ≠ ⊤) :
    ∃ (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
      (root : ConvexBody (E n)) (translation : E (n + 1)),
      (base : Set (E (n + 1))) =
        (fun x : E n => ambientFrame (hyperplaneEmbedding n x) + translation) ''
          (root : Set (E n)) := by
  obtain ⟨point, hpoint⟩ := base.nonempty
  let affineHull := affineSpan ℝ (base : Set (E (n + 1)))
  have haffineHullNonempty : (affineHull : Set (E (n + 1))).Nonempty :=
    ⟨point, subset_affineSpan ℝ (base : Set (E (n + 1))) hpoint⟩
  have hdirection : affineHull.direction ≠ ⊤ := by
    intro htop
    apply hbase
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty haffineHullNonempty).mp htop
  have horthogonal : affineHull.directionᗮ ≠ ⊥ := by
    intro hbot
    exact hdirection (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨normal, hnormal_orthogonal, hnormal⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot horthogonal
  let translated := translateBody base (-point)
  let frame := hyperplaneIsometryOfNormal n hnormal
  let transformed := linearIsometryBody frame translated
  have htranslatedNormal : ∀ x ∈ translated, x ∈ (ℝ ∙ normal)ᗮ := by
    rintro x ⟨y, hybase, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simpa only [← sub_eq_add_neg, vsub_eq_sub] using
      Submodule.inner_right_of_mem_orthogonal
        (AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ (base : Set (E (n + 1))) hybase)
          (subset_affineSpan ℝ (base : Set (E (n + 1))) hpoint))
        hnormal_orthogonal
  have htransformedLast : ∀ x ∈ transformed, x (Fin.last n) = 0 := by
    rintro x ⟨y, hy, rfl⟩
    exact hyperplaneIsometryOfNormal_apply_last n hnormal y
      (htranslatedNormal y hy)
  let root := lowerHyperplaneBody transformed
  have hhyperplane : hyperplaneBody root = transformed :=
    hyperplaneBody_lowerHyperplaneBody transformed htransformedLast
  refine ⟨frame.symm, root, point, ?_⟩
  ext x
  constructor
  · intro hx
    have hxtranslated : x - point ∈ translated := by
      change x - point ∈ translateBody base (-point)
      rw [mem_translateBody_iff]
      change x - point - -point ∈ (base : Set (E (n + 1)))
      simpa only [sub_neg_eq_add, sub_add_cancel] using hx
    have hxtransformed : frame (x - point) ∈ transformed := by
      change frame (x - point) ∈ (transformed : Set (E (n + 1)))
      rw [coe_linearIsometryBody]
      exact ⟨x - point, hxtranslated, rfl⟩
    have hxhyperplane : frame (x - point) ∈ hyperplaneBody root := by
      rw [hhyperplane]
      exact hxtransformed
    change frame (x - point) ∈
      (hyperplaneBody root : Set (E (n + 1))) at hxhyperplane
    rw [coe_hyperplaneBody] at hxhyperplane
    obtain ⟨z, hz, hz_eq⟩ := hxhyperplane
    refine ⟨z, hz, ?_⟩
    change frame.symm (hyperplaneEmbedding n z) + point = x
    rw [hz_eq, frame.symm_apply_apply]
    module
  · rintro ⟨z, hz, rfl⟩
    have hz_hyperplane : hyperplaneEmbedding n z ∈ hyperplaneBody root := by
      change hyperplaneEmbedding n z ∈ (hyperplaneBody root : Set (E (n + 1)))
      rw [coe_hyperplaneBody]
      exact ⟨z, hz, rfl⟩
    have hz_transformed : hyperplaneEmbedding n z ∈ transformed := by
      rw [← hhyperplane]
      exact hz_hyperplane
    change hyperplaneEmbedding n z ∈
      (transformed : Set (E (n + 1))) at hz_transformed
    rw [coe_linearIsometryBody] at hz_transformed
    obtain ⟨y, hytranslated, hy_eq⟩ := hz_transformed
    have hybase : y + point ∈ base := by
      change y ∈ translateBody base (-point) at hytranslated
      rw [mem_translateBody_iff] at hytranslated
      simpa only [sub_neg_eq_add] using hytranslated
    have hy : y = frame.symm (hyperplaneEmbedding n z) := by
      rw [← hy_eq, frame.symm_apply_apply]
    change frame.symm (hyperplaneEmbedding n z) + point ∈
      (base : Set (E (n + 1)))
    rw [← hy]
    exact hybase

theorem exists_facetPrism_eq_segmentSweep_of_affineSpan_ne_top {n : ℕ}
    (base : ConvexBody (E (n + 1)))
    (hbase : affineSpan ℝ (base : Set (E (n + 1))) ≠ ⊤)
    (segment : E (n + 1)) :
    ∃ (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
      (root : ConvexBody (E n)) (translation : E (n + 1)),
      segmentSweep base segment =
        facetPrism (LinearIsometryEquiv.refl ℝ (E n)) ambientFrame root
          segment translation := by
  obtain ⟨ambientFrame, root, translation, hbase_frame⟩ :=
    exists_framed_hyperplaneBody_of_affineSpan_ne_top base hbase
  refine ⟨ambientFrame, root, translation, ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, t, ht, rfl⟩ := (mem_segmentSweep_iff base segment _).mp hy
    have hx_frame : x ∈
        (fun z : E n => ambientFrame (hyperplaneEmbedding n z) + translation) ''
          (root : Set (E n)) := by
      rw [← hbase_frame]
      exact hx
    obtain ⟨z, hz, rfl⟩ := hx_frame
    change ambientFrame (hyperplaneEmbedding n z) + translation + t • segment ∈
      (facetPrism (LinearIsometryEquiv.refl ℝ (E n)) ambientFrame root
        segment translation : Set (E (n + 1)))
    rw [coe_facetPrism]
    refine ⟨(z, t), ⟨hz, ht⟩, ?_⟩
    simp
    abel
  · intro hy
    change y ∈
      (facetPrism (LinearIsometryEquiv.refl ℝ (E n)) ambientFrame root
        segment translation : Set (E (n + 1))) at hy
    rw [coe_facetPrism] at hy
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hy
    apply (mem_segmentSweep_iff base segment _).mpr
    refine ⟨ambientFrame (hyperplaneEmbedding n z) + translation, ?_, t, ht, ?_⟩
    · change ambientFrame (hyperplaneEmbedding n z) + translation ∈
        (base : Set (E (n + 1)))
      rw [hbase_frame]
      exact ⟨z, hz, rfl⟩
    · simp
      abel

theorem simpleValuation_segmentSweep_eq_zero_of_affineSpan_ne_top {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (base : ConvexBody (E (n + 1)))
    (hbase : affineSpan ℝ (base : Set (E (n + 1))) ≠ ⊤)
    (segment : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep base segment) = 0 := by
  obtain ⟨ambientFrame, root, translation, hsweep⟩ :=
    exists_facetPrism_eq_segmentSweep_of_affineSpan_ne_top base hbase segment
  rw [hsweep]
  exact simpleValuation_facetPrism_eq_zero hlower f hsimple hcube
    (LinearIsometryEquiv.refl ℝ (E n)) ambientFrame root segment translation

theorem exists_facetPrism_eq_segmentSweep_polytopeExposedFace {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    {normal : E (n + 1)} (hnormal : normal ≠ 0) (segment : E (n + 1)) :
    ∃ (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
      (root : ConvexBody (E n)) (translation : E (n + 1)),
      segmentSweep (polytopeExposedFace vertices hvertices normal) segment =
        facetPrism (LinearIsometryEquiv.refl ℝ (E n)) ambientFrame root
          segment translation :=
  exists_facetPrism_eq_segmentSweep_of_affineSpan_ne_top
    (polytopeExposedFace vertices hvertices normal)
    (polytopeExposedFace_affineSpan_ne_top vertices hvertices hnormal) segment

theorem simpleValuation_segmentSweep_polytopeExposedFace_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    {normal : E (n + 1)} (hnormal : normal ≠ 0) (segment : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ)
        (segmentSweep (polytopeExposedFace vertices hvertices normal) segment) = 0 :=
  simpleValuation_segmentSweep_eq_zero_of_affineSpan_ne_top hlower f hsimple hcube
    (polytopeExposedFace vertices hvertices normal)
    (polytopeExposedFace_affineSpan_ne_top vertices hvertices hnormal) segment

end Submission
