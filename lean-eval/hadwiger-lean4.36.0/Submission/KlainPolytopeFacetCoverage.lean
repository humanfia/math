import Submission.KlainPolytopeFacetCandidates

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable def polytopeFacetSupportDirection {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (normal : E (n + 1)) : Submodule ℝ (E (n + 1)) :=
  vectorSpan ℝ (polytopeSupportVertices vertices hvertices normal : Set (E (n + 1)))

def IsPolytopeFacetNormal {n : ℕ} (vertices : Finset (E (n + 1)))
    (hvertices : vertices.Nonempty) (normal : E (n + 1)) : Prop :=
  normal ≠ 0 ∧ Module.finrank ℝ
    (polytopeFacetSupportDirection vertices hvertices normal) = n

theorem polytopeFacetNormal_mem_supportDirection_orthogonal {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (normal : E (n + 1)) :
    normal ∈ (polytopeFacetSupportDirection vertices hvertices normal)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro difference hdifference
  have hle : polytopeFacetSupportDirection vertices hvertices normal ≤
      LinearMap.ker (innerSL ℝ normal).toLinearMap := by
    rw [polytopeFacetSupportDirection, vectorSpan_def, Submodule.span_le]
    intro vector hvector
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_vsub.mp hvector
    subst vector
    change ⟪normal, p - q⟫ = 0
    rw [inner_sub_right]
    apply sub_eq_zero.mpr
    rw [(mem_polytopeSupportVertices_iff vertices hvertices normal p).mp hp |>.2,
      (mem_polytopeSupportVertices_iff vertices hvertices normal q).mp hq |>.2]
  exact LinearMap.mem_ker.mp (hle hdifference)

theorem exists_polytopeFacetCandidate_subset_supportVertices {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (normal : E (n + 1)) (hfacet : IsPolytopeFacetNormal vertices hvertices normal) :
    ∃ candidate : Finset (E (n + 1)),
      candidate ∈ polytopeFacetCandidates vertices ∧
        (candidate : Set (E (n + 1))) ⊆
          (polytopeSupportVertices vertices hvertices normal : Set (E (n + 1))) ∧
        polytopeFacetCandidateDirection candidate =
          polytopeFacetSupportDirection vertices hvertices normal := by
  let supportVertices := polytopeSupportVertices vertices hvertices normal
  obtain ⟨basisSet, hbasis_subset, hbasis_span, hbasis_independent⟩ :=
    exists_affineIndependent ℝ (E (n + 1)) (supportVertices : Set (E (n + 1)))
  have hbasis_finite : basisSet.Finite := supportVertices.finite_toSet.subset hbasis_subset
  let candidate := hbasis_finite.toFinset
  have hcandidate_coe : (candidate : Set (E (n + 1))) = basisSet :=
    hbasis_finite.coe_toFinset
  have hsupport_nonempty : (supportVertices : Set (E (n + 1))).Nonempty :=
    Finset.coe_nonempty.mpr (polytopeSupportVertices_nonempty vertices hvertices normal)
  have hbasis_nonempty : basisSet.Nonempty := by
    by_contra hbasis_empty
    have hbasis_eq_empty := Set.not_nonempty_iff_eq_empty.mp hbasis_empty
    obtain ⟨point, hpoint⟩ := hsupport_nonempty
    have hpoint_span : point ∈ affineSpan ℝ (supportVertices : Set (E (n + 1))) :=
      subset_affineSpan ℝ _ hpoint
    rw [← hbasis_span, hbasis_eq_empty] at hpoint_span
    rw [AffineSubspace.span_empty] at hpoint_span
    exact (AffineSubspace.nonempty_iff_ne_bot
      (⊥ : AffineSubspace ℝ (E (n + 1)))).mp ⟨point, hpoint_span⟩ rfl
  letI : Fintype basisSet := hbasis_finite.fintype
  letI : Nonempty basisSet := Set.nonempty_coe_sort.mpr hbasis_nonempty
  have hbasis_direction : vectorSpan ℝ basisSet =
      polytopeFacetSupportDirection vertices hvertices normal := by
    have hdirection := congrArg AffineSubspace.direction hbasis_span
    simpa [direction_affineSpan, polytopeFacetSupportDirection, supportVertices] using hdirection
  have hbasis_card : candidate.card = n + 1 := by
    have hfinrank := hbasis_independent.finrank_vectorSpan_add_one
    have hrange : Set.range (fun point : basisSet => (point : E (n + 1))) = basisSet := by
      ext point
      simp
    rw [hrange, hbasis_direction, hfacet.2] at hfinrank
    simpa [candidate] using hfinrank.symm
  have hcandidate_independent : AffineIndependent ℝ
      (fun point : (candidate : Set (E (n + 1))) => (point : E (n + 1))) := by
    rw [hcandidate_coe]
    exact hbasis_independent
  have hcandidate_subset_support :
      (candidate : Set (E (n + 1))) ⊆ (supportVertices : Set (E (n + 1))) := by
    rw [hcandidate_coe]
    exact hbasis_subset
  refine ⟨candidate, ?_, ?_, ?_⟩
  · apply (mem_polytopeFacetCandidates_iff vertices candidate).mpr
    refine ⟨?_, hbasis_card, hcandidate_independent⟩
    intro point hpoint
    exact (mem_polytopeSupportVertices_iff vertices hvertices normal point).mp
      (hcandidate_subset_support hpoint) |>.1
  · simpa only [supportVertices] using hcandidate_subset_support
  · rw [polytopeFacetCandidateDirection, hcandidate_coe]
    exact hbasis_direction

theorem mem_polytopeSupportVertices_iff_forall_inner_le {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal vertex : E n) :
    vertex ∈ polytopeSupportVertices vertices hvertices normal ↔
      vertex ∈ vertices ∧ ∀ point ∈ vertices,
        ⟪normal, point⟫ ≤ ⟪normal, vertex⟫ := by
  constructor
  · intro hvertex
    have hproperties :=
      (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp hvertex
    refine ⟨hproperties.1, ?_⟩
    intro point hpoint
    rw [hproperties.2]
    exact inner_le_polytopeSupportValue_of_mem hvertices normal hpoint
  · rintro ⟨hvertex, hmaximal⟩
    obtain ⟨maxPoint, hmaxPoint, hsupport⟩ :=
      Finset.exists_mem_eq_sup' hvertices (fun point : E n => ⟪normal, point⟫)
    apply (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mpr
    refine ⟨hvertex, le_antisymm
      (inner_le_polytopeSupportValue_of_mem hvertices normal hvertex) ?_⟩
    change polytopeSupportValue vertices hvertices normal =
      ⟪normal, maxPoint⟫ at hsupport
    rw [hsupport]
    exact hmaximal maxPoint hmaxPoint

theorem polytopeSupportVertices_pos_smul {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) {scale : ℝ} (hscale : 0 < scale) :
    polytopeSupportVertices vertices hvertices (scale • normal) =
      polytopeSupportVertices vertices hvertices normal := by
  ext vertex
  rw [mem_polytopeSupportVertices_iff_forall_inner_le,
    mem_polytopeSupportVertices_iff_forall_inner_le]
  constructor
  · rintro ⟨hvertex, hmaximal⟩
    refine ⟨hvertex, ?_⟩
    intro point hpoint
    have hscaled := hmaximal point hpoint
    simp only [real_inner_smul_left] at hscaled
    nlinarith
  · rintro ⟨hvertex, hmaximal⟩
    refine ⟨hvertex, ?_⟩
    intro point hpoint
    simp only [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hmaximal point hpoint) hscale.le

theorem polytopeExposedFace_pos_smul {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) {scale : ℝ} (hscale : 0 < scale) :
    polytopeExposedFace vertices hvertices (scale • normal) =
      polytopeExposedFace vertices hvertices normal := by
  apply ConvexBody.ext
  rw [coe_polytopeExposedFace, coe_polytopeExposedFace,
    polytopeSupportVertices_pos_smul vertices hvertices normal hscale]

theorem exists_candidateNormal_pos_smul_eq_of_isPolytopeFacetNormal {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (normal : E (n + 1)) (hfacet : IsPolytopeFacetNormal vertices hvertices normal) :
    ∃ signedNormal ∈ polytopeFacetCandidateNormals vertices,
      ∃ scale : ℝ, 0 < scale ∧ scale • signedNormal = normal ∧
        polytopeExposedFace vertices hvertices normal =
          polytopeExposedFace vertices hvertices signedNormal := by
  obtain ⟨candidate, hcandidate, _, hdirection⟩ :=
    exists_polytopeFacetCandidate_subset_supportVertices vertices hvertices normal hfacet
  let chosenNormal := polytopeFacetCandidateNormal candidate hcandidate
  let normalSpace := (polytopeFacetSupportDirection vertices hvertices normal)ᗮ
  have hchosen_mem : chosenNormal ∈ normalSpace := by
    change chosenNormal ∈ (polytopeFacetSupportDirection vertices hvertices normal)ᗮ
    rw [← hdirection]
    exact polytopeFacetCandidateNormal_mem_orthogonal candidate hcandidate
  have hnormal_mem : normal ∈ normalSpace :=
    polytopeFacetNormal_mem_supportDirection_orthogonal vertices hvertices normal
  have hnormalSpace_finrank : Module.finrank ℝ normalSpace = 1 := by
    have hdimension :=
      (polytopeFacetSupportDirection vertices hvertices normal).finrank_add_finrank_orthogonal
    rw [hfacet.2, finrank_euclideanSpace_fin] at hdimension
    change Module.finrank ℝ
      (polytopeFacetSupportDirection vertices hvertices normal)ᗮ = 1
    omega
  let chosenNormal' : normalSpace := ⟨chosenNormal, hchosen_mem⟩
  let normal' : normalSpace := ⟨normal, hnormal_mem⟩
  have hchosen_ne : chosenNormal' ≠ 0 := by
    intro hzero
    apply polytopeFacetCandidateNormal_ne_zero candidate hcandidate
    exact congrArg (fun vector : normalSpace => (vector : E (n + 1))) hzero
  obtain ⟨scale, hscale⟩ :=
    exists_smul_eq_of_finrank_eq_one hnormalSpace_finrank hchosen_ne normal'
  have hscale_vector : scale • chosenNormal = normal :=
    congrArg (fun vector : normalSpace => (vector : E (n + 1))) hscale
  have hscale_ne : scale ≠ 0 := by
    intro hzero
    rw [hzero, zero_smul] at hscale_vector
    exact hfacet.1 hscale_vector.symm
  rcases lt_or_gt_of_ne hscale_ne with hscale_neg | hscale_pos
  · let positiveScale := -scale
    have hpositiveScale : 0 < positiveScale := by
      dsimp [positiveScale]
      linarith
    have horiented : positiveScale • (-chosenNormal) = normal := by
      dsimp [positiveScale]
      calc
        (-scale) • (-chosenNormal) = scale • chosenNormal := by module
        _ = normal := hscale_vector
    refine ⟨-chosenNormal,
      neg_polytopeFacetCandidateNormal_mem_normals candidate hcandidate,
      positiveScale, hpositiveScale, horiented, ?_⟩
    rw [← horiented]
    exact polytopeExposedFace_pos_smul vertices hvertices (-chosenNormal) hpositiveScale
  · refine ⟨chosenNormal,
      polytopeFacetCandidateNormal_mem_normals candidate hcandidate,
      scale, hscale_pos, hscale_vector, ?_⟩
    rw [← hscale_vector]
    exact polytopeExposedFace_pos_smul vertices hvertices chosenNormal hscale_pos

noncomputable def polytopeFacetNormals {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty) :
    Finset (E (n + 1)) :=
  (polytopeFacetCandidateNormals vertices).filter fun normal =>
    IsPolytopeFacetNormal vertices hvertices normal

@[simp] theorem mem_polytopeFacetNormals_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (normal : E (n + 1)) :
    normal ∈ polytopeFacetNormals vertices hvertices ↔
      normal ∈ polytopeFacetCandidateNormals vertices ∧
        IsPolytopeFacetNormal vertices hvertices normal := by
  simp [polytopeFacetNormals]

theorem polytopeFacetNormals_ne_zero {n : ℕ}
    {vertices : Finset (E (n + 1))} {hvertices : vertices.Nonempty}
    {normal : E (n + 1)} (hnormal : normal ∈ polytopeFacetNormals vertices hvertices) :
    normal ≠ 0 :=
  ((mem_polytopeFacetNormals_iff vertices hvertices normal).mp hnormal).2.1

theorem exists_facetNormal_pos_smul_eq_of_isPolytopeFacetNormal {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (normal : E (n + 1)) (hfacet : IsPolytopeFacetNormal vertices hvertices normal) :
    ∃ signedNormal ∈ polytopeFacetNormals vertices hvertices,
      ∃ scale : ℝ, 0 < scale ∧ scale • signedNormal = normal ∧
        polytopeExposedFace vertices hvertices normal =
          polytopeExposedFace vertices hvertices signedNormal := by
  obtain ⟨signedNormal, hsigned_candidate, scale, hscale, hscale_vector, hface⟩ :=
    exists_candidateNormal_pos_smul_eq_of_isPolytopeFacetNormal
      vertices hvertices normal hfacet
  have hsupport :
      polytopeSupportVertices vertices hvertices normal =
        polytopeSupportVertices vertices hvertices signedNormal := by
    rw [← hscale_vector]
    exact polytopeSupportVertices_pos_smul vertices hvertices signedNormal hscale
  have hsigned_facet : IsPolytopeFacetNormal vertices hvertices signedNormal := by
    refine ⟨polytopeFacetCandidateNormals_ne_zero hsigned_candidate, ?_⟩
    rw [polytopeFacetSupportDirection, ← hsupport]
    exact hfacet.2
  exact ⟨signedNormal,
    (mem_polytopeFacetNormals_iff vertices hvertices signedNormal).mpr
      ⟨hsigned_candidate, hsigned_facet⟩,
    scale, hscale, hscale_vector, hface⟩

noncomputable def polytopeVisibleFacetNormals {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : Finset (E (n + 1)) :=
  (polytopeFacetNormals vertices hvertices).filter fun normal =>
    0 < ⟪normal, segment⟫

@[simp] theorem mem_polytopeVisibleFacetNormals_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1)) :
    normal ∈ polytopeVisibleFacetNormals vertices hvertices segment ↔
      normal ∈ polytopeFacetNormals vertices hvertices ∧ 0 < ⟪normal, segment⟫ := by
  simp [polytopeVisibleFacetNormals]

theorem polytopeVisibleFacetNormals_ne_zero {n : ℕ}
    {vertices : Finset (E (n + 1))} {hvertices : vertices.Nonempty}
    {segment normal : E (n + 1)}
    (hnormal : normal ∈ polytopeVisibleFacetNormals vertices hvertices segment) :
    normal ≠ 0 :=
  polytopeFacetNormals_ne_zero
    ((mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp hnormal).1

theorem exists_visibleFacetNormal_eq_of_isPolytopeFacetNormal {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1))
    (hfacet : IsPolytopeFacetNormal vertices hvertices normal)
    (hvisible : 0 < ⟪normal, segment⟫) :
    ∃ signedNormal ∈ polytopeVisibleFacetNormals vertices hvertices segment,
      polytopeExposedFace vertices hvertices normal =
        polytopeExposedFace vertices hvertices signedNormal := by
  obtain ⟨signedNormal, hsigned_facet, scale, hscale, hscale_vector, hface⟩ :=
    exists_facetNormal_pos_smul_eq_of_isPolytopeFacetNormal
      vertices hvertices normal hfacet
  have hsigned_visible : 0 < ⟪signedNormal, segment⟫ := by
    rw [← hscale_vector, real_inner_smul_left] at hvisible
    nlinarith
  exact ⟨signedNormal,
    (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment signedNormal).mpr
      ⟨hsigned_facet, hsigned_visible⟩,
    hface⟩

noncomputable def polytopeVisibleFacetKeys {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : Finset (Finset (E (n + 1))) :=
  (polytopeVisibleFacetNormals vertices hvertices segment).image fun normal =>
    polytopeSupportVertices vertices hvertices normal

@[simp] theorem mem_polytopeVisibleFacetKeys_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (key : Finset (E (n + 1))) :
    key ∈ polytopeVisibleFacetKeys vertices hvertices segment ↔
      ∃ normal ∈ polytopeVisibleFacetNormals vertices hvertices segment,
        polytopeSupportVertices vertices hvertices normal = key := by
  simp [polytopeVisibleFacetKeys, eq_comm]

noncomputable def polytopeVisibleFacetNormalForKey {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (key : Finset (E (n + 1))) : E (n + 1) :=
  if hkey : key ∈ polytopeVisibleFacetKeys vertices hvertices segment then
    Classical.choose
      ((mem_polytopeVisibleFacetKeys_iff vertices hvertices segment key).mp hkey)
  else 0

theorem polytopeVisibleFacetNormalForKey_mem {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) {key : Finset (E (n + 1))}
    (hkey : key ∈ polytopeVisibleFacetKeys vertices hvertices segment) :
    polytopeVisibleFacetNormalForKey vertices hvertices segment key ∈
      polytopeVisibleFacetNormals vertices hvertices segment := by
  rw [polytopeVisibleFacetNormalForKey, dif_pos hkey]
  exact Classical.choose_spec
    ((mem_polytopeVisibleFacetKeys_iff vertices hvertices segment key).mp hkey) |>.1

theorem polytopeSupportVertices_visibleFacetNormalForKey {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) {key : Finset (E (n + 1))}
    (hkey : key ∈ polytopeVisibleFacetKeys vertices hvertices segment) :
    polytopeSupportVertices vertices hvertices
        (polytopeVisibleFacetNormalForKey vertices hvertices segment key) = key := by
  rw [polytopeVisibleFacetNormalForKey, dif_pos hkey]
  exact Classical.choose_spec
    ((mem_polytopeVisibleFacetKeys_iff vertices hvertices segment key).mp hkey) |>.2

theorem polytopeExposedFace_eq_of_supportVertices_eq {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    {firstNormal secondNormal : E n}
    (hsupport : polytopeSupportVertices vertices hvertices firstNormal =
      polytopeSupportVertices vertices hvertices secondNormal) :
    polytopeExposedFace vertices hvertices firstNormal =
      polytopeExposedFace vertices hvertices secondNormal := by
  apply ConvexBody.ext
  rw [coe_polytopeExposedFace, coe_polytopeExposedFace, hsupport]

theorem polytopeExposedFace_eq_visibleFacetNormalForKey {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1))
    (hnormal : normal ∈ polytopeVisibleFacetNormals vertices hvertices segment) :
    polytopeExposedFace vertices hvertices normal =
      polytopeExposedFace vertices hvertices
        (polytopeVisibleFacetNormalForKey vertices hvertices segment
          (polytopeSupportVertices vertices hvertices normal)) := by
  apply polytopeExposedFace_eq_of_supportVertices_eq vertices hvertices
  symm
  exact polytopeSupportVertices_visibleFacetNormalForKey vertices hvertices segment
    ((mem_polytopeVisibleFacetKeys_iff vertices hvertices segment _).mpr
      ⟨normal, hnormal, rfl⟩)

theorem segmentSweep_polytopeExposedFace_eq_visibleFacetNormalForKey {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1))
    (hnormal : normal ∈ polytopeVisibleFacetNormals vertices hvertices segment) :
    segmentSweep (polytopeExposedFace vertices hvertices normal) segment =
      segmentSweep
        (polytopeExposedFace vertices hvertices
          (polytopeVisibleFacetNormalForKey vertices hvertices segment
            (polytopeSupportVertices vertices hvertices normal))) segment := by
  rw [polytopeExposedFace_eq_visibleFacetNormalForKey vertices hvertices segment normal
    hnormal]

noncomputable def polytopeCanonicalVisibleFacetFringe {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (ConvexBody (E (n + 1))) :=
  (polytopeVisibleFacetKeys vertices hvertices segment).toList.map fun key =>
    segmentSweep
      (polytopeExposedFace vertices hvertices
        (polytopeVisibleFacetNormalForKey vertices hvertices segment key)) segment

theorem polytopeCanonicalVisibleFacetFringe_framed {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    ∀ body ∈ polytopeCanonicalVisibleFacetFringe vertices hvertices segment,
      ∃ (baseFrame : E n ≃ₗᵢ[ℝ] E n)
        (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
        (root : ConvexBody (E n)) (segmentVector translation : E (n + 1)),
        body = facetPrism baseFrame ambientFrame root segmentVector translation := by
  intro body hbody
  simp only [polytopeCanonicalVisibleFacetFringe, List.mem_map,
    Finset.mem_toList] at hbody
  obtain ⟨key, hkey, rfl⟩ := hbody
  have hnormal := polytopeVisibleFacetNormalForKey_mem
    vertices hvertices segment hkey
  obtain ⟨ambientFrame, root, translation, hsweep⟩ :=
    exists_facetPrism_eq_segmentSweep_polytopeExposedFace vertices hvertices
      (polytopeVisibleFacetNormals_ne_zero hnormal) segment
  exact ⟨LinearIsometryEquiv.refl ℝ (E n), ambientFrame, root, segment,
    translation, hsweep⟩

noncomputable def polytopeVisibleFacetFringe {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (ConvexBody (E (n + 1))) :=
  (polytopeVisibleFacetNormals vertices hvertices segment).toList.map fun normal =>
    segmentSweep (polytopeExposedFace vertices hvertices normal) segment

theorem mem_polytopeVisibleFacetFringe_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (body : ConvexBody (E (n + 1))) :
    body ∈ polytopeVisibleFacetFringe vertices hvertices segment ↔
      ∃ normal ∈ polytopeVisibleFacetNormals vertices hvertices segment,
        body = segmentSweep (polytopeExposedFace vertices hvertices normal) segment := by
  simp [polytopeVisibleFacetFringe, eq_comm]

theorem polytopeVisibleFacetFringe_framed {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    ∀ body ∈ polytopeVisibleFacetFringe vertices hvertices segment,
      ∃ (baseFrame : E n ≃ₗᵢ[ℝ] E n)
        (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
        (root : ConvexBody (E n)) (segmentVector translation : E (n + 1)),
        body = facetPrism baseFrame ambientFrame root segmentVector translation := by
  intro body hbody
  obtain ⟨normal, hnormal, rfl⟩ :=
    (mem_polytopeVisibleFacetFringe_iff vertices hvertices segment body).mp hbody
  obtain ⟨ambientFrame, root, translation, hsweep⟩ :=
    exists_facetPrism_eq_segmentSweep_polytopeExposedFace vertices hvertices
      (polytopeVisibleFacetNormals_ne_zero hnormal) segment
  exact ⟨LinearIsometryEquiv.refl ℝ (E n), ambientFrame, root, segment,
    translation, hsweep⟩

theorem simpleValuation_polytopeVisibleFacetFringe_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    ∀ body ∈ polytopeVisibleFacetFringe vertices hvertices segment,
      (f : ConvexBody (E (n + 1)) → ℝ) body = 0 := by
  intro body hbody
  obtain ⟨normal, hnormal, rfl⟩ :=
    (mem_polytopeVisibleFacetFringe_iff vertices hvertices segment body).mp hbody
  exact simpleValuation_segmentSweep_polytopeExposedFace_eq_zero
    hlower f hsimple hcube vertices hvertices
      (polytopeVisibleFacetNormals_ne_zero hnormal) segment

end Submission
