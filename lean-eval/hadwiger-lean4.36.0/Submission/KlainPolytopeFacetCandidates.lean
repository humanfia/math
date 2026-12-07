import Submission.KlainPolytopeFaces

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable def polytopeFacetCandidates {n : ℕ}
    (vertices : Finset (E (n + 1))) : Finset (Finset (E (n + 1))) :=
  vertices.powerset.filter fun candidate =>
    candidate.card = n + 1 ∧
      AffineIndependent ℝ
        (fun point : (candidate : Set (E (n + 1))) => (point : E (n + 1)))

@[simp] theorem mem_polytopeFacetCandidates_iff {n : ℕ}
    (vertices candidate : Finset (E (n + 1))) :
    candidate ∈ polytopeFacetCandidates vertices ↔
      candidate ⊆ vertices ∧ candidate.card = n + 1 ∧
        AffineIndependent ℝ
          (fun point : (candidate : Set (E (n + 1))) => (point : E (n + 1))) := by
  simp [polytopeFacetCandidates]

noncomputable def polytopeFacetCandidateDirection {n : ℕ}
    (candidate : Finset (E (n + 1))) : Submodule ℝ (E (n + 1)) :=
  vectorSpan ℝ (candidate : Set (E (n + 1)))

theorem polytopeFacetCandidateDirection_finrank {n : ℕ}
    {vertices candidate : Finset (E (n + 1))}
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    Module.finrank ℝ (polytopeFacetCandidateDirection candidate) = n := by
  have hproperties :=
    (mem_polytopeFacetCandidates_iff vertices candidate).mp hcandidate
  have hcard : Fintype.card (candidate : Set (E (n + 1))) = n + 1 := by
    simpa using hproperties.2.1
  have hfinrank := hproperties.2.2.finrank_vectorSpan hcard
  have hrange :
      Set.range (fun point : (candidate : Set (E (n + 1))) =>
        (point : E (n + 1))) = (candidate : Set (E (n + 1))) := by
    ext point
    simp
  rw [hrange] at hfinrank
  exact hfinrank

theorem polytopeFacetCandidateDirection_ne_top {n : ℕ}
    {vertices candidate : Finset (E (n + 1))}
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    polytopeFacetCandidateDirection candidate ≠ ⊤ := by
  intro htop
  have hfinrank := polytopeFacetCandidateDirection_finrank hcandidate
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfinrank
  omega

theorem polytopeFacetCandidateDirection_orthogonal_ne_bot {n : ℕ}
    {vertices candidate : Finset (E (n + 1))}
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    (polytopeFacetCandidateDirection candidate)ᗮ ≠ ⊥ := by
  intro hbot
  exact polytopeFacetCandidateDirection_ne_top hcandidate
    (Submodule.orthogonal_eq_bot_iff.mp hbot)

noncomputable def polytopeFacetCandidateNormal {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) : E (n + 1) :=
  (Submodule.exists_mem_ne_zero_of_ne_bot
    (polytopeFacetCandidateDirection_orthogonal_ne_bot hcandidate)).choose

theorem polytopeFacetCandidateNormal_mem_orthogonal {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    polytopeFacetCandidateNormal candidate hcandidate ∈
      (polytopeFacetCandidateDirection candidate)ᗮ :=
  (Submodule.exists_mem_ne_zero_of_ne_bot
    (polytopeFacetCandidateDirection_orthogonal_ne_bot hcandidate)).choose_spec.1

theorem polytopeFacetCandidateNormal_ne_zero {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    polytopeFacetCandidateNormal candidate hcandidate ≠ 0 :=
  (Submodule.exists_mem_ne_zero_of_ne_bot
    (polytopeFacetCandidateDirection_orthogonal_ne_bot hcandidate)).choose_spec.2

theorem polytopeFacetCandidateNormal_inner_eq_of_mem {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices)
    {p q : E (n + 1)} (hp : p ∈ candidate) (hq : q ∈ candidate) :
    ⟪polytopeFacetCandidateNormal candidate hcandidate, p⟫ =
      ⟪polytopeFacetCandidateNormal candidate hcandidate, q⟫ := by
  have hvsub : p - q ∈ polytopeFacetCandidateDirection candidate :=
    vsub_mem_vectorSpan ℝ hp hq
  have horthogonal := Submodule.inner_left_of_mem_orthogonal hvsub
    (polytopeFacetCandidateNormal_mem_orthogonal candidate hcandidate)
  rw [inner_sub_right] at horthogonal
  exact sub_eq_zero.mp horthogonal

noncomputable def polytopeFacetCandidatePositiveNormals {n : ℕ}
    (vertices : Finset (E (n + 1))) : Finset (E (n + 1)) :=
  (polytopeFacetCandidates vertices).attach.image fun candidate =>
    polytopeFacetCandidateNormal candidate.1 candidate.2

noncomputable def polytopeFacetCandidateNormals {n : ℕ}
    (vertices : Finset (E (n + 1))) : Finset (E (n + 1)) :=
  polytopeFacetCandidatePositiveNormals vertices ∪
    (polytopeFacetCandidatePositiveNormals vertices).image (-·)

theorem polytopeFacetCandidateNormal_mem_positiveNormals {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    polytopeFacetCandidateNormal candidate hcandidate ∈
      polytopeFacetCandidatePositiveNormals vertices := by
  rw [polytopeFacetCandidatePositiveNormals, Finset.mem_image]
  exact ⟨⟨candidate, hcandidate⟩, Finset.mem_attach _ _, rfl⟩

theorem polytopeFacetCandidateNormal_mem_normals {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    polytopeFacetCandidateNormal candidate hcandidate ∈
      polytopeFacetCandidateNormals vertices := by
  rw [polytopeFacetCandidateNormals, Finset.mem_union]
  exact Or.inl (polytopeFacetCandidateNormal_mem_positiveNormals candidate hcandidate)

theorem neg_polytopeFacetCandidateNormal_mem_normals {n : ℕ}
    {vertices : Finset (E (n + 1))} (candidate : Finset (E (n + 1)))
    (hcandidate : candidate ∈ polytopeFacetCandidates vertices) :
    -polytopeFacetCandidateNormal candidate hcandidate ∈
      polytopeFacetCandidateNormals vertices := by
  rw [polytopeFacetCandidateNormals, Finset.mem_union]
  exact Or.inr (Finset.mem_image.mpr
    ⟨polytopeFacetCandidateNormal candidate hcandidate,
      polytopeFacetCandidateNormal_mem_positiveNormals candidate hcandidate, rfl⟩)

theorem polytopeFacetCandidatePositiveNormals_ne_zero {n : ℕ}
    {vertices : Finset (E (n + 1))} {normal : E (n + 1)}
    (hnormal : normal ∈ polytopeFacetCandidatePositiveNormals vertices) :
    normal ≠ 0 := by
  rw [polytopeFacetCandidatePositiveNormals, Finset.mem_image] at hnormal
  obtain ⟨candidate, _, rfl⟩ := hnormal
  exact polytopeFacetCandidateNormal_ne_zero candidate.1 candidate.2

theorem polytopeFacetCandidateNormals_ne_zero {n : ℕ}
    {vertices : Finset (E (n + 1))} {normal : E (n + 1)}
    (hnormal : normal ∈ polytopeFacetCandidateNormals vertices) :
    normal ≠ 0 := by
  rw [polytopeFacetCandidateNormals, Finset.mem_union] at hnormal
  rcases hnormal with hnormal | hnormal
  · exact polytopeFacetCandidatePositiveNormals_ne_zero hnormal
  · rw [Finset.mem_image] at hnormal
    obtain ⟨positiveNormal, hpositive, rfl⟩ := hnormal
    exact neg_ne_zero.mpr (polytopeFacetCandidatePositiveNormals_ne_zero hpositive)

theorem polytopeFacetCandidateNormals_neg_mem {n : ℕ}
    {vertices : Finset (E (n + 1))} {normal : E (n + 1)}
    (hnormal : normal ∈ polytopeFacetCandidateNormals vertices) :
    -normal ∈ polytopeFacetCandidateNormals vertices := by
  rw [polytopeFacetCandidateNormals, Finset.mem_union] at hnormal ⊢
  rcases hnormal with hnormal | hnormal
  · exact Or.inr (Finset.mem_image.mpr ⟨normal, hnormal, rfl⟩)
  · rw [Finset.mem_image] at hnormal
    obtain ⟨positiveNormal, hpositive, rfl⟩ := hnormal
    simpa using Or.inl hpositive

noncomputable def polytopeFacetCandidateFringe {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (ConvexBody (E (n + 1))) :=
  (polytopeFacetCandidateNormals vertices).toList.map fun normal =>
    segmentSweep (polytopeExposedFace vertices hvertices normal) segment

theorem mem_polytopeFacetCandidateFringe_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (body : ConvexBody (E (n + 1))) :
    body ∈ polytopeFacetCandidateFringe vertices hvertices segment ↔
      ∃ normal ∈ polytopeFacetCandidateNormals vertices,
        body = segmentSweep (polytopeExposedFace vertices hvertices normal) segment := by
  simp [polytopeFacetCandidateFringe, eq_comm]

theorem polytopeFacetCandidateFringe_framed {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    ∀ body ∈ polytopeFacetCandidateFringe vertices hvertices segment,
      ∃ (baseFrame : E n ≃ₗᵢ[ℝ] E n)
        (ambientFrame : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1))
        (root : ConvexBody (E n)) (segmentVector translation : E (n + 1)),
        body = facetPrism baseFrame ambientFrame root segmentVector translation := by
  intro body hbody
  obtain ⟨normal, hnormal, rfl⟩ :=
    (mem_polytopeFacetCandidateFringe_iff vertices hvertices segment body).mp hbody
  obtain ⟨ambientFrame, root, translation, hsweep⟩ :=
    exists_facetPrism_eq_segmentSweep_polytopeExposedFace vertices hvertices
      (polytopeFacetCandidateNormals_ne_zero hnormal) segment
  exact ⟨LinearIsometryEquiv.refl ℝ (E n), ambientFrame, root, segment,
    translation, hsweep⟩

theorem simpleValuation_polytopeFacetCandidateFringe_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    ∀ body ∈ polytopeFacetCandidateFringe vertices hvertices segment,
      (f : ConvexBody (E (n + 1)) → ℝ) body = 0 := by
  intro body hbody
  obtain ⟨normal, hnormal, rfl⟩ :=
    (mem_polytopeFacetCandidateFringe_iff vertices hvertices segment body).mp hbody
  exact simpleValuation_segmentSweep_polytopeExposedFace_eq_zero
    hlower f hsimple hcube vertices hvertices
      (polytopeFacetCandidateNormals_ne_zero hnormal) segment

end Submission
