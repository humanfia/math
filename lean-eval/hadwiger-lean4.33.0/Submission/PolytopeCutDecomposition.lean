import Submission.CutTreeHalfspaceClipping
import Submission.KlainPolytopeSegmentCertificate

open LeanEval.ConvexGeometry
open scoped Classical RealInnerProductSpace Topology

namespace Submission

noncomputable def euclideanReferenceAffineBasis (n : ℕ) :
    AffineBasis (Fin (n + 1)) ℝ (E n) :=
  Classical.choice
    (AffineBasis.exists_affineBasis_of_finiteDimensional
      (k := ℝ) (V := E n) (P := E n) (ι := Fin (n + 1)) (by
        simp))

noncomputable def euclideanReferenceSimplex (n : ℕ) :
    Affine.Simplex ℝ (E n) n where
  points := euclideanReferenceAffineBasis n
  independent := (euclideanReferenceAffineBasis n).ind

noncomputable def simplexVertexCoordinateBound {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) : ℝ :=
  1 + ∑ vertex ∈ vertices,
    ∑ index : Fin (n + 1),
      |(simplexAffineBasis simplex).coord index vertex|

theorem simplexVertexCoordinateBound_pos {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) :
    0 < simplexVertexCoordinateBound simplex vertices := by
  unfold simplexVertexCoordinateBound
  positivity

theorem abs_coord_lt_simplexVertexCoordinateBound {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n))
    {vertex : E n} (hvertex : vertex ∈ vertices)
    (index : Fin (n + 1)) :
    |(simplexAffineBasis simplex).coord index vertex| <
      simplexVertexCoordinateBound simplex vertices := by
  have hinner :
      |(simplexAffineBasis simplex).coord index vertex| ≤
        ∑ other : Fin (n + 1),
          |(simplexAffineBasis simplex).coord other vertex| :=
    Finset.single_le_sum
      (fun other _ => abs_nonneg
        ((simplexAffineBasis simplex).coord other vertex))
      (Finset.mem_univ index)
  have houter :
      (∑ other : Fin (n + 1),
          |(simplexAffineBasis simplex).coord other vertex|) ≤
        ∑ point ∈ vertices,
          ∑ other : Fin (n + 1),
            |(simplexAffineBasis simplex).coord other point| := by
    exact Finset.single_le_sum
      (s := vertices)
      (f := fun point =>
        ∑ other : Fin (n + 1),
          |(simplexAffineBasis simplex).coord other point|)
      (fun point _ => by positivity) hvertex
  unfold simplexVertexCoordinateBound
  linarith

noncomputable def expandedSimplexScale {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) : ℝ :=
  1 + (n + 1 : ℝ) * simplexVertexCoordinateBound simplex vertices

theorem expandedSimplexScale_pos {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) :
    0 < expandedSimplexScale simplex vertices := by
  unfold expandedSimplexScale
  have hdimension : 0 < (n + 1 : ℝ) := by positivity
  nlinarith [simplexVertexCoordinateBound_pos simplex vertices]

noncomputable def expandedSimplex {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) :
    Affine.Simplex ℝ (E n) n :=
  simplex.map
    (AffineMap.homothety simplex.centroid
      (expandedSimplexScale simplex vertices))
    (AffineMap.homothety_injective simplex.centroid
      (expandedSimplexScale_pos simplex vertices).ne')

noncomputable def expandedSimplexWeights {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) (point : E n) :
    Fin (n + 1) → ℝ :=
  fun index =>
    ((simplexAffineBasis simplex).coord index point +
      simplexVertexCoordinateBound simplex vertices) /
        expandedSimplexScale simplex vertices

theorem sum_expandedSimplexWeights {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) (point : E n) :
    ∑ index, expandedSimplexWeights simplex vertices point index = 1 := by
  simp only [expandedSimplexWeights]
  rw [← Finset.sum_div,
    Finset.sum_add_distrib,
    (simplexAffineBasis simplex).sum_coord_apply_eq_one]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  unfold expandedSimplexScale
  have hdenominator :
      1 + simplexVertexCoordinateBound simplex vertices *
        (n + 1 : ℝ) ≠ 0 := by
    have hbound := simplexVertexCoordinateBound_pos simplex vertices
    positivity
  norm_num [Nat.cast_add, Nat.cast_one] at hdenominator ⊢
  have hnumerator :
      1 + ((n : ℝ) + 1) *
          simplexVertexCoordinateBound simplex vertices =
        1 + simplexVertexCoordinateBound simplex vertices *
          ((n : ℝ) + 1) := by
    ring
  rw [hnumerator]
  exact hdenominator

theorem expandedSimplexWeights_nonnegative_of_mem {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n))
    {vertex : E n} (hvertex : vertex ∈ vertices)
    (index : Fin (n + 1)) :
    0 ≤ expandedSimplexWeights simplex vertices vertex index := by
  simp only [expandedSimplexWeights]
  apply div_nonneg
  · have habs :=
      abs_coord_lt_simplexVertexCoordinateBound
        simplex vertices hvertex index
    have hnegative :
        -|(simplexAffineBasis simplex).coord index vertex| ≤
          (simplexAffineBasis simplex).coord index vertex :=
      neg_abs_le _
    linarith
  · exact (expandedSimplexScale_pos simplex vertices).le

theorem expandedSimplexWeights_mem_Icc_of_mem {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n))
    {vertex : E n} (hvertex : vertex ∈ vertices) :
    ∀ index,
      expandedSimplexWeights simplex vertices vertex index ∈
        Set.Icc (0 : ℝ) 1 := by
  intro index
  refine ⟨expandedSimplexWeights_nonnegative_of_mem
    simplex vertices hvertex index, ?_⟩
  calc
    expandedSimplexWeights simplex vertices vertex index ≤
        ∑ other,
          expandedSimplexWeights simplex vertices vertex other :=
      Finset.single_le_sum
        (fun other _ =>
          expandedSimplexWeights_nonnegative_of_mem
            simplex vertices hvertex other)
        (Finset.mem_univ index)
    _ = 1 := sum_expandedSimplexWeights simplex vertices vertex

theorem coord_homothety_inv_expandedSimplexScale {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) (point : E n)
    (index : Fin (n + 1)) :
    (simplexAffineBasis simplex).coord index
        (AffineMap.homothety simplex.centroid
          (expandedSimplexScale simplex vertices)⁻¹ point) =
      expandedSimplexWeights simplex vertices point index := by
  rw [AffineMap.homothety_eq_lineMap, AffineMap.apply_lineMap]
  change
    AffineMap.lineMap
      ((simplexAffineBasis simplex).coord index simplex.centroid)
      ((simplexAffineBasis simplex).coord index point)
      (expandedSimplexScale simplex vertices)⁻¹ =
        expandedSimplexWeights simplex vertices point index
  have hcentroid :
      (simplexAffineBasis simplex).coord index simplex.centroid =
        ((n + 1 : ℕ) : ℝ)⁻¹ := by
    change
      (simplexAffineBasis simplex).coord index
          (Finset.univ.centroid ℝ (simplexAffineBasis simplex)) =
        ((n + 1 : ℕ) : ℝ)⁻¹
    simpa using
      (simplexAffineBasis simplex).coord_apply_centroid
        (Finset.mem_univ index)
  rw [hcentroid]
  unfold expandedSimplexWeights expandedSimplexScale
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  norm_num [Nat.cast_add, Nat.cast_one] at hcentroid ⊢
  have hscale :
      1 + ((n : ℝ) + 1) *
        simplexVertexCoordinateBound simplex vertices ≠ 0 := by
    have hbound := simplexVertexCoordinateBound_pos simplex vertices
    positivity
  have hdimension : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hscale, hdimension]
  ring

theorem vertex_mem_expandedSimplex_closedInterior {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n))
    {vertex : E n} (hvertex : vertex ∈ vertices) :
    vertex ∈ (expandedSimplex simplex vertices).closedInterior := by
  let scale := expandedSimplexScale simplex vertices
  let preimage := AffineMap.homothety simplex.centroid scale⁻¹ vertex
  have hsum :
      ∑ index, expandedSimplexWeights simplex vertices vertex index = 1 :=
    sum_expandedSimplexWeights simplex vertices vertex
  have hcombination :
      Finset.univ.affineCombination ℝ simplex.points
          (expandedSimplexWeights simplex vertices vertex) =
        preimage := by
    apply (simplexAffineBasis simplex).ext_elem
    intro index
    change
      (simplexAffineBasis simplex).coord index
          (Finset.univ.affineCombination ℝ
            (simplexAffineBasis simplex)
            (expandedSimplexWeights simplex vertices vertex)) =
        (simplexAffineBasis simplex).coord index preimage
    rw [(simplexAffineBasis simplex).coord_apply_combination_of_mem
      (Finset.mem_univ index) hsum]
    exact (coord_homothety_inv_expandedSimplexScale
      simplex vertices vertex index).symm
  have hpreimage : preimage ∈ simplex.closedInterior :=
    ⟨expandedSimplexWeights simplex vertices vertex,
      hsum,
      expandedSimplexWeights_mem_Icc_of_mem
        simplex vertices hvertex,
      hcombination⟩
  rw [expandedSimplex, Affine.Simplex.closedInterior_map]
  refine ⟨preimage, hpreimage, ?_⟩
  change AffineMap.homothety simplex.centroid scale preimage = vertex
  rw [show preimage =
      AffineMap.homothety simplex.centroid scale⁻¹ vertex by rfl,
    ← AffineMap.homothety_mul_apply]
  rw [mul_inv_cancel₀ (expandedSimplexScale_pos simplex vertices).ne',
    AffineMap.homothety_one]
  rfl

theorem polytopeBody_subset_expandedSimplex {n : ℕ}
    (simplex : Affine.Simplex ℝ (E n) n)
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) :
    (polytopeBody vertices hvertices : Set (E n)) ⊆
      (simplexBody (expandedSimplex simplex vertices) : Set (E n)) := by
  rw [coe_polytopeBody, coe_simplexBody]
  apply convexHull_min
  · intro vertex hvertex
    exact vertex_mem_expandedSimplex_closedInterior
      simplex vertices hvertex
  · rw [← (expandedSimplex simplex vertices).convexHull_eq_closedInterior]
    exact convex_convexHull ℝ _

noncomputable def polytopeFacetCuts {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty) :
    List (E (n + 1) × ℝ) :=
  (polytopeFacetNormals vertices hvertices).toList.map fun normal =>
    (normal, polytopeSupportValue vertices hvertices normal)

@[simp]
theorem mem_polytopeFacetCuts_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (cut : E (n + 1) × ℝ) :
    cut ∈ polytopeFacetCuts vertices hvertices ↔
      ∃ normal ∈ polytopeFacetNormals vertices hvertices,
        cut = (normal, polytopeSupportValue vertices hvertices normal) := by
  simp [polytopeFacetCuts, eq_comm]

theorem expandedSimplex_facetCuts_eq_polytopeBody {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤) :
    convexBodyHalfspacesSet
        (simplexBody
          (expandedSimplex
            (euclideanReferenceSimplex (n + 1)) vertices))
        (polytopeFacetCuts vertices hvertices) =
      (polytopeBody vertices hvertices : Set (E (n + 1))) := by
  ext point
  constructor
  · intro hpoint
    apply (mem_polytopeBody_iff_forall_facetNormals
      vertices hvertices hfull point).2
    intro normal hnormal
    exact hpoint.2
      (normal, polytopeSupportValue vertices hvertices normal)
      ((mem_polytopeFacetCuts_iff
        vertices hvertices _).2 ⟨normal, hnormal, rfl⟩)
  · intro hpoint
    refine ⟨polytopeBody_subset_expandedSimplex
      (euclideanReferenceSimplex (n + 1))
      vertices hvertices hpoint, ?_⟩
    intro cut hcut
    obtain ⟨normal, hnormal, rfl⟩ :=
      (mem_polytopeFacetCuts_iff vertices hvertices cut).1 hcut
    exact inner_le_polytopeSupportValue_of_mem_polytopeBody
      vertices hvertices normal hpoint

theorem nonempty_fullDimensionalPolytopeCutDecomposition {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤) :
    Nonempty
      (SimplexOrProperCutDecomposition
        (polytopeBody vertices hvertices)) := by
  let containingSimplex :=
    expandedSimplex (euclideanReferenceSimplex (n + 1)) vertices
  rcases simplex_halfspaces_empty_or_result
      containingSimplex (polytopeFacetCuts vertices hvertices) with
    hempty | hresult
  · have hpolytopeEmpty :
        (polytopeBody vertices hvertices : Set (E (n + 1))) = ∅ := by
      rw [← expandedSimplex_facetCuts_eq_polytopeBody
        vertices hvertices hfull]
      exact hempty
    let vertex := hvertices.choose
    have hvertex := hvertices.choose_spec
    have hvertexBody :=
      vertex_mem_polytopeBody hvertices hvertex
    have hvertexEmpty : vertex ∈ (∅ : Set (E (n + 1))) :=
      (Set.ext_iff.mp hpolytopeEmpty vertex).1 hvertexBody
    exact hvertexEmpty.elim
  · obtain ⟨result⟩ := hresult
    have hbody :
        result.body = polytopeBody vertices hvertices := by
      apply ConvexBody.ext
      calc
        (result.body : Set (E (n + 1))) =
            convexBodyHalfspacesSet
              (simplexBody containingSimplex)
              (polytopeFacetCuts vertices hvertices) :=
          result.carrier_eq
        _ = (polytopeBody vertices hvertices : Set (E (n + 1))) :=
          expandedSimplex_facetCuts_eq_polytopeBody
            vertices hvertices hfull
    rw [← hbody]
    exact ⟨result.decomposition⟩

noncomputable def fullDimensionalPolytopeCutDecomposition {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤) :
    SimplexOrProperCutDecomposition (polytopeBody vertices hvertices) :=
  Classical.choice
    (nonempty_fullDimensionalPolytopeCutDecomposition
      vertices hvertices hfull)

theorem normalizeSimpleValuation_polytope_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ))
    (body : ConvexBody (E (n + 2))) (hpolytope : IsPolytopeBody body) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ) body = 0 := by
  obtain ⟨vertices, hvertices, rfl⟩ := hpolytope
  let normalized := normalizeSimpleValuation f
  have hnormalizedSimple :
      IsSimpleValuation (normalized : ConvexBody (E (n + 2)) → ℝ) :=
    normalizeSimpleValuation_isSimple f hsimple
  by_cases hfull :
      affineSpan ℝ (vertices : Set (E (n + 2))) = ⊤
  · exact (fullDimensionalPolytopeCutDecomposition
      (n := n + 1) vertices hvertices hfull).normalized_eq_zero
        hlower f hsimple
  · apply hnormalizedSimple
    rw [coe_polytopeBody, affineSpan_convexHull]
    exact hfull

theorem normalizeSimpleValuation_eq_zero_add_two {n : ℕ}
    (hlower : NormalizedSimpleClassification (n + 1))
    (f : valuations (n + 2))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 2)) → ℝ))
    (body : ConvexBody (E (n + 2))) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 2)) → ℝ) body = 0 := by
  let normalized := normalizeSimpleValuation f
  obtain ⟨polytopes, hpolytopes, hpolytopesTendsto⟩ :=
    exists_polytopeBody_tendsto body
  have hvaluesTendsto :
      Filter.Tendsto
        (fun index =>
          (normalized : ConvexBody (E (n + 2)) → ℝ) (polytopes index))
        Filter.atTop
        (𝓝 ((normalized : ConvexBody (E (n + 2)) → ℝ) body)) :=
    normalized.2.1.continuousAt.tendsto.comp hpolytopesTendsto
  have hvalues :
      (fun index =>
        (normalized : ConvexBody (E (n + 2)) → ℝ) (polytopes index)) =
        fun _ => 0 := by
    funext index
    exact normalizeSimpleValuation_polytope_eq_zero
      hlower f hsimple (polytopes index) (hpolytopes index)
  rw [hvalues] at hvaluesTendsto
  exact tendsto_nhds_unique hvaluesTendsto
    (tendsto_const_nhds :
      Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 0))

theorem normalizedSimpleClassification_add_two {n : ℕ}
    (hlower : NormalizedSimpleClassification (n + 1)) :
    NormalizedSimpleClassification (n + 2) := by
  intro f hsimple hcube body
  have hnormalized :=
    normalizeSimpleValuation_eq_zero_add_two hlower f hsimple body
  simpa [normalizeSimpleValuation_apply, hcube] using hnormalized

end Submission
