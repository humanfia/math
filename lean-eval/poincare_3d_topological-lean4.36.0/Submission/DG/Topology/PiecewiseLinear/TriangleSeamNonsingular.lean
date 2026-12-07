-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BoundaryFacetLink.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriangleSeamRegularity.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriangleSeamNonsingular.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.LinkUnionSection
import Submission.DG.Topology.PiecewiseLinear.TriangleEdgeLink
import Submission.DG.Topology.PiecewiseLinear.VertexSectionSubdivision

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryFacetLink.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_geometricLink_section_subsingleton_of_boundary_openSimplex_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsPLBall 2 M.space) (ℓ : E →L[ℝ] ℝ) {q : E}
    (hqB : {q} ∈ (boundaryComplex 2 M).faces) {s : Finset E}
    (hscard : s.card = 2) (hqs : q ∈ openSimplex s)
    (hsB : convexHull ℝ (s : Set E) ⊆ (boundaryComplex 2 M).space)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q (SimplicialComplex.geometricLink M {q}).vertices) →
        ((SimplicialComplex.geometricLink M {q}).space ∩
          {x | f x = f q}).Subsingleton := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  let _ : Finite (boundaryComplex 2 M).faces :=
    ((Set.toFinite M.faces).subset (boundaryComplex_faces_subset 2 M)).to_subtype
  have hBM : IsCombinatorialManifold 1 (boundaryComplex 2 M) :=
    isCombinatorialManifold_boundaryComplex M hM.isCombinatorialManifoldWithBoundary
  obtain ⟨a, b, hab, ha, hb, hq⟩ :=
    exists_geometricLink_pair_openSegment_of_openSimplex_two
      (boundaryComplex 2 M) hBM hqB hscard hqs hsB
  exact eventually_geometricLink_section_subsingleton_of_halfSpace_boundary_germ
    M hM ℓ hqB ha hb hab hq hhalf hboundary

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryFacetLink.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleSeamRegularity.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_geometricLink_section_encard_le_two_of_triangle_facet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E]
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {a q : E} (ha : a ∈ T) (hq : q ∈ openSimplex (T.erase a))
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hqM : {q} ∈ (boundaryComplex 2 M).faces)
    (hfacet : convexHull ℝ ((T.erase a : Finset E) : Set E) ⊆
      (boundaryComplex 2 M).space)
    (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q R.vertices ∪ (T : Set E)) →
        ((SimplicialComplex.geometricLink R {q}).space ∩
          {x | f x = f q}).encard ≤ 2 := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hFcard : (T.erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha, hcard]
  have hret :=
    eventually_geometricLink_section_subsingleton_of_boundary_openSimplex_two
      M hM ℓ hqM hFcard hq hfacet hhalf hboundary
  have hlinkV : (SimplicialComplex.geometricLink M {q}).vertices ⊆ R.vertices := by
    intro v hv
    exact hMR (SimplicialComplex.geometricLink_le M {q} hv)
  filter_upwards [hret] with f hf
  intro hfinj
  have hfinjR : InjOn f (insert q R.vertices) := hfinj.mono subset_union_left
  have hfinjM : InjOn f
      (insert q (SimplicialComplex.geometricLink M {q}).vertices) :=
    hfinjR.mono (insert_subset_insert hlinkV)
  have hfinjT : InjOn f (T : Set E) := hfinj.mono subset_union_right
  have hcap := geometricLink_section_subsingleton_of_simplex_facet
    T hT hcard ha (openSimplex_subset_convexHull _ hq) N hNspace f hfinjT
  exact geometricLink_section_encard_le_two_of_faces_cover R M N hcover f
    (hf hfinjM) hcap

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleSeamRegularity.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleSeamNonsingular.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem eventually_notMem_heightSingularPoints_of_triangle_facet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (R M N : Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite M.faces]
    (hR : IsPLSphere 2 R.space) (hMR : M.faces ⊆ R.faces)
    (hcover : ∀ s ∈ R.faces, s ∈ M.faces ∨ s ∈ N.faces)
    (hM : IsPLBall 2 M.space) (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = 3)
    {a q : E} (ha : a ∈ T) (hq : q ∈ openSimplex (T.erase a))
    (hNspace : N.space = convexHull ℝ (T : Set E))
    (hqM : {q} ∈ (boundaryComplex 2 M).faces)
    (hfacet : convexHull ℝ ((T.erase a : Finset E) : Set E) ⊆
      (boundaryComplex 2 M).space)
    (ℓ : E →L[ℝ] ℝ)
    (hhalf : ∀ᶠ x in 𝓝 q, x ∈ M.space → ℓ x ≤ ℓ q)
    (hboundary : ∀ᶠ x in 𝓝 q,
      x ∈ (boundaryComplex 2 M).space ↔ x ∈ M.space ∧ ℓ x = ℓ q) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      InjOn f (insert q R.vertices ∪ (T : Set E)) →
        q ∉ heightSingularPoints R.space f := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  have hqR : {q} ∈ R.faces := hMR (boundaryComplex_faces_subset 2 M hqM)
  have hsection := eventually_geometricLink_section_encard_le_two_of_triangle_facet
    R M N hMR hcover hM T hT hcard ha hq hNspace hqM hfacet ℓ hhalf hboundary
  filter_upwards [hsection] with f hf
  intro hfinj
  have hfinjR : InjOn f (insert q R.vertices) := hfinj.mono subset_union_left
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Finset.one_lt_card.mp (show 1 < T.card by omega)
  have hfne : f ≠ 0 := by
    intro hfzero
    apply huv
    apply hfinj
      (show u ∈ insert q R.vertices ∪ (T : Set E) from Or.inr hu)
      (show v ∈ insert q R.vertices ∪ (T : Set E) from Or.inr hv)
    simp only [hfzero, zero_apply]
  exact notMem_heightSingularPoints_of_geometricLink_section_encard_le_two_of_injOn
    hdimE R hR hqR f hfne hfinjR (hf hfinj)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleSeamNonsingular.lean ======
