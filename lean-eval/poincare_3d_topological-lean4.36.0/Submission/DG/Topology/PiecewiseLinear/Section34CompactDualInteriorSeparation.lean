-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFaceSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTraceIncidence.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTetraBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTraceInteriors.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualInteriorSeparation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.DerivedIntervalLink
import Submission.DG.Topology.PiecewiseLinear.Section34CompactCellSeparation
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualSplitSeparation
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualTriangleBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualIncidence
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodResidualRestriction
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualCellInteriors
import Submission.DG.Topology.PiecewiseLinear.Section34CompactPatchRecognition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFaceSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualFaceDisk_subset_openSimplex
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : Section34CompactSimplexIndex K 3) :
    compactDualResidualCell M K s.1 ⊆ openSimplex s.1 := by
  let S := restrict M (convexHull ℝ (s.1 : Set E3))
  let A := simplexBoundary s.1 (M.indep (hKM s.2.1))
  have hsS : s.1 ∈ S.faces := ⟨hKM s.2.1, subset_rfl⟩
  have hAS : A.faces ⊆ S.faces := by
    intro r hr
    exact ⟨M.down_closed (hKM s.2.1) hr.1 hr.2.1,
      convexHull_mono (Finset.coe_subset.mpr hr.1)⟩
  have hsA : s.1 ∉ A.faces := fun h => h.2.2 rfl
  have hdis := derivedNeighborhoodCell_disjoint_subcomplex_of_not_mem S A hAS hsS hsA
  rw [compactDualResidualCell_eq_derived_triangle M K hKM s]
  intro x hx
  rw [openSimplex_eq_sdiff_simplexBoundary s.1 (M.indep (hKM s.2.1))]
  have hxS : x ∈ S.space := derivedNeighborhoodCell_space_subset S s.1 hx
  have hspace : S.space = convexHull ℝ (s.1 : Set E3) :=
    restrict_convexHull_space (hKM s.2.1)
  exact ⟨hspace ▸ hxS, fun hxA => Set.disjoint_left.mp hdis hx hxA⟩

open Classical in
theorem disjoint_compactDualFaceDisk
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s t : Section34CompactSimplexIndex K 3) (hst : s ≠ t) :
    Disjoint (compactDualResidualCell M K s.1) (compactDualResidualCell M K t.1) := by
  apply Set.disjoint_left.mpr
  intro x hxs hxt
  have hxS := compactDualFaceDisk_subset_openSimplex M K hKM s hxs
  have hxT := compactDualFaceDisk_subset_openSimplex M K hKM t hxt
  have hst' := face_subset_of_mem_openSimplex_of_mem_convexHull K s.2.1 t.2.1 hxS
    (openSimplex_subset_convexHull _ hxT)
  exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hst' (by rw [s.2.2, t.2.2])))

open Classical in
theorem compactDualFaceDisk_inter_neighborhood_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : Section34CompactSimplexIndex K 3) :
    compactDualResidualCell M K s.1 ∩ compactDualNeighborhood M K ⊆
      compactDualCutBoundary M K hKM (.faceDisk s) := by
  rintro x ⟨hxF, hxN⟩
  obtain ⟨v, hv, hxV⟩ := mem_iUnion₂.mp hxN
  have hxS : x ∈ convexHull ℝ (s.1 : Set E3) :=
    openSimplex_subset_convexHull _ (compactDualFaceDisk_subset_openSimplex M K hKM s hxF)
  have hvs : v ∈ s.1 := by
    by_contra hvs
    have hzero := graphDualCell_space_inter_convexHull_eq_empty
      (restrict K (section34CompactGraphSkeleton K)) (hKM hv) (hKM s.2.1) hvs
    exact (eq_empty_iff_forall_notMem.mp hzero) x ⟨hxV, hxS⟩
  let w : Section34CompactVertexIndex K K := ⟨{v}, hv, Finset.card_singleton v,
    convexHull_subset_section34CompactGraphSkeleton hv (by simp)⟩
  have hinc : Section34Incident w.1 s.1 := by
    intro y hy
    have hyv : y = v := Finset.mem_singleton.mp hy
    subst y
    exact subset_convexHull ℝ _ hvs
  let a : Section34CompactArcIndex K K := ⟨(s, w), hinc⟩
  rw [compactDualCutBoundary_faceDisk_eq_iUnion_faceArc M K hKM s]
  refine mem_iUnion₂.mpr ⟨a, rfl, ?_⟩
  change x ∈ compactDualVertexBall M K w ∩ compactDualResidualCell M K s.1
  refine ⟨?_, hxF⟩
  simpa only [compactDualVertexBall, w, Finset.centroid_singleton, id_eq] using hxV

theorem compactDualFaceDisk_inter_cell_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : Section34CompactSimplexIndex K 3)
    (l : Section34CompactLabelOf K K) (hl : section34BoundedDim l ≤ 2)
    (hne : .faceDisk s ≠ l) :
    compactDualResidualCell M K s.1 ∩ compactDualCutCell M K hKM l ⊆
      compactDualCutBoundary M K hKM (.faceDisk s) := by
  have hN := compactDualFaceDisk_inter_neighborhood_subset_boundary M K hKM s
  cases l with
  | vertexBall w => simp [section34BoundedDim] at hl
  | tetraBall t => simp [section34BoundedDim] at hl
  | splitDisk e =>
    exact (inter_subset_inter_right _
      (compactDualSplitDisk_subset_neighborhood M K hKM e)).trans hN
  | faceDisk t =>
    intro x hx
    exact (Set.disjoint_left.mp (disjoint_compactDualFaceDisk M K hKM s t
      (fun h => hne (congrArg Section34BoundedLabel.faceDisk h))) hx.1 hx.2).elim
  | patch p =>
    intro x hx
    exact hN ⟨hx.1, compactDualVertexBall_subset_neighborhood M K p.1.2 hx.2.2⟩
  | faceArc a =>
    intro x hx
    exact hN ⟨hx.1, compactDualVertexBall_subset_neighborhood M K a.1.2 hx.2.1⟩
  | edgeArc i =>
    intro x hx
    exact hN ⟨hx.1, compactDualSplitDisk_subset_neighborhood M K hKM i.1.2 hx.2.2⟩
  | markedPoint p =>
    intro x hx
    exact hN ⟨hx.1, compactDualSplitDisk_subset_neighborhood M K hKM p.1.2 hx.2.1⟩
  | outerFace o =>
    intro x hx
    exact hN ⟨hx.1, compactDualVertexBall_subset_neighborhood M K o.1
      (compactDualOuterFace_subset_vertexBall M K hKM o hx.2)⟩
  | outerArc q =>
    intro x hx
    exact hN ⟨hx.1, compactDualSplitDisk_subset_neighborhood M K hKM q.1
      (compactDualOuterArc_subset_splitDisk M K hKM q hx.2)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFaceSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTraceIncidence.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem compact_incident_of_subset {s t : Finset E3} (h : s ⊆ t) :
    Section34Incident s t :=
  (Finset.coe_subset.mpr h).trans (subset_convexHull ℝ _)

open Classical in
theorem subset_of_nonempty_compactDualSplitDisk_inter_convexHull
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e : Section34CompactEdgeIndex K K) {s : Finset E3} (hs : s ∈ K.faces)
    (hinter : (compactDualSplitDisk M K hKM e ∩ convexHull ℝ (s : Set E3)).Nonempty) :
    e.1 ⊆ s := by
  obtain ⟨x, hxD, hxs⟩ := hinter
  have hxA := splittingDisk_space_subset_dualCell M (hKM e.2.1) hxD
  exact subset_of_mem_dualCell_of_mem_convexHull M (hKM e.2.1) (hKM hs) hxA hxs

open Classical in
theorem section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e : Section34CompactEdgeIndex K K) {s : Finset E3} (hs : s ∈ K.faces)
    (hinter : (compactDualSplitDisk M K hKM e ∩ compactDualResidualCell M K s).Nonempty) :
    Section34Incident e.1 s := by
  apply compact_incident_of_subset
  apply subset_of_nonempty_compactDualSplitDisk_inter_convexHull M K hKM e hs
  obtain ⟨x, hxD, hxR⟩ := hinter
  exact ⟨x, hxD, closure_minimal sdiff_subset
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed hxR⟩

open Classical in
theorem section34Incident_of_nonempty_compactDualFaceDisk_inter_residual
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (s : Section34CompactSimplexIndex K 3)
    {t : Finset E3} (ht : t ∈ K.faces)
    (hinter : (compactDualResidualCell M K s.1 ∩ compactDualResidualCell M K t).Nonempty) :
    Section34Incident s.1 t := by
  obtain ⟨x, hxS, hxT⟩ := hinter
  have hxt : x ∈ convexHull ℝ (t : Set E3) := closure_minimal sdiff_subset
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed hxT
  exact compact_incident_of_subset (face_subset_of_mem_openSimplex_of_mem_convexHull K
    s.2.1 ht (compactDualFaceDisk_subset_openSimplex M K hKM s hxS) hxt)

open Classical in
theorem section34Incident_of_nonempty_compactDualVertexBall_inter_faceDisk
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (w : Section34CompactVertexIndex K K)
    (s : Section34CompactSimplexIndex K 3)
    (hinter : (compactDualVertexBall M K w ∩ compactDualResidualCell M K s.1).Nonempty) :
    Section34Incident w.1 s.1 := by
  obtain ⟨x, hxV, hxF⟩ := hinter
  have hxS : x ∈ convexHull ℝ (s.1 : Set E3) :=
    openSimplex_subset_convexHull _ (compactDualFaceDisk_subset_openSimplex M K hKM s hxF)
  have hvs : w.1.centroid ℝ id ∈ s.1 := by
    by_contra hvs
    have hzero := graphDualCell_space_inter_convexHull_eq_empty
      (restrict K (section34CompactGraphSkeleton K))
      (hKM (centroid_mem_vertices_compactVertexIndex w)) (hKM s.2.1) hvs
    exact (eq_empty_iff_forall_notMem.mp hzero) x ⟨hxV, hxS⟩
  apply compact_incident_of_subset
  rw [← singleton_centroid_eq_compactVertexIndex w, Finset.singleton_subset_iff]
  exact hvs

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTraceIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTetraBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualResidualCell_inter_convexHull
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    {t s : Finset E3} (ht : t ∈ K.faces) (hs : s ∈ K.faces) (hst : s ⊆ t) :
    compactDualResidualCell M K t ∩ convexHull ℝ (s : Set E3) =
      compactDualResidualCell M K s := by
  let : DecidableEq E3 := Classical.decEq E3
  let A := restrict M (convexHull ℝ (t : Set E3))
  let B := restrict M (convexHull ℝ (s : Set E3))
  let L := restrict K (section34CompactGraphSkeleton K)
  have hAM : A.faces ⊆ M.faces := restrict_faces_subset M _
  have hBM : B.faces ⊆ M.faces := restrict_faces_subset M _
  have hBA : B.faces ⊆ A.faces := by
    intro r hr
    exact ⟨hr.1, hr.2.trans (convexHull_mono (Finset.coe_subset.mpr hst))⟩
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hAsp : A.space = convexHull ℝ (t : Set E3) := restrict_convexHull_space (hKM ht)
  have hBsp : B.space = convexHull ℝ (s : Set E3) := restrict_convexHull_space (hKM hs)
  have hdiffA : A.space \ (derivedNeighborhood A L).space =
      convexHull ℝ (t : Set E3) \ (derivedNeighborhood M L).space := by
    rw [← derivedNeighborhood_space_inter_subcomplex M A L hAM, hAsp]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hdiffB : B.space \ (derivedNeighborhood B L).space =
      convexHull ℝ (s : Set E3) \ (derivedNeighborhood M L).space := by
    rw [← derivedNeighborhood_space_inter_subcomplex M B L hBM, hBsp]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hN : compactDualNeighborhood M K = (derivedNeighborhood M L).space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
    rw [vertices_eq_setOf_restrict_section34CompactGraphSkeleton]
    exact iUnion_graphDualCell_space M L hLM
  have h := closure_sdiff_derivedNeighborhood_inter_subcomplex M A B L hAM hBA hLM
  rw [hdiffA, hdiffB, hBsp, ← hN] at h
  exact h

open Classical in
theorem exists_compact_faceDisk_of_tetra_inter
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (s t : Section34CompactSimplexIndex K 4) (hst : s ≠ t) {x : E3}
    (hx : x ∈ compactDualResidualCell M K s.1 ∩ compactDualResidualCell M K t.1) :
    ∃ f : Section34CompactSimplexIndex K 3, Section34Incident f.1 s.1 ∧
      Section34Incident f.1 t.1 ∧ x ∈ compactDualResidualCell M K f.1 := by
  let : DecidableEq E3 := Classical.decEq E3
  let r := s.1 ∩ t.1
  have hsub (u : Section34CompactSimplexIndex K 4) :
      compactDualResidualCell M K u.1 ⊆ convexHull ℝ (u.1 : Set E3) :=
    closure_minimal sdiff_subset (u.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hxr : x ∈ convexHull ℝ (r : Set E3) := by
    simpa only [r, Finset.coe_inter] using K.inter_subset_convexHull s.2.1 t.2.1
      ⟨hsub s hx.1, hsub t hx.2⟩
  have hrne : r.Nonempty := nonempty_of_mem_convexHull hxr
  have hrK : r ∈ K.faces := K.down_closed s.2.1 Finset.inter_subset_left hrne
  have hxR : x ∈ compactDualResidualCell M K r :=
    (compactDualResidualCell_inter_convexHull M K hKM s.2.1 hrK Finset.inter_subset_left)
      ▸ ⟨hx.1, hxr⟩
  have hrle : r.card ≤ 3 := by
    have hle : r.card ≤ 4 := (Finset.card_le_card Finset.inter_subset_left).trans_eq s.2.2
    by_contra hn
    have hr4 : r.card = 4 := by omega
    have hrs : r = s.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      (by rw [s.2.2, hr4])
    have hst' : s.1 ⊆ t.1 := hrs ▸ (show r ⊆ t.1 from Finset.inter_subset_right)
    exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le hst' (by rw [s.2.2, t.2.2])))
  have hrge : 3 ≤ r.card := by
    by_contra hn
    have hr2 : r.card ≤ 2 := by omega
    let L := restrict K (section34CompactGraphSkeleton K)
    have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
    have hconvN : convexHull ℝ (r : Set E3) ⊆ compactDualNeighborhood M K := by
      have hN : compactDualNeighborhood M K = (derivedNeighborhood M L).space := by
        change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
        rw [vertices_eq_setOf_restrict_section34CompactGraphSkeleton]
        exact iUnion_graphDualCell_space M L hLM
      rw [hN]
      intro y hy
      apply subcomplex_space_subset_derivedNeighborhood hLM
      change y ∈ (restrict K (section34CompactGraphSkeleton K)).space
      rw [restrict_section34CompactGraphSkeleton_space K]
      exact convexHull_subset_section34CompactGraphSkeleton hrK hr2 hy
    change x ∈ closure (convexHull ℝ (r : Set E3) \ compactDualNeighborhood M K) at hxR
    rw [sdiff_eq_empty.mpr hconvN, closure_empty] at hxR
    exact hxR
  let f : Section34CompactSimplexIndex K 3 := ⟨r, hrK, by omega⟩
  exact ⟨f, (Finset.coe_subset.mpr Finset.inter_subset_left).trans (subset_convexHull ℝ _),
    (Finset.coe_subset.mpr Finset.inter_subset_right).trans (subset_convexHull ℝ _), hxR⟩

open Classical in
theorem compactDualCutBoundary_tetraBall_eq_union
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (t : Section34CompactSimplexIndex K 4) :
    compactDualCutBoundary M K hKM (.tetraBall t) =
      (⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1),
        compactDualCutCell M K hKM (.faceDisk s)) ∪
      ⋃ (p : Section34CompactPatchIndex K K) (_ : p.1.1 = t),
        compactDualCutCell M K hKM (.patch p) := by
  let : DecidableEq E3 := Classical.decEq E3
  let R := compactDualResidualCell M K t.1
  let N := compactDualNeighborhood M K
  let T := convexHull ℝ (t.1 : Set E3)
  let L := restrict K (section34CompactGraphSkeleton K)
  let _ : Finite (derivedNeighborhood M L).faces :=
    (derivedNeighborhood_faces_finite M L).to_subtype
  have hN : N = (derivedNeighborhood M L).space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
    rw [vertices_eq_setOf_restrict_section34CompactGraphSkeleton]
    exact iUnion_graphDualCell_space M L ((restrict_faces_subset K _).trans hKM)
  have hNc : IsClosed N := by
    rw [hN]
    exact (SimplicialComplex.isCompact_geometricSpace _).isClosed
  have hRT : R ⊆ T :=
    closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hRc : IsClosed R := isClosed_closure
  have hbd : compactDualCutBoundary M K hKM (.tetraBall t) = frontier R :=
    (isPLCellOn_compactDualTetraBall M K hKM t).boundary_eq_frontier
  rw [hbd]
  apply Subset.antisymm
  · intro x hxF
    have hxR := hRc.frontier_subset hxF
    by_cases hxN : x ∈ N
    · have hxV : x ∈ ⋃ w : Section34CompactVertexIndex K K, compactDualVertexBall M K w :=
        (iUnion_compactDualVertexBall M K).symm ▸ hxN
      obtain ⟨w, hxw⟩ := mem_iUnion.mp hxV
      let v := w.1.centroid ℝ id
      have hvM : {v} ∈ M.faces := by
        rw [singleton_centroid_eq_compactVertexIndex w]
        exact hKM w.2.1
      have hvt : v ∈ t.1 := by
        by_contra hvt
        have h := graphDualCell_space_inter_convexHull_eq_empty L hvM (hKM t.2.1) hvt
        exact (h ▸ (show x ∈ (graphDualCell M L v).space ∩ T from ⟨hxw, hRT hxR⟩)).elim
      have hwt : Section34Incident w.1 t.1 := by
        rw [← singleton_centroid_eq_compactVertexIndex w]
        intro z hz
        have hzv : z = v := by simpa only [Finset.coe_singleton, mem_singleton_iff] using hz
        subst z
        exact subset_convexHull ℝ _ hvt
      let p : Section34CompactPatchIndex K K := ⟨(t, w), hwt⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨p, rfl, hxR, hxw⟩)
    · have hxFT : x ∈ frontier T := by
        refine ⟨subset_closure (hRT hxR), ?_⟩
        intro hxT
        apply hxF.2
        refine mem_interior.mpr ⟨interior T ∩ Nᶜ, ?_,
          isOpen_interior.inter hNc.isOpen_compl, hxT, hxN⟩
        rintro y ⟨hyT, hyN⟩
        exact subset_closure ⟨interior_subset hyT, hyN⟩
      change x ∈ frontier (convexHull ℝ (t.1 : Set E3)) at hxFT
      rw [frontier_convexHull_eq_simplexBoundary (K.indep t.2.1)
          (by rw [t.2.2, finrank_euclideanSpace_fin]),
        simplexBoundary_space t.1 (K.indep t.2.1) (by rw [t.2.2]; decide)] at hxFT
      obtain ⟨v, hvt, hxS⟩ := mem_iUnion₂.mp hxFT
      have hsc : (t.1.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvt, t.2.2]
      have hsK : t.1.erase v ∈ K.faces := K.down_closed t.2.1 (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by rw [hsc]; decide))
      let s : Section34CompactSimplexIndex K 3 := ⟨t.1.erase v, hsK, hsc⟩
      have hst : Section34Incident s.1 t.1 :=
        (Finset.coe_subset.mpr (Finset.erase_subset _ _)).trans (subset_convexHull ℝ _)
      have hxs : x ∈ compactDualResidualCell M K s.1 :=
        (compactDualResidualCell_inter_convexHull M K hKM t.2.1 hsK
          (Finset.erase_subset _ _)) ▸ ⟨hxR, hxS⟩
      exact Or.inl (mem_iUnion₂.mpr ⟨s, hst, hxs⟩)
  · rintro x (hxS | hxP)
    · obtain ⟨s, hst, hxs⟩ := mem_iUnion₂.mp hxS
      have hST : convexHull ℝ (s.1 : Set E3) ⊆ T :=
        convexHull_min hst (convex_convexHull ℝ _)
      have hxR : x ∈ R := closure_mono (sdiff_subset_sdiff_left hST) hxs
      have hxS : x ∈ convexHull ℝ (s.1 : Set E3) :=
        closure_minimal sdiff_subset (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed hxs
      refine ⟨subset_closure hxR, ?_⟩
      intro hxint
      have hxopen : x ∈ openSimplex t.1 := by
        rw [← interior_convexHull_eq_openSimplex (K.indep t.2.1)
          (by rw [t.2.2, finrank_euclideanSpace_fin])]
        exact interior_mono hRT hxint
      have hts := face_subset_of_mem_openSimplex_of_mem_convexHull K t.2.1 s.2.1 hxopen hxS
      have hle := Finset.card_le_card hts
      rw [t.2.2, s.2.2] at hle
      omega
    · obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp hxP
      change x ∈ compactDualResidualCell M K p.1.1.1 ∩ compactDualVertexBall M K p.1.2 at hxp
      rw [hpt] at hxp
      have hxB := compactDualResidualCell_inter_neighborhood_subset_boundary M K hKM hM t
        ⟨hxp.1, compactDualVertexBall_subset_neighborhood M K p.1.2 hxp.2⟩
      exact hbd ▸ hxB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTetraBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTraceInteriors.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem compact_vertex_subset_edge_of_mem
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : Section34CompactVertexIndex K K) (e : Section34CompactEdgeIndex K K) {x : E3}
    (hxV : x ∈ compactDualVertexBall M K w) (hxD : x ∈ compactDualSplitDisk M K hKM e) :
    w.1 ⊆ e.1 :=
  compact_vertex_split_incidence hKM w e (singleton_centroid_eq_compactVertexIndex w).symm
    ⟨x, hxV, hxD⟩

private theorem compact_face_eq_of_mem
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (s t : Section34CompactSimplexIndex K 3) {x : E3}
    (hxs : x ∈ compactDualResidualCell M K s.1) (hxt : x ∈ compactDualResidualCell M K t.1) :
    s = t := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_compactDualFaceDisk M K hKM s t hne) hxs hxt

private theorem compact_edge_eq_of_mem
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e f : Section34CompactEdgeIndex K K) {x : E3}
    (hxe : x ∈ compactDualSplitDisk M K hKM e) (hxf : x ∈ compactDualSplitDisk M K hKM f) :
    e = f := by
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_compactDualSplitDisk M K hKM e f hne) hxe hxf

open Classical in
theorem compactDualPatch_inter_patch_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p q : Section34CompactPatchIndex K K) (hpq : p ≠ q) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.patch q) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.patch q) := by
  intro x hx
  by_cases ht : p.1.1 = q.1.1
  · have hw : p.1.2 ≠ q.1.2 := fun h => hpq (Subtype.ext (Prod.ext ht h))
    obtain ⟨e, hxE⟩ := mem_iUnion.mp
      (compactDualVertexBall_inter_subset_splitDisks M K hKM p.1.2 q.1.2 hw
        ⟨hx.1.2, hx.2.2⟩)
    have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
      M K hKM e p.1.1.2.1 ⟨x, hxE, hx.1.1⟩
    let i : Section34CompactEdgeArcIndex K K := ⟨(p.1.1, e), hinc⟩
    have hwe := compact_vertex_subset_edge_of_mem M K hKM p.1.2 e hx.1.2 hxE
    exact Or.inl (hstep (.edgeArc i) (.patch p) ⟨rfl, hwe⟩ ⟨hx.1.1, hxE⟩)
  · obtain ⟨s, hs, -, hxS⟩ := exists_compact_faceDisk_of_tetra_inter M K hKM
      p.1.1 q.1.1 ht ⟨hx.1.1, hx.2.1⟩
    have hinc := section34Incident_of_nonempty_compactDualVertexBall_inter_faceDisk
      M K hKM p.1.2 s ⟨x, hx.1.2, hxS⟩
    let a : Section34CompactArcIndex K K := ⟨(s, p.1.2), hinc⟩
    exact Or.inl (hstep (.faceArc a) (.patch p) ⟨rfl, hs⟩ ⟨hx.1.2, hxS⟩)

open Classical in
theorem compactDualPatch_inter_faceArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p : Section34CompactPatchIndex K K) (a : Section34CompactArcIndex K K) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.faceArc a) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.faceArc a) := by
  intro x hx
  by_cases hw : p.1.2 = a.1.2
  · have hinc := section34Incident_of_nonempty_compactDualFaceDisk_inter_residual
      M K hKM a.1.1 p.1.1.2.1 ⟨x, hx.2.2, hx.1.1⟩
    exact Or.inl (hstep (.faceArc a) (.patch p) ⟨hw.symm, hinc⟩ hx.2)
  · obtain ⟨e, hxE⟩ := mem_iUnion.mp
      (compactDualVertexBall_inter_subset_splitDisks M K hKM p.1.2 a.1.2 hw
        ⟨hx.1.2, hx.2.1⟩)
    have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
      M K hKM e a.1.1.2.1 ⟨x, hxE, hx.2.2⟩
    let q : Section34CompactMarkIndex K K := ⟨(a.1.1, e), hinc⟩
    have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 e hx.2.1 hxE
    exact Or.inr (hstep (.markedPoint q) (.faceArc a) ⟨rfl, hwe⟩ ⟨hxE, hx.2.2⟩)

open Classical in
theorem compactDualPatch_inter_edgeArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p : Section34CompactPatchIndex K K) (i : Section34CompactEdgeArcIndex K K) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.edgeArc i) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.edgeArc i) := by
  intro x hx
  by_cases ht : p.1.1 = i.1.1
  · have hwe := compact_vertex_subset_edge_of_mem M K hKM p.1.2 i.1.2 hx.1.2 hx.2.2
    exact Or.inl (hstep (.edgeArc i) (.patch p) ⟨ht.symm, hwe⟩ hx.2)
  · obtain ⟨s, -, hs, hxS⟩ := exists_compact_faceDisk_of_tetra_inter M K hKM
      p.1.1 i.1.1 ht ⟨hx.1.1, hx.2.1⟩
    have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
      M K hKM i.1.2 s.2.1 ⟨x, hx.2.2, hxS⟩
    let q : Section34CompactMarkIndex K K := ⟨(s, i.1.2), hinc⟩
    exact Or.inr (hstep (.markedPoint q) (.edgeArc i) ⟨rfl, hs⟩ ⟨hx.2.2, hxS⟩)

open Classical in
theorem compactDualPatch_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (p : Section34CompactPatchIndex K K) (q : Section34CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.patch p) ∩ compactDualCutCell M K hKM (.markedPoint q) ⊆
      compactDualCutBoundary M K hKM (.patch p) ∪
        compactDualCutBoundary M K hKM (.markedPoint q) := by
  intro x hx
  have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM q.1.2 p.1.1.2.1 ⟨x, hx.2.1, hx.1.1⟩
  let i : Section34CompactEdgeArcIndex K K := ⟨(p.1.1, q.1.2), hinc⟩
  have hwe := compact_vertex_subset_edge_of_mem M K hKM p.1.2 q.1.2 hx.1.2 hx.2.1
  exact Or.inl (hstep (.edgeArc i) (.patch p) ⟨rfl, hwe⟩ ⟨hx.1.1, hx.2.1⟩)

open Classical in
theorem compactDualFaceArc_inter_faceArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (a b : Section34CompactArcIndex K K) (hab : a ≠ b) :
    compactDualCutCell M K hKM (.faceArc a) ∩ compactDualCutCell M K hKM (.faceArc b) ⊆
      compactDualCutBoundary M K hKM (.faceArc a) ∪
        compactDualCutBoundary M K hKM (.faceArc b) := by
  intro x hx
  have hs := compact_face_eq_of_mem M K hKM a.1.1 b.1.1 hx.1.2 hx.2.2
  have hw : a.1.2 ≠ b.1.2 := fun h => hab (Subtype.ext (Prod.ext hs h))
  obtain ⟨e, hxE⟩ := mem_iUnion.mp
    (compactDualVertexBall_inter_subset_splitDisks M K hKM a.1.2 b.1.2 hw
      ⟨hx.1.1, hx.2.1⟩)
  have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM e a.1.1.2.1 ⟨x, hxE, hx.1.2⟩
  let p : Section34CompactMarkIndex K K := ⟨(a.1.1, e), hinc⟩
  have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 e hx.1.1 hxE
  exact Or.inl (hstep (.markedPoint p) (.faceArc a) ⟨rfl, hwe⟩ ⟨hxE, hx.1.2⟩)

open Classical in
theorem compactDualFaceArc_inter_edgeArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3)
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (a : Section34CompactArcIndex K K) (i : Section34CompactEdgeArcIndex K K) :
    compactDualCutCell M K hKM (.faceArc a) ∩ compactDualCutCell M K hKM (.edgeArc i) ⊆
      compactDualCutBoundary M K hKM (.faceArc a) ∪
        compactDualCutBoundary M K hKM (.edgeArc i) := by
  intro x hx
  have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM i.1.2 a.1.1.2.1 ⟨x, hx.2.2, hx.1.2⟩
  let p : Section34CompactMarkIndex K K := ⟨(a.1.1, i.1.2), hinc⟩
  have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 i.1.2 hx.1.1 hx.2.2
  exact Or.inl (hstep (.markedPoint p) (.faceArc a) ⟨rfl, hwe⟩ ⟨hx.2.2, hx.1.2⟩)

open Classical in
theorem compactDualFaceArc_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (a : Section34CompactArcIndex K K) (p : Section34CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.faceArc a) ∩ compactDualCutCell M K hKM (.markedPoint p) ⊆
      compactDualCutBoundary M K hKM (.faceArc a) ∪
        compactDualCutBoundary M K hKM (.markedPoint p) := by
  intro x hx
  have hs := compact_face_eq_of_mem M K hKM p.1.1 a.1.1 hx.2.2 hx.1.2
  have hwe := compact_vertex_subset_edge_of_mem M K hKM a.1.2 p.1.2 hx.1.1 hx.2.1
  exact Or.inl (hstep (.markedPoint p) (.faceArc a) ⟨hs, hwe⟩ hx.2)

open Classical in
theorem compactDualEdgeArc_inter_edgeArc_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (i j : Section34CompactEdgeArcIndex K K) (hij : i ≠ j) :
    compactDualCutCell M K hKM (.edgeArc i) ∩ compactDualCutCell M K hKM (.edgeArc j) ⊆
      compactDualCutBoundary M K hKM (.edgeArc i) ∪
        compactDualCutBoundary M K hKM (.edgeArc j) := by
  intro x hx
  have he := compact_edge_eq_of_mem M K hKM i.1.2 j.1.2 hx.1.2 hx.2.2
  have ht : i.1.1 ≠ j.1.1 := fun h => hij (Subtype.ext (Prod.ext h he))
  obtain ⟨s, hs, -, hxS⟩ := exists_compact_faceDisk_of_tetra_inter M K hKM
    i.1.1 j.1.1 ht ⟨hx.1.1, hx.2.1⟩
  have hinc := section34Incident_of_nonempty_compactDualSplitDisk_inter_residual
    M K hKM i.1.2 s.2.1 ⟨x, hx.1.2, hxS⟩
  let p : Section34CompactMarkIndex K K := ⟨(s, i.1.2), hinc⟩
  exact Or.inl (hstep (.markedPoint p) (.edgeArc i) ⟨rfl, hs⟩ ⟨hx.1.2, hxS⟩)

open Classical in
theorem compactDualEdgeArc_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (i : Section34CompactEdgeArcIndex K K) (p : Section34CompactMarkIndex K K) :
    compactDualCutCell M K hKM (.edgeArc i) ∩ compactDualCutCell M K hKM (.markedPoint p) ⊆
      compactDualCutBoundary M K hKM (.edgeArc i) ∪
        compactDualCutBoundary M K hKM (.markedPoint p) := by
  intro x hx
  have he := compact_edge_eq_of_mem M K hKM p.1.2 i.1.2 hx.2.1 hx.1.2
  have hinc := section34Incident_of_nonempty_compactDualFaceDisk_inter_residual
    M K hKM p.1.1 i.1.1.2.1 ⟨x, hx.2.2, hx.1.1⟩
  exact Or.inl (hstep (.markedPoint p) (.edgeArc i) ⟨he, hinc⟩ hx.2)

open Classical in
theorem compactDualMarkedPoint_inter_markedPoint_subset_boundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces] (hKM : K.faces ⊆ M.faces)
    (p q : Section34CompactMarkIndex K K) (hpq : p ≠ q) :
    compactDualCutCell M K hKM (.markedPoint p) ∩ compactDualCutCell M K hKM (.markedPoint q) ⊆
      compactDualCutBoundary M K hKM (.markedPoint p) ∪
        compactDualCutBoundary M K hKM (.markedPoint q) := by
  intro x hx
  have hs := compact_face_eq_of_mem M K hKM p.1.1 q.1.1 hx.1.2 hx.2.2
  have he := compact_edge_eq_of_mem M K hKM p.1.2 q.1.2 hx.1.1 hx.2.1
  exact (hpq (Subtype.ext (Prod.ext hs he))).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualTraceInteriors.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualInteriorSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem compact_inter_boundary_symm {A B Ab Bb : Set E3}
    (h : B ∩ A ⊆ Bb ∪ Ab) : A ∩ B ⊆ Ab ∪ Bb :=
  fun _ hx => (h ⟨hx.2, hx.1⟩).symm

open Classical in
theorem compactDualCutCell_inter_subset_boundaries
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space)
    (hstep : ∀ l m, Section34CompactCutStep l m →
      compactDualCutCell M K hKM l ⊆ compactDualCutBoundary M K hKM m)
    (l m : Section34CompactLabelOf K K) (hne : l ≠ m) :
    compactDualCutCell M K hKM l ∩ compactDualCutCell M K hKM m ⊆
      compactDualCutBoundary M K hKM l ∪ compactDualCutBoundary M K hKM m := by
  classical
  cases l with
  | vertexBall w =>
    exact (compactDualVertexBall_inter_cell_subset_boundary M K hKM hM w m hne).trans
      subset_union_left
  | tetraBall t =>
    exact (compactDualTetraBall_inter_cell_subset_boundary M K hKM hM t m hne).trans
      subset_union_left
  | faceDisk s =>
    by_cases hm : section34BoundedDim m = 3
    · exact compact_inter_boundary_symm
        ((compactDualCutCell_inter_subset_boundary_of_left_dim_eq_three M K hKM hM m
          (.faceDisk s) hm hne.symm).trans
        subset_union_left)
    · have hm2 : section34BoundedDim m ≤ 2 := by
        have hle := section34BoundedDim_le_three m
        omega
      exact (compactDualFaceDisk_inter_cell_subset_boundary M K hKM s m hm2 hne).trans
        subset_union_left
  | splitDisk e =>
    by_cases hm : section34BoundedDim m = 3
    · exact compact_inter_boundary_symm
        ((compactDualCutCell_inter_subset_boundary_of_left_dim_eq_three M K hKM hM m
          (.splitDisk e) hm hne.symm).trans
        subset_union_left)
    · have hm2 : section34BoundedDim m ≤ 2 := by
        have hle := section34BoundedDim_le_three m
        omega
      exact compactDualSplitDisk_inter_cell_subset_boundary M K hM hK hKM hint e m hm2 hne
  | outerFace o =>
    by_cases hm : section34BoundedDim m = 3
    · exact compact_inter_boundary_symm
        ((compactDualCutCell_inter_subset_boundary_of_left_dim_eq_three M K hKM hM m
          (.outerFace o) hm hne.symm).trans
        subset_union_left)
    · have hm2 : section34BoundedDim m ≤ 2 := by
        have hle := section34BoundedDim_le_three m
        omega
      exact (compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o m hm2 hne).trans
        subset_union_left
  | outerArc q =>
    by_cases hm : section34BoundedDim m = 3
    · exact compact_inter_boundary_symm
        ((compactDualCutCell_inter_subset_boundary_of_left_dim_eq_three M K hKM hM m
          (.outerArc q) hm hne.symm).trans
        subset_union_left)
    · have hm2 : section34BoundedDim m ≤ 2 := by
        have hle := section34BoundedDim_le_three m
        omega
      exact compactDualOuterArc_inter_cell_subset_boundary M K hM hK hKM hint q m hm2 hne
  | patch p =>
    cases m with
    | vertexBall w =>
      exact compact_inter_boundary_symm
        ((compactDualVertexBall_inter_cell_subset_boundary M K hKM hM w
        (.patch p) hne.symm).trans
        subset_union_left)
    | tetraBall t =>
      exact compact_inter_boundary_symm
        ((compactDualTetraBall_inter_cell_subset_boundary M K hKM hM t
        (.patch p) hne.symm).trans
        subset_union_left)
    | faceDisk s =>
      exact compact_inter_boundary_symm
        ((compactDualFaceDisk_inter_cell_subset_boundary M K hKM s
        (.patch p) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | splitDisk e =>
      exact compact_inter_boundary_symm
        (compactDualSplitDisk_inter_cell_subset_boundary M K hM hK hKM hint e
        (.patch p) (by simp [section34BoundedDim]) hne.symm)
    | outerFace o =>
      exact compact_inter_boundary_symm
        ((compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
        (.patch p) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | outerArc r =>
      exact compact_inter_boundary_symm
        (compactDualOuterArc_inter_cell_subset_boundary M K hM hK hKM hint r
        (.patch p) (by simp [section34BoundedDim]) hne.symm)
    | patch p' =>
      exact compactDualPatch_inter_patch_subset_boundary M K hKM hstep p p'
        (fun h => hne (congrArg Section34BoundedLabel.patch h))
    | faceArc a =>
      exact compactDualPatch_inter_faceArc_subset_boundary M K hKM hstep p a
    | edgeArc i =>
      exact compactDualPatch_inter_edgeArc_subset_boundary M K hKM hstep p i
    | markedPoint q =>
      exact compactDualPatch_inter_markedPoint_subset_boundary M K hKM hstep p q
  | faceArc a =>
    cases m with
    | vertexBall w =>
      exact compact_inter_boundary_symm
        ((compactDualVertexBall_inter_cell_subset_boundary M K hKM hM w
        (.faceArc a) hne.symm).trans
        subset_union_left)
    | tetraBall t =>
      exact compact_inter_boundary_symm
        ((compactDualTetraBall_inter_cell_subset_boundary M K hKM hM t
        (.faceArc a) hne.symm).trans
        subset_union_left)
    | faceDisk s =>
      exact compact_inter_boundary_symm
        ((compactDualFaceDisk_inter_cell_subset_boundary M K hKM s
        (.faceArc a) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | splitDisk e =>
      exact compact_inter_boundary_symm
        (compactDualSplitDisk_inter_cell_subset_boundary M K hM hK hKM hint e
        (.faceArc a) (by simp [section34BoundedDim]) hne.symm)
    | outerFace o =>
      exact compact_inter_boundary_symm
        ((compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
        (.faceArc a) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | outerArc r =>
      exact compact_inter_boundary_symm
        (compactDualOuterArc_inter_cell_subset_boundary M K hM hK hKM hint r
        (.faceArc a) (by simp [section34BoundedDim]) hne.symm)
    | patch p =>
      exact compact_inter_boundary_symm
        (compactDualPatch_inter_faceArc_subset_boundary M K hKM hstep p a)
    | faceArc a' =>
      exact compactDualFaceArc_inter_faceArc_subset_boundary M K hKM hstep a a'
        (fun h => hne (congrArg Section34BoundedLabel.faceArc h))
    | edgeArc i =>
      exact compactDualFaceArc_inter_edgeArc_subset_boundary M K hKM hstep a i
    | markedPoint q =>
      exact compactDualFaceArc_inter_markedPoint_subset_boundary M K hKM hstep a q
  | edgeArc i =>
    cases m with
    | vertexBall w =>
      exact compact_inter_boundary_symm
        ((compactDualVertexBall_inter_cell_subset_boundary M K hKM hM w
        (.edgeArc i) hne.symm).trans
        subset_union_left)
    | tetraBall t =>
      exact compact_inter_boundary_symm
        ((compactDualTetraBall_inter_cell_subset_boundary M K hKM hM t
        (.edgeArc i) hne.symm).trans
        subset_union_left)
    | faceDisk s =>
      exact compact_inter_boundary_symm
        ((compactDualFaceDisk_inter_cell_subset_boundary M K hKM s
        (.edgeArc i) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | splitDisk e =>
      exact compact_inter_boundary_symm
        (compactDualSplitDisk_inter_cell_subset_boundary M K hM hK hKM hint e
        (.edgeArc i) (by simp [section34BoundedDim]) hne.symm)
    | outerFace o =>
      exact compact_inter_boundary_symm
        ((compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
        (.edgeArc i) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | outerArc r =>
      exact compact_inter_boundary_symm
        (compactDualOuterArc_inter_cell_subset_boundary M K hM hK hKM hint r
        (.edgeArc i) (by simp [section34BoundedDim]) hne.symm)
    | patch p =>
      exact compact_inter_boundary_symm
        (compactDualPatch_inter_edgeArc_subset_boundary M K hKM hstep p i)
    | faceArc a =>
      exact compact_inter_boundary_symm
        (compactDualFaceArc_inter_edgeArc_subset_boundary M K hKM hstep a i)
    | edgeArc i' =>
      exact compactDualEdgeArc_inter_edgeArc_subset_boundary M K hKM hstep i i'
        (fun h => hne (congrArg Section34BoundedLabel.edgeArc h))
    | markedPoint q =>
      exact compactDualEdgeArc_inter_markedPoint_subset_boundary M K hKM hstep i q
  | markedPoint q =>
    cases m with
    | vertexBall w =>
      exact compact_inter_boundary_symm
        ((compactDualVertexBall_inter_cell_subset_boundary M K hKM hM w
        (.markedPoint q) hne.symm).trans
        subset_union_left)
    | tetraBall t =>
      exact compact_inter_boundary_symm
        ((compactDualTetraBall_inter_cell_subset_boundary M K hKM hM t
        (.markedPoint q) hne.symm).trans
        subset_union_left)
    | faceDisk s =>
      exact compact_inter_boundary_symm
        ((compactDualFaceDisk_inter_cell_subset_boundary M K hKM s
        (.markedPoint q) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | splitDisk e =>
      exact compact_inter_boundary_symm
        (compactDualSplitDisk_inter_cell_subset_boundary M K hM hK hKM hint e
        (.markedPoint q) (by simp [section34BoundedDim]) hne.symm)
    | outerFace o =>
      exact compact_inter_boundary_symm
        ((compactDualOuterFace_inter_cell_subset_boundary M K hM hK hKM hint o
        (.markedPoint q) (by simp [section34BoundedDim]) hne.symm).trans
        subset_union_left)
    | outerArc r =>
      exact compact_inter_boundary_symm
        (compactDualOuterArc_inter_cell_subset_boundary M K hM hK hKM hint r
        (.markedPoint q) (by simp [section34BoundedDim]) hne.symm)
    | patch p =>
      exact compact_inter_boundary_symm
        (compactDualPatch_inter_markedPoint_subset_boundary M K hKM hstep p q)
    | faceArc a =>
      exact compact_inter_boundary_symm
        (compactDualFaceArc_inter_markedPoint_subset_boundary M K hKM hstep a q)
    | edgeArc i =>
      exact compact_inter_boundary_symm
        (compactDualEdgeArc_inter_markedPoint_subset_boundary M K hKM hstep i q)
    | markedPoint q' =>
      exact compactDualMarkedPoint_inter_markedPoint_subset_boundary M K hKM q q'
        (fun h => hne (congrArg Section34BoundedLabel.markedPoint h))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualInteriorSeparation.lean ======
