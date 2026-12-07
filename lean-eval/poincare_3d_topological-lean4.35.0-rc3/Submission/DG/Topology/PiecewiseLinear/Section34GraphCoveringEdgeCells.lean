-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphCores.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedEdgeCells.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeGraphRegions.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphCoveringEdgeCells.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.ShrinkingLemma
import Submission.DG.Topology.PiecewiseLinear.Section34Frame
import Submission.DG.Topology.PiecewiseLinear.Section34MarkedPiercedCells
import Submission.DG.Topology.PiecewiseLinear.Section34BoundaryDiskFamilies
import Mathlib.Topology.Compactness.LocallyCompact
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdges

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphCores.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

theorem isClosed_preimage_graphSkeletonSpace (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) :
    IsClosed {x : 𝒦.complex.space | 𝒦.map x ∈ graphSkeletonSpace 𝒦} := by
  let F : 𝒦.complex.faces → Set 𝒦.complex.space := fun s =>
    {x | s.1.card ≤ 2 ∧ (x : Ea) ∈ convexHull ℝ (s.1 : Set Ea)}
  have hFloc : LocallyFinite F := 𝒦.locallyFinite.subset fun s x hx => hx.2
  have hFclosed : ∀ s, IsClosed (F s) := by
    intro s
    by_cases hs : s.1.card ≤ 2
    · have heq : F s = (Subtype.val : 𝒦.complex.space → Ea) ⁻¹'
          convexHull ℝ (s.1 : Set Ea) := by
        ext x
        exact ⟨fun hx => hx.2, fun hx => ⟨hs, hx⟩⟩
      rw [heq]
      exact (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage
        continuous_subtype_val
    · have heq : F s = ∅ := eq_empty_of_forall_notMem fun x hx => hs hx.1
      rw [heq]
      exact isClosed_empty
  have heq : {x : 𝒦.complex.space | 𝒦.map x ∈ graphSkeletonSpace 𝒦} = ⋃ s, F s := by
    ext x
    constructor
    · intro hx
      change 𝒦.map x ∈ ⋃ t ∈
        {t : Finset Ea | t ∈ 𝒦.complex.faces ∧ t.card ≤ 2}, simplexBody 𝒦 t at hx
      obtain ⟨t, ⟨ht, hcard⟩, y, hy, hxy⟩ := mem_iUnion₂.mp hx
      have hyx : y = x :=
        𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space ht hy) x.2 hxy
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hcard, hyx ▸ hy⟩
    · intro hx
      obtain ⟨s, hcard, hx⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨s.1, ⟨s.2, hcard⟩, x, hx, rfl⟩
  rw [heq]
  exact hFloc.isClosed_iUnion hFclosed

theorem isClosed_graphSkeletonSpace_in_domain (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) :
    IsClosed {x : U | (x : M₁) ∈ graphSkeletonSpace 𝒦} := by
  obtain ⟨C, hC, hpre⟩ := 𝒦.isEmbedding.isInducing.isClosed_iff.mp
    (isClosed_preimage_graphSkeletonSpace 𝒦)
  have heq : (Subtype.val : U → M₁) ⁻¹' C = {x : U | (x : M₁) ∈ graphSkeletonSpace 𝒦} := by
    ext x
    obtain ⟨y, hy, hmap⟩ := 𝒦.bijOn.surjOn x.2
    have he := Set.ext_iff.mp hpre ⟨y, hy⟩
    change (𝒦.map y ∈ C ↔ 𝒦.map y ∈ graphSkeletonSpace 𝒦) at he
    rwa [hmap] at he
  exact heq ▸ hC.preimage continuous_subtype_val

theorem exists_section34_graph_cores
    {Cp : Section34VertexIndex 𝒦 𝒦' → Set M₁}
    (hcompact : ∀ w, IsCompact (Cp w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hvertex : ∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w))
    (hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w)) :
    ∃ Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁,
      (∀ w, IsCompact (Kcore w) ∧ simplexBody 𝒦' w.1 ⊆ Kcore w ∧
        Kcore w ⊆ interior (Cp w)) ∧ graphSkeletonSpace 𝒦 ⊆ ⋃ w, Kcore w := by
  let f : 𝒦.complex.space → M₁ := fun x => 𝒦.map x
  let A : Section34VertexIndex 𝒦 𝒦' → Set 𝒦.complex.space := fun w =>
    f ⁻¹' interior (Cp w)
  let S : Set 𝒦.complex.space := f ⁻¹' graphSkeletonSpace 𝒦
  have hSclosed : IsClosed S := isClosed_preimage_graphSkeletonSpace 𝒦
  have hAopen : ∀ w, IsOpen (A w) := fun w =>
    isOpen_interior.preimage 𝒦.isEmbedding.continuous
  have hSA : S ⊆ ⋃ w, A w := by
    intro x hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.mpr ⟨w, hw⟩
  obtain ⟨V, hVopen, hSV, hVloc, hVA⟩ :=
    precise_refinement_set hSclosed A hAopen hSA
  obtain ⟨O, hSO, -, hOV⟩ := exists_subset_iUnion_closure_subset hSclosed hVopen
    (fun x _ => hVloc.point_finite x) hSV
  have hOr : ∀ w, closure (O w) ⊆ f ⁻¹' Cp w := fun w x hx =>
    (interior_subset : interior (Cp w) ⊆ Cp w) (hVA w (hOV w hx))
  have hrange : U ⊆ range f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := 𝒦.bijOn.surjOn hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hOcompact : ∀ w, IsCompact (closure (O w)) := fun w =>
    (𝒦.isEmbedding.isInducing.isCompact_preimage' (hcompact w)
      ((hCpU w).trans hrange)).of_isClosed_subset isClosed_closure (hOr w)
  let Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁ := fun w =>
    f '' closure (O w) ∪ simplexBody 𝒦' w.1
  refine ⟨Kcore, fun w => ⟨?_, subset_union_right, ?_⟩, ?_⟩
  · refine ((hOcompact w).image 𝒦.isEmbedding.continuous).union ?_
    exact (w.1.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (𝒦'.continuousOn.mono (𝒦'.complex.convexHull_subset_space w.2.1))
  · rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hy
      exact hVA w (hOV w hx)
    · exact hvertex w hy
  · intro y hy
    have hyU : y ∈ U := by
      obtain ⟨w, hw⟩ := mem_iUnion.mp (hcover hy)
      exact hCpU w (interior_subset hw)
    obtain ⟨x, hx, rfl⟩ := 𝒦.bijOn.surjOn hyU
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hSO (show (⟨x, hx⟩ : 𝒦.complex.space) ∈ S from hy))
    exact mem_iUnion.mpr ⟨w, Or.inl ⟨⟨x, hx⟩, subset_closure hw, rfl⟩⟩

theorem exists_section34_graph_cores_of_isPLCellOn
    {Cp CpBd : Section34VertexIndex 𝒦 𝒦' → Set M₁}
    (hcell : ∀ w, IsPLCellOn 3 (Cp w) (CpBd w)) (hCpU : ∀ w, Cp w ⊆ U)
    (hvertex : ∀ w, simplexBody 𝒦' w.1 ⊆ interior (Cp w))
    (hcover : graphSkeletonSpace 𝒦 ⊆ ⋃ w, interior (Cp w)) :
    ∃ Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁,
      (∀ w, IsCompact (Kcore w) ∧ simplexBody 𝒦' w.1 ⊆ Kcore w ∧
        Kcore w ⊆ Cp w \ CpBd w) ∧ graphSkeletonSpace 𝒦 ⊆ ⋃ w, Kcore w := by
  obtain ⟨Kcore, hKcore, hcover⟩ := exists_section34_graph_cores
    (fun w => (hcell w).isCompact) hCpU hvertex hcover
  refine ⟨Kcore, fun w => ⟨(hKcore w).1, (hKcore w).2.1, ?_⟩, hcover⟩
  rw [(hcell w).sdiff_boundary_eq_interior]
  exact (hKcore w).2.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphCores.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedEdgeCells.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_section34_pierced_edge_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    {ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hends : ∀ e, src (.splitDisk e) =
      src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (e : Section34EdgeIndex 𝒦 𝒦') {O G : Set M}
    (hO : IsOpen O) (hDO : src (.splitDisk e) ⊆ O) (hG : IsCompact G)
    (hGC : G ⊆ interior (src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2))) :
    ∃ A B : Set M, IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ src (.splitDisk e) ∧ A ∩ B ⊆ O ∧
      A ∪ B ⊆ src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2) ∧
      G ⊆ interior A ∪ interior B ∧
      A \ O = src (.vertexBall (ends e).1) \ O ∧
      B \ O = src (.vertexBall (ends e).2) \ O ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ O ∧
        IsPLHomeomorphInto 3 φ₀ (src (.vertexBall (ends e).1)) ∧
        IsPLHomeomorphInto 3 φ₁ (src (.vertexBall (ends e).2)) ∧
        φ₀ '' src (.vertexBall (ends e).1) = A ∧ φ₁ '' src (.vertexBall (ends e).2) = B ∧
        EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  have h₀ : IsPLCellOn 3 (src (.vertexBall (ends e).1)) (srcBd (.vertexBall (ends e).1)) :=
    hframe.2.2.2.1 (.vertexBall (ends e).1)
  have h₁ : IsPLCellOn 3 (src (.vertexBall (ends e).2)) (srcBd (.vertexBall (ends e).2)) :=
    hframe.2.2.2.1 (.vertexBall (ends e).2)
  have hD : IsPLCellOn 2 (src (.splitDisk e)) (srcBd (.splitDisk e)) :=
    hframe.2.2.2.1 (.splitDisk e)
  have hD₀ := section34_splitDisk_subset_vertex_boundary hframe hends (ends e).1 e (Or.inl rfl)
  have hD₁ := section34_splitDisk_subset_vertex_boundary hframe hends (ends e).2 e (Or.inr rfl)
  rw [h₀.boundary_eq_frontier] at hD₀
  rw [h₁.boundary_eq_frontier] at hD₁
  obtain ⟨A, B, hA, hB, hnonempty, hcircle, hmid, hlens, hAB, hcover, hAeq, hBeq, hmaps, -⟩ :=
    exists_pierced_cell_pair_covering_compact h₀.isPolyhedralBall h₁.isPolyhedralBall
      (hends e ▸ hD.isPolyhedralBall) ((hends e).symm.subset.trans hD₀)
      ((hends e).symm.subset.trans hD₁) hO ((hends e).symm.subset.trans hDO) hG hGC
  exact ⟨A, B, hA, hB, hnonempty, hcircle, hmid.trans (hends e).symm.subset,
    hlens, hAB, hcover, hAeq, hBeq, hmaps⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercedEdgeCells.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeGraphRegions.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}

theorem isCompact_inter_graphSkeletonSpace {C : Set M} (hC : IsCompact C) (hCU : C ⊆ U) :
    IsCompact (C ∩ graphSkeletonSpace 𝒦) := by
  let f : 𝒦.complex.space → M := fun x => 𝒦.map x
  have hrange : C ⊆ range f := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := 𝒦.bijOn.surjOn (hCU hx)
    exact ⟨⟨z, hz⟩, hzx⟩
  have hc : IsCompact (f ⁻¹' C) := 𝒦.isEmbedding.isInducing.isCompact_preimage' hC hrange
  have hpre := hc.inter_right (isClosed_preimage_graphSkeletonSpace 𝒦)
  have heq : f '' (f ⁻¹' C ∩ f ⁻¹' graphSkeletonSpace 𝒦) = C ∩ graphSkeletonSpace 𝒦 := by
    apply Subset.antisymm
    · rintro x ⟨z, hz, rfl⟩
      exact hz
    · intro x hx
      obtain ⟨z, hz, hzx⟩ := 𝒦.bijOn.surjOn (hCU hx.1)
      refine ⟨⟨z, hz⟩, ?_, hzx⟩
      change 𝒦.map z ∈ C ∩ graphSkeletonSpace 𝒦
      rwa [hzx]
  exact heq ▸ hpre.image 𝒦.isEmbedding.continuous

theorem exists_section34_splitDisk_vertex_neighborhood [T2Space M]
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (e : Section34EdgeIndex 𝒦 𝒦') {O : Set M} (hO : IsOpen O)
    (hDO : src (.splitDisk e) ⊆ O) :
    ∃ V : Set M, IsOpen V ∧ src (.splitDisk e) ⊆ V ∧ V ⊆ O ∩ U ∧
      ∀ w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint V (src (.vertexBall w)) := by
  obtain ⟨-, -, -, hcell, -, -, -, hLF, hcover, -, -, -, -, -, -, -, -, -, -, -, -,
    hinc, -⟩ := hframe
  have hsrcU : ∀ l, src l ⊆ U := fun l => (subset_iUnion src l).trans hcover.subset
  let F : Section34CutLabelOf 𝒦 𝒦' → Set U := fun l => Subtype.val ⁻¹' src l
  have hFlf : LocallyFinite F := by
    intro x
    obtain ⟨V, hV, hfin⟩ := hLF x x.2
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt hV, hfin.subset ?_⟩
    rintro l ⟨y, hyl, hyV⟩
    exact ⟨y, hyl, hyV⟩
  let J := {w : Section34VertexIndex 𝒦 𝒦' // w ≠ (ends e).1 ∧ w ≠ (ends e).2}
  let B : Set U := ⋃ w : J, F (.vertexBall w.1)
  have hvc : LocallyFinite (fun w : Section34VertexIndex 𝒦 𝒦' => F (.vertexBall w)) :=
    hFlf.comp_injective (fun _ _ heq => Section34Label.vertexBall.inj heq)
  have hBc : IsClosed B := (hvc.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun w => (hcell (.vertexBall w.1)).isCompact.isClosed.preimage continuous_subtype_val)
  let V := (Subtype.val '' Bᶜ) ∩ O
  refine ⟨V, (hU.isOpenMap_subtype_val _ hBc.isOpen_compl).inter hO, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨⟨⟨x, hsrcU _ hx⟩, ?_, rfl⟩, hDO hx⟩
    intro hxB
    obtain ⟨w, hxw⟩ := mem_iUnion.mp hxB
    have hwe := hinc w.1 e ⟨x, hxw, hx⟩
    exact (eq_or_eq_of_section34VertexIndex_subset e (hends e) hwe).elim w.2.1 w.2.2
  · rintro x ⟨⟨y, -, rfl⟩, hxO⟩
    exact ⟨hxO, y.2⟩
  · intro w hw₀ hw₁
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨y, hy, rfl⟩, -⟩ hx
    exact hy (mem_iUnion.mpr ⟨⟨w, hw₀, hw₁⟩, hx⟩)

theorem exists_section34_compact_edge_graph_region [T2Space M]
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (e : Section34EdgeIndex 𝒦 𝒦') {O : Set M} (hO : IsOpen O)
    (hDO : src (.splitDisk e) ⊆ O) :
    ∃ V G : Set M, IsOpen V ∧ src (.splitDisk e) ⊆ V ∧ V ⊆ O ∩ U ∧
      IsCompact G ∧ G ⊆ O ∩ U ∧
      G ⊆ interior (src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2)) ∧
      graphSkeletonSpace 𝒦 ∩ V ⊆ G ∧
      ∀ w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint V (src (.vertexBall w)) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨W, hW, hDW, hWO, hforeign⟩ :=
    exists_section34_splitDisk_vertex_neighborhood hU hframe ends hends e hO hDO
  have hD : IsCompact (src (.splitDisk e)) := (hframe.2.2.2.1 (.splitDisk e)).isCompact
  obtain ⟨L, hL, hDL, hLW⟩ := exists_compact_between hD hW hDW
  have hLU : L ⊆ U := hLW.trans (hWO.trans inter_subset_right)
  have hpair : W ∩ interior (section34CutNeighborhood src) ⊆
      src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2) := by
    intro x hx
    obtain ⟨w, hxw⟩ := mem_iUnion.mp (interior_subset hx.2)
    by_cases hw₀ : w = (ends e).1
    · exact Or.inl (hw₀ ▸ hxw)
    · by_cases hw₁ : w = (ends e).2
      · exact Or.inr (hw₁ ▸ hxw)
      · exact (Set.disjoint_left.mp (hforeign w hw₀ hw₁) hx.1 hxw).elim
  have hpairI := interior_maximal hpair (hW.inter isOpen_interior)
  have hgraphI : graphSkeletonSpace 𝒦 ⊆ interior (section34CutNeighborhood src) :=
    subset_interior_iff_mem_nhdsSet.mpr hN.mem_nhdsSet
  refine ⟨interior L, L ∩ graphSkeletonSpace 𝒦, isOpen_interior, hDL,
    interior_subset.trans (hLW.trans hWO), isCompact_inter_graphSkeletonSpace hL hLU,
    inter_subset_left.trans (hLW.trans hWO), ?_, ?_, ?_⟩
  · intro x hx
    exact hpairI ⟨hLW hx.1, hgraphI hx.2⟩
  · exact fun _ hx => ⟨interior_subset hx.2, hx.1⟩
  · intro w hw₀ hw₁
    exact (hforeign w hw₀ hw₁).mono_left (interior_subset.trans hLW)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeGraphRegions.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphCoveringEdgeCells.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_section34_graph_covering_edge_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (e : Section34EdgeIndex 𝒦 𝒦') {O : Set M} (hO : IsOpen O)
    (hDO : src (.splitDisk e) ⊆ O) :
    ∃ V A B : Set M, IsOpen V ∧ src (.splitDisk e) ⊆ V ∧ V ⊆ O ∩ U ∧
      (∀ w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint V (src (.vertexBall w))) ∧
      IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ src (.splitDisk e) ∧ A ∩ B ⊆ V ∧
      A ∪ B ⊆ src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2) ∧
      graphSkeletonSpace 𝒦 ∩ V ⊆ interior A ∪ interior B ∧
      A \ V = src (.vertexBall (ends e).1) \ V ∧
      B \ V = src (.vertexBall (ends e).2) \ V ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ V ∧
        IsPLHomeomorphInto 3 φ₀ (src (.vertexBall (ends e).1)) ∧
        IsPLHomeomorphInto 3 φ₁ (src (.vertexBall (ends e).2)) ∧
        φ₀ '' src (.vertexBall (ends e).1) = A ∧ φ₁ '' src (.vertexBall (ends e).2) = B ∧
        EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  obtain ⟨V, G, hV, hDV, hVO, hG, -, hGP, hGV, hforeign⟩ :=
    exists_section34_compact_edge_graph_region hU hframe hN ends (fun e => (hends e).1)
      e hO hDO
  obtain ⟨A, B, hA, hB, hn, hs, hm, hl, hu, hc, hdA, hdB, hmaps⟩ :=
    exists_section34_pierced_edge_cells hframe (fun e => (hends e).2) e hV hDV hG hGP
  exact ⟨V, A, B, hV, hDV, hVO, hforeign, hA, hB, hn, hs, hm, hl, hu,
    hGV.trans hc, hdA, hdB, hmaps⟩

theorem exists_section34_crossing_marked_edge_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (p : Section34VertexIndex 𝒦 𝒦' → M) (hpinj : Function.Injective p)
    (hp : ∀ w, p w ∈ src (.vertexBall w))
    (hpg : ∀ w, p w ∈ graphSkeletonSpace 𝒦)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (e : Section34EdgeIndex 𝒦 𝒦') {O : Set M} (hO : IsOpen O)
    (hDO : src (.splitDisk e) ⊆ O) :
    ∃ V A B : Set M, IsOpen V ∧ src (.splitDisk e) ⊆ V ∧ V ⊆ O ∩ U ∧
      (∀ w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint V (src (.vertexBall w))) ∧
      IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ src (.splitDisk e) ∧ A ∩ B ⊆ V ∧
      A ∪ B ⊆ src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2) ∧
      graphSkeletonSpace 𝒦 ∩ V ⊆ interior A ∪ interior B ∧
      A \ V = src (.vertexBall (ends e).1) \ V ∧
      B \ V = src (.vertexBall (ends e).2) \ V ∧
      p (ends e).1 ∉ B ∧ p (ends e).2 ∉ A ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A ∩ interior B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier A \ B)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B ∩ interior A)) ∧
      (frontier A ∩ frontier B ⊆ closure (frontier B \ A)) ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ V ∧
        IsPLHomeomorphInto 3 φ₀ (src (.vertexBall (ends e).1)) ∧
        IsPLHomeomorphInto 3 φ₁ (src (.vertexBall (ends e).2)) ∧
        φ₀ '' src (.vertexBall (ends e).1) = A ∧ φ₁ '' src (.vertexBall (ends e).2) = B ∧
        EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  obtain ⟨V, G, hV, hDV, hVO, hG, -, hGP, hGV, hforeign⟩ :=
    exists_section34_compact_edge_graph_region hU hframe hN ends (fun e => (hends e).1)
      e hO hDO
  have h₀ : IsPLCellOn 3 (src (.vertexBall (ends e).1)) (srcBd (.vertexBall (ends e).1)) :=
    hframe.2.2.2.1 (.vertexBall (ends e).1)
  have h₁ : IsPLCellOn 3 (src (.vertexBall (ends e).2)) (srcBd (.vertexBall (ends e).2)) :=
    hframe.2.2.2.1 (.vertexBall (ends e).2)
  have hD : IsPLCellOn 2 (src (.splitDisk e)) (srcBd (.splitDisk e)) :=
    hframe.2.2.2.1 (.splitDisk e)
  have hD₀ := section34_splitDisk_subset_vertex_boundary hframe
    (fun e => (hends e).2) (ends e).1 e (Or.inl rfl)
  have hD₁ := section34_splitDisk_subset_vertex_boundary hframe
    (fun e => (hends e).2) (ends e).2 e (Or.inr rfl)
  rw [h₀.boundary_eq_frontier] at hD₀
  rw [h₁.boundary_eq_frontier] at hD₁
  have hpI (w) (hw : p w ∈ src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2)) :
      p w ∈ interior (src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2)) :=
    hGP (hGV ⟨hpg w, hDV ((hends e).2.symm.subset hw)⟩)
  obtain ⟨A, B, hA, hB, -, hn₀, -, hn₁, hn, hs, hm, hl, hu, hc, hdA, hdB,
    hinA, houtA, hinB, houtB, hmaps⟩ :=
    exists_crossing_pierced_cell_pair_excluding_opposite_markers
      h₀.isPolyhedralBall h₁.isPolyhedralBall
      ((hends e).2 ▸ hD.isPolyhedralBall) ((hends e).2.symm.subset.trans hD₀)
      ((hends e).2.symm.subset.trans hD₁) hV ((hends e).2.symm.subset.trans hDV) hG hGP
      (hp _) (hp _) (hpI _) (hpI _) (fun he => hne e (hpinj he))
  exact ⟨V, A, B, hV, hDV, hVO, hforeign, hA, hB, hn, hs,
    hm.trans (hends e).2.symm.subset, hl, hu, hGV.trans hc, hdA, hdB, hn₀, hn₁,
    hinA, houtA, hinB, houtB, hmaps⟩

theorem exists_section34_marked_graph_covering_edge_cells
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [HasGroupoid M (plGroupoid 3)]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M}
    (hU : IsOpen U) (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hN : IsLocallyFiniteRegularNeighborhoodOf (n := 3)
      (section34CutNeighborhood src) (graphSkeletonSpace 𝒦) U)
    (ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea) ∧
      src (.splitDisk e) = src (.vertexBall (ends e).1) ∩ src (.vertexBall (ends e).2))
    (p : Section34VertexIndex 𝒦 𝒦' → M) (hpinj : Function.Injective p)
    (hp : ∀ w, p w ∈ src (.vertexBall w))
    (hpg : ∀ w, p w ∈ graphSkeletonSpace 𝒦)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2)
    (e : Section34EdgeIndex 𝒦 𝒦') {O : Set M} (hO : IsOpen O)
    (hDO : src (.splitDisk e) ⊆ O) :
    ∃ V A B : Set M, IsOpen V ∧ src (.splitDisk e) ⊆ V ∧ V ⊆ O ∩ U ∧
      (∀ w, w ≠ (ends e).1 → w ≠ (ends e).2 → Disjoint V (src (.vertexBall w))) ∧
      IsPLCellOn 3 A (frontier A) ∧ IsPLCellOn 3 B (frontier B) ∧
      (interior A ∩ interior B).Nonempty ∧
      IsPolyhedralSphere (n := 3) 1 (frontier A ∩ frontier B) ∧
      frontier A ∩ frontier B ⊆ src (.splitDisk e) ∧ A ∩ B ⊆ V ∧
      A ∪ B ⊆ src (.vertexBall (ends e).1) ∪ src (.vertexBall (ends e).2) ∧
      graphSkeletonSpace 𝒦 ∩ V ⊆ interior A ∪ interior B ∧
      A \ V = src (.vertexBall (ends e).1) \ V ∧
      B \ V = src (.vertexBall (ends e).2) \ V ∧
      p (ends e).1 ∉ B ∧ p (ends e).2 ∉ A ∧
      ∃ (D : Set M) (φ₀ φ₁ : M ≃ M), IsCompact D ∧ D ⊆ V ∧
        IsPLHomeomorphInto 3 φ₀ (src (.vertexBall (ends e).1)) ∧
        IsPLHomeomorphInto 3 φ₁ (src (.vertexBall (ends e).2)) ∧
        φ₀ '' src (.vertexBall (ends e).1) = A ∧ φ₁ '' src (.vertexBall (ends e).2) = B ∧
        EqOn φ₀ id Dᶜ ∧ EqOn φ₁ id Dᶜ := by
  obtain ⟨V, A, B, hV, hDV, hVO, hforeign, hA, hB, hn, hs, hm, hl, hu,
    hc, hdA, hdB, hn₀, hn₁, -, -, -, -, hmaps⟩ :=
    exists_section34_crossing_marked_edge_cells hU hframe hN ends hends p hpinj hp hpg hne
      e hO hDO
  exact ⟨V, A, B, hV, hDV, hVO, hforeign, hA, hB, hn, hs, hm, hl, hu,
    hc, hdA, hdB, hn₀, hn₁, hmaps⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphCoveringEdgeCells.lean ======
