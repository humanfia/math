-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphResidualSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteBoundaryCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphVertexBoundaryCover.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34RefinedResidualBalls.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphTetrahedronBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphSplitBoundary.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34GraphCellSeparation
import Submission.DG.Topology.PiecewiseLinear.Section34GraphCutFamily
import Mathlib.Topology.LocallyFinite
import Submission.DG.Topology.PiecewiseLinear.BoundaryBallFamilyComplement
import Submission.DG.Topology.PiecewiseLinear.Section34GraphBoundaryDisks
import Submission.DG.Topology.PiecewiseLinear.Section34GraphEdgeArcs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphResidualSeparation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem section34GraphResidualCell_subset_iff
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {s t : Finset Ea} (hs : s ∈ 𝒦.complex.faces) (ht : t ∈ 𝒦.complex.faces)
    (hcard : 3 ≤ s.card) :
    section34GraphResidualCell 𝒦 𝒦' s ⊆ section34GraphResidualCell 𝒦 𝒦' t ↔ s ⊆ t := by
  classical
  constructor
  · intro hst v hvs
    by_contra hvt
    obtain ⟨q, hvq, hqs, hqcard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.singleton_subset_iff.mpr hvs) (by simp : ({v} : Finset Ea).card ≤ 3) hcard
    have hqne : q.Nonempty := Finset.card_pos.mp (by omega)
    have hq := 𝒦.complex.down_closed hs hqs hqne
    have hqR : section34GraphResidualCell 𝒦 𝒦' q ⊆ section34GraphResidualCell 𝒦 𝒦' s :=
      section34GraphResidualCell_mono_of_incident fun x hx =>
        subset_convexHull ℝ _ (hqs hx)
    have hqIt : (q ∩ t).card ≤ 2 := by
      have hne : q ∩ t ≠ q := fun heq =>
        hvt ((Finset.mem_inter.mp (heq.symm ▸ hvq (Finset.mem_singleton_self v))).2)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, hne⟩)
      omega
    have hem : section34GraphResidualCell 𝒦 𝒦' (q ∩ t) = ∅ := by
      rcases (q ∩ t).eq_empty_or_nonempty with hqt | hqt
      · simp [hqt, section34GraphResidualCell, simplexBody]
      · exact section34GraphResidualCell_eq_empty_of_card_le_two hsub hmap
          (𝒦.complex.down_closed hq Finset.inter_subset_left hqt) hqIt
    obtain ⟨B, hB⟩ := exists_isPLCellOn_section34GraphResidualTriangle hsub hmap
      (⟨q, hq, hqcard⟩ : Section34SimplexIndex 𝒦 3)
    obtain ⟨x, hx⟩ := hB.nonempty
    have hxI : x ∈ section34GraphResidualCell 𝒦 𝒦' q ∩ section34GraphResidualCell 𝒦 𝒦' t :=
      ⟨hx, hst (hqR hx)⟩
    rw [section34GraphResidualCell_inter hsub hmap hq ht, hem] at hxI
    exact hxI
  · intro hst
    exact section34GraphResidualCell_mono_of_incident fun x hx =>
      subset_convexHull ℝ _ (hst hx)

theorem section34GraphResidualCell_not_subset_vertex_union
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) (hcard : 3 ≤ t.card) :
    ¬ section34GraphResidualCell 𝒦 𝒦' t ⊆
      ⋃ w : Section34VertexIndex 𝒦 𝒦', section34GraphVertexCell 𝒦 𝒦' w := by
  obtain ⟨s, hst, hscard⟩ := Finset.exists_subset_card_eq hcard
  have hs := 𝒦.complex.down_closed ht hst (Finset.card_pos.mp (by omega : 0 < s.card))
  have hRs : section34GraphResidualCell 𝒦 𝒦' s ⊆ section34GraphResidualCell 𝒦 𝒦' t :=
    section34GraphResidualCell_mono_of_incident fun x hx =>
      subset_convexHull ℝ _ (hst hx)
  obtain ⟨B, hB⟩ := exists_isPLCellOn_section34GraphResidualTriangle hsub hmap
    (⟨s, hs, hscard⟩ : Section34SimplexIndex 𝒦 3)
  obtain ⟨x, hx⟩ := closure_nonempty_iff.mp hB.nonempty
  intro h
  exact hx.2 (h (hRs (subset_closure hx)))

theorem section34GraphResidualTetrahedron_subset_iff
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s t : Section34SimplexIndex 𝒦 4) :
    section34GraphResidualCell 𝒦 𝒦' s.1 ⊆ section34GraphResidualCell 𝒦 𝒦' t.1 ↔ s = t := by
  rw [section34GraphResidualCell_subset_iff hsub hmap s.2.1 t.2.1 (by omega)]
  exact ⟨fun h => Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.2.2, t.2.2])),
    fun h => h ▸ subset_rfl⟩

theorem section34GraphCutFamily_subset_strict_on_tetrahedra
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (t : Section34SimplexIndex 𝒦 4) (l : Section34CutLabelOf 𝒦 𝒦')
    (h : section34GraphCutFamily 𝒦 𝒦' (.tetraBall t) ⊆ section34GraphCutFamily 𝒦 𝒦' l) :
    (.tetraBall t : Section34CutLabelOf 𝒦 𝒦') = l := by
  let C := section34GraphVertexCell 𝒦 𝒦'
  let N := ⋃ w, C w
  have hRN : ¬ section34GraphResidualCell 𝒦 𝒦' t.1 ⊆ N :=
    section34GraphResidualCell_not_subset_vertex_union hsub hmap t.2.1 (by omega)
  have hEN (e : Section34EdgeIndex 𝒦 𝒦') : section34GraphSplitCell 𝒦 𝒦' e ⊆ N := by
    obtain ⟨w, z, -, -, heq⟩ := exists_section34GraphSplitCell_endpoints hsub hmap e
    exact (heq.subset.trans inter_subset_left).trans (subset_iUnion C w)
  cases l with
  | vertexBall w => exact (hRN (h.trans (subset_iUnion C w))).elim
  | tetraBall s =>
      exact congrArg Section34Label.tetraBall
        ((section34GraphResidualTetrahedron_subset_iff hsub hmap t s).mp h)
  | splitDisk e => exact (hRN (h.trans (hEN e))).elim
  | faceDisk s =>
      have hts := (section34GraphResidualCell_subset_iff hsub hmap t.2.1 s.2.1
        (by omega)).mp h
      have hle := Finset.card_le_card hts
      rw [t.2.2, s.2.2] at hle
      omega
  | patch x => exact (hRN ((h.trans inter_subset_right).trans
      (subset_iUnion C x.1.2))).elim
  | faceArc a => exact (hRN ((h.trans inter_subset_left).trans
      (subset_iUnion C a.1.2))).elim
  | edgeArc i => exact (hRN ((h.trans inter_subset_right).trans (hEN i.1.2))).elim
  | markedPoint p => exact (hRN ((h.trans inter_subset_left).trans (hEN p.1.2))).elim

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphResidualSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteBoundaryCover.lean ======
section


open Set Topology

theorem frontier_subset_iUnion_of_locallyFinite_closed_cover
    {ι X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) (hcover : (⋃ i, F i) = U)
    (hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (F i ∩ V).Nonempty}.Finite) (i : ι) :
    frontier (F i) ⊆ ⋃ j ∈ {j | j ≠ i}, F j := by
  classical
  intro x hx
  have hxU : x ∈ U := hcover ▸ mem_iUnion_of_mem i ((hF i).frontier_subset hx)
  by_contra hnot
  have hxnot : ∀ j, j ≠ i → x ∉ F j := fun j hji hxj =>
    hnot (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
  obtain ⟨V, hV, hfin⟩ := hlocal x hxU
  let A := {j | (F j ∩ V).Nonempty} \ {i}
  have hAc : (⋂ j ∈ A, (F j)ᶜ) ∈ 𝓝 x := (Filter.biInter_mem hfin.sdiff).mpr
    fun j hj => (hF j).isOpen_compl.mem_nhds (hxnot j hj.2)
  have hN : (U ∩ V) ∩ (⋂ j ∈ A, (F j)ᶜ) ∈ 𝓝 x :=
    Filter.inter_mem (Filter.inter_mem (hU.mem_nhds hxU) hV) hAc
  have hsub : (U ∩ V) ∩ (⋂ j ∈ A, (F j)ᶜ) ⊆ F i := by
    rintro y ⟨⟨hyU, hyV⟩, hyA⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp (hcover.symm ▸ hyU)
    by_cases hji : j = i
    · exact hji ▸ hyj
    · exact (mem_iInter₂.mp hyA j ⟨⟨y, hyj, hyV⟩, hji⟩ hyj).elim
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hN hsub))
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/LocallyFiniteBoundaryCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphVertexBoundaryCover.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

omit [FiniteDimensional ℝ Ea] [T2Space M] in
theorem section34GraphResidualCell_subset_compl_interior_vertex_union (t : Finset Ea) :
    section34GraphResidualCell 𝒦 𝒦' t ⊆
      (interior (⋃ w : Section34VertexIndex 𝒦 𝒦', section34GraphVertexCell 𝒦 𝒦' w))ᶜ :=
  closure_minimal (fun _ hx => fun hi => hx.2 (interior_subset hi))
    isOpen_interior.isClosed_compl

theorem section34GraphResidualCell_inter_vertex_subset_boundary
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifoldWithBoundary 3 𝒦'.complex)
    (t : Finset Ea) (w : Section34VertexIndex 𝒦 𝒦') :
    section34GraphResidualCell 𝒦 𝒦' t ∩ section34GraphVertexCell 𝒦 𝒦' w ⊆
      section34GraphVertexBoundary 𝒦 𝒦' w := by
  have hcell := isPLCellOn_section34GraphVertexCell hsub hmap hK' w
  rw [hcell.boundary_eq_frontier, hcell.isCompact.isClosed.frontier_eq]
  intro x hx
  exact ⟨hx.2, fun hi => section34GraphResidualCell_subset_compl_interior_vertex_union t
    hx.1 (interior_mono (subset_iUnion (section34GraphVertexCell 𝒦 𝒦') w) hi)⟩

theorem section34GraphVertexBoundary_eq_iUnion_splits_union_patches
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (w : Section34VertexIndex 𝒦 𝒦') :
    section34GraphVertexBoundary 𝒦 𝒦' w =
      (⋃ e : Section34EdgeIndex 𝒦 𝒦', ⋃ (_ : w.1 ⊆ e.1),
        section34GraphSplitCell 𝒦 𝒦' e) ∪
      ⋃ t : Section34SimplexIndex 𝒦 4, ⋃ (_ : Section34Incident w.1 t.1),
        section34GraphResidualCell 𝒦 𝒦' t.1 ∩ section34GraphVertexCell 𝒦 𝒦' w := by
  classical
  let C := section34GraphVertexCell 𝒦 𝒦'
  let R : Section34SimplexIndex 𝒦 4 → Set M := fun t => section34GraphResidualCell 𝒦 𝒦' t.1
  let F : Section34VertexIndex 𝒦 𝒦' ⊕ Section34SimplexIndex 𝒦 4 → Set M := Sum.elim C R
  have hC := isPLCellOn_section34GraphVertexCell hsub hmap
    hK'.isCombinatorialManifoldWithBoundary
  have hF : ∀ i, IsClosed (F i) := by
    rintro (v | t)
    · exact (hC v).isCompact.isClosed
    · exact isClosed_closure
  have hcover : (⋃ i, F i) = U := by
    rw [iUnion_sum]
    exact (eq_iUnion_section34GraphVertexCell_union_residuals 𝒦 𝒦' hK).symm
  have hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (F i ∩ V).Nonempty}.Finite := by
    intro x hx
    obtain ⟨V, hV, hfV⟩ := locallyFinite_section34GraphVertexCell 𝒦 𝒦' x hx
    obtain ⟨W, hW, hfW⟩ := locallyFinite_section34GraphResidualCell 𝒦 𝒦' 4 x hx
    refine ⟨V ∩ W, Filter.inter_mem hV hW, ?_⟩
    apply ((hfV.image Sum.inl).union (hfW.image Sum.inr)).subset
    rintro (v | t) ⟨y, hy, hyV, hyW⟩
    · exact Or.inl ⟨v, ⟨y, hy, hyV⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨y, hy, hyW⟩, rfl⟩
  apply Subset.antisymm
  · intro x hx
    have hxf : x ∈ frontier (F (.inl w)) := (hC w).boundary_eq_frontier ▸ hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp
      (frontier_subset_iUnion_of_locallyFinite_closed_cover hU F hF hcover hlocal (.inl w) hxf)
    have hxC : x ∈ C w := (hC w).boundary_subset hx
    rcases i with v | t
    · have hwv : w ≠ v := fun heq => hi (congrArg Sum.inl heq.symm)
      obtain ⟨e, -, heq⟩ := exists_section34GraphSplitCell_of_vertex_inter_nonempty
        hsub hmap w v hwv ⟨x, hxC, hxi⟩
      have hxe : x ∈ section34GraphSplitCell 𝒦 𝒦' e := heq.symm ▸ ⟨hxC, hxi⟩
      have hwe := vertex_subset_edge_of_section34GraphVertexCell_inter_splitCell_nonempty
        hsub hmap w e ⟨x, hxC, hxe⟩
      exact Or.inl (mem_iUnion₂.mpr ⟨e, hwe, hxe⟩)
    · have hwt := (section34GraphVertexCell_inter_simplexBody_nonempty_iff
        hsub hmap w t.2.1).mp ⟨x, hxC, section34GraphResidualCell_subset_simplexBody t.2.1 hxi⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨t, hwt, hxi, hxC⟩)
  · refine union_subset (iUnion₂_subset fun e hwe => ?_)
      (iUnion₂_subset fun t _ => ?_)
    · exact section34GraphSplitCell_subset_vertex_boundary hsub hmap hK' w e hwe
    · exact section34GraphResidualCell_inter_vertex_subset_boundary
        hsub hmap hK'.isCombinatorialManifoldWithBoundary t.1 w

theorem section34GraphVertexBoundary_eq_iUnion_proper_faces
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (w : Section34VertexIndex 𝒦 𝒦') :
    section34GraphVertexBoundary 𝒦 𝒦' w =
      ⋃ m ∈ section34Face (section34GraphCutFamily 𝒦 𝒦') (.vertexBall w) \ {.vertexBall w},
        section34GraphCutFamily 𝒦 𝒦' m := by
  classical
  have hC := isPLCellOn_section34GraphVertexCell hsub hmap
    hK'.isCombinatorialManifoldWithBoundary w
  apply Subset.antisymm
  · intro x hx
    rw [section34GraphVertexBoundary_eq_iUnion_splits_union_patches hU hsub hmap hK hK'] at hx
    rcases hx with hx | hx
    · obtain ⟨e, hwe, hxe⟩ := mem_iUnion₂.mp hx
      have he := (section34GraphSplitCell_subset_vertex_boundary hsub hmap hK' w e hwe).trans
        hC.boundary_subset
      exact mem_iUnion₂.mpr ⟨.splitDisk e, ⟨he, by simp⟩, hxe⟩
    · obtain ⟨t, hwt, hxt⟩ := mem_iUnion₂.mp hx
      let p : Section34PatchIndex 𝒦 𝒦' := ⟨(t, w), hwt⟩
      exact mem_iUnion₂.mpr ⟨.patch p, ⟨inter_subset_right, by simp⟩, hxt⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubC : section34GraphCutFamily 𝒦 𝒦' l ⊆ section34GraphVertexCell 𝒦 𝒦' w := hl.1
    have hne : l ≠ .vertexBall w := hl.2
    have hR : ∀ t x, x ∈ section34GraphResidualCell 𝒦 𝒦' t →
        x ∈ section34GraphVertexCell 𝒦 𝒦' w → x ∈ section34GraphVertexBoundary 𝒦 𝒦' w :=
      fun t x hxR hxC => section34GraphResidualCell_inter_vertex_subset_boundary
        hsub hmap hK'.isCombinatorialManifoldWithBoundary t w ⟨hxR, hxC⟩
    cases l with
    | vertexBall z =>
        exact (hne (congrArg Section34Label.vertexBall
          ((section34GraphVertexCell_subset_iff z w).mp hsubC))).elim
    | splitDisk e =>
        obtain ⟨x, hx⟩ := (isPLCellOn_section34GraphSplitCell hK' e).nonempty
        have hwe := vertex_subset_edge_of_section34GraphVertexCell_inter_splitCell_nonempty
          hsub hmap w e ⟨x, hsubC hx, hx⟩
        exact section34GraphSplitCell_subset_vertex_boundary hsub hmap hK' w e hwe
    | tetraBall t => exact fun x hx => hR t.1 x hx (hsubC hx)
    | faceDisk s => exact fun x hx => hR s.1 x hx (hsubC hx)
    | patch p => exact fun x hx => hR p.1.1.1 x hx.1 (hsubC hx)
    | faceArc a => exact fun x hx => hR a.1.1.1 x hx.2 (hsubC hx)
    | edgeArc i => exact fun x hx => hR i.1.1.1 x hx.1 (hsubC hx)
    | markedPoint p => exact fun x hx => hR p.1.1.1 x hx.2 (hsubC hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphVertexBoundaryCover.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34RefinedResidualBalls.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem isPLBall_closure_sdiff_derivedNeighborhood_boundary_graph
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 3 K.space)
    (hL : L.faces ⊆ (boundaryComplex 3 K).faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) :
    IsPLBall 3 (closure (K.space \ (derivedNeighborhood K L).space)) := by
  classical
  have hLK := hL.trans (boundaryComplex_faces_subset 3 K)
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hLK).to_subtype
  let _ : Finite L.vertices := (SimplicialComplex.finite_vertices L).to_subtype
  let _ : Fintype L.vertices := Fintype.ofFinite _
  let _ : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  let C := fun v : L.vertices => graphDualCell K L v.1
  let _ : ∀ v : L.vertices, Finite (C v).faces :=
    fun v => (graphDualCell_faces_finite K L v.1).to_subtype
  have hC (v : L.vertices) : IsPLBall 3 (C v).space :=
    hK.isCombinatorialManifoldWithBoundary.isPLBall_graphDualCell K L hLK hcard v.2
  have hCK (v : L.vertices) : (C v).space ⊆ K.space :=
    (graphDualCell_space_subset K L v.1).trans (derivedNeighborhood_space_subset K L)
  have hB (v : L.vertices) : IsPLBall 2 ((C v).space ∩ (boundaryComplex 3 K).space) :=
    hK.isCombinatorialManifoldWithBoundary.isPLBall_graphDualCell_inter_boundary K L hL hcard v.2
  have hI (v w : L.vertices) (hvw : v ≠ w) :
      Disjoint (C v).space (C w).space ∨
        IsPLBall 2 ((C v).space ∩ (C w).space) ∧
          IsPLBall 1 ((C v).space ∩ (C w).space ∩ (boundaryComplex 3 K).space) := by
    have hvw' : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
    by_cases he : {v.1, w.1} ∈ L.faces
    · right
      rw [graphDualCell_space_inter K L hLK hcard hvw' he]
      refine ⟨hK.isCombinatorialManifoldWithBoundary.isPLBall_splittingDisk K
        (hLK he) (Finset.card_pair hvw') (by omega), ?_⟩
      rw [splittingDisk_space_inter_subcomplex K (boundaryComplex 3 K)
        (boundaryComplex_faces_subset 3 K) (hL he)]
      have hBd := (isCombinatorialManifold_boundaryComplex K
        hK.isCombinatorialManifoldWithBoundary).isCombinatorialManifoldWithBoundary
      exact hBd.isPLBall_splittingDisk _ (hL he) (Finset.card_pair hvw') (by omega)
    · exact Or.inl (disjoint_iff_inter_eq_empty.mpr
        (graphDualCell_space_inter_eq_empty K L hLK hcard v.2 w.2 hvw' he))
  have htriple (v w z : L.vertices) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
      (C v).space ∩ (C w).space ∩ (C z).space = ∅ := by
    have hvw' : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
    have hvz' : v.1 ≠ z.1 := fun h => hvz (Subtype.ext h)
    have hwz' : w.1 ≠ z.1 := fun h => hwz (Subtype.ext h)
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨hxv, hxw⟩, hxz⟩
    have hedge (y : L.vertices) (hvy : v.1 ≠ y.1) (hxy : x ∈ (C y).space) :
        {v.1, y.1} ∈ L.faces := by
      by_contra he
      have hx : x ∈ (C v).space ∩ (C y).space := ⟨hxv, hxy⟩
      rw [graphDualCell_space_inter_eq_empty K L hLK hcard v.2 y.2 hvy he] at hx
      exact hx
    have hew := hedge w hvw' hxw
    have hez := hedge z hvz' hxz
    have hne : ({v.1, w.1} : Finset E) ≠ {v.1, z.1} := by
      intro heq
      have hw : w.1 ∈ ({v.1, z.1} : Finset E) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w.1)
      rcases Finset.mem_insert.mp hw with hw | hw
      · exact hvw' hw.symm
      · exact hwz' (Finset.mem_singleton.mp hw)
    exact disjoint_left.mp (disjoint_splittingDisk_space K (hLK hew) (hLK hez) hne
      ((Finset.card_pair hvw').trans (Finset.card_pair hvz').symm))
      ((graphDualCell_space_inter K L hLK hcard hvw' hew).subset ⟨hxv, hxw⟩)
      ((graphDualCell_space_inter K L hLK hcard hvz' hez).subset ⟨hxv, hxz⟩)
  obtain ⟨R, -, hR, hRspace, -⟩ := exists_isPLBall_complement_of_finite_boundary_ball_family
    K hK C hC hCK hB hI htriple Finset.univ
  have hcover : (⋃ v : L.vertices, (C v).space) = (derivedNeighborhood K L).space := by
    change (⋃ v : L.vertices, (graphDualCell K L v.1).space) = _
    rw [iUnion_subtype]
    exact iUnion_graphDualCell_space K L hLK
  simpa only [Finset.mem_univ, iUnion_true, hcover, hRspace] using hR

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}

open Classical in
theorem isPLBall_closure_tetrahedron_sdiff_graph_derivedNeighborhood_of_subdivision
    {T T' : LocallyFinitePLPieceIn E 3 M U}
    (hsub : IsSubdivision T'.complex T.complex) (hmap : T'.map = T.map)
    (t : Section34SimplexIndex T 4) :
    IsPLBall 3 (closure (convexHull ℝ (t.1 : Set E) \
      (derivedNeighborhood T'.complex
        (restrict T'.complex (T'.map ⁻¹' graphSkeletonSpace T))).space)) := by
  classical
  let S₀ := simplexComplex t.1 (T.complex.indep t.2.1)
  let B₀ := simplexBoundary t.1 (T.complex.indep t.2.1)
  let S := restrict T'.complex (convexHull ℝ (t.1 : Set E))
  let L₀ := restrict T.complex (T.map ⁻¹' graphSkeletonSpace T)
  let L := restrict T'.complex (T'.map ⁻¹' graphSkeletonSpace T)
  let G := restrict L S.space
  have hS₀space : S₀.space = convexHull ℝ (t.1 : Set E) :=
    simplexComplex_space _ _ (T.complex.nonempty_of_mem_faces t.2.1)
  have hS₀K : S₀.faces ⊆ T.complex.faces :=
    fun _ ht => T.complex.down_closed t.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (t.1 : Set E) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 3 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (T.complex.indep t.2.1) t.2.2
  have hS : IsPLBall 3 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (T'.restrict_faces_finite_of_isCompact
    (t.1.finite_toSet.isCompact_convexHull ℝ)
      ((T.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 3 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 3 S₀ = B₀ from
        boundaryComplex_simplexComplex (T.complex.indep t.2.1) t.2.2]
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hGS : G.faces ⊆ S.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset T'.complex L S
      (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hf).2
  have hGB : G.faces ⊆ (boundaryComplex 3 S).faces := by
    intro f hf
    have hfS := hGS hf
    have hcen : f.centroid ℝ id ∈ convexHull ℝ (f : Set E) :=
      f.centroid_mem_convexHull (T'.complex.nonempty_of_mem_faces hfS.1)
    have hxL : f.centroid ℝ id ∈ L₀.space :=
      hcore.space_eq ▸ L.convexHull_subset_space hf.1 hcen
    obtain ⟨q, hq, hxq⟩ := L₀.mem_space_iff.mp hxL
    obtain ⟨hqK, hqcard⟩ := (mem_restrict_preimage_graphSkeletonSpace_iff T).mp hq
    have hxqt : f.centroid ℝ id ∈ convexHull ℝ ((q ∩ t.1 : Finset E) : Set E) := by
      rw [Finset.coe_inter, ← T.complex.convexHull_inter_convexHull hqK t.2.1]
      exact ⟨hxq, hfS.2 hcen⟩
    have hqne : (q ∩ t.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hxqt
      simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hxqt
    have hqB : q ∩ t.1 ∈ B₀.faces := by
      refine ⟨Finset.inter_subset_right, hqne, ?_⟩
      intro heq
      have hle := Finset.card_le_card (Finset.inter_subset_left : q ∩ t.1 ⊆ q)
      rw [heq, t.2.2] at hle
      omega
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 S) hfS
      (centroid_mem_openSimplex (T'.complex.nonempty_of_mem_faces hfS.1))
    rw [hSbd]
    exact B₀.convexHull_subset_space hqB hxqt
  have hGcard : ∀ f ∈ G.faces, f.card ≤ 2 := fun _ hf =>
    hcore.card_le (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff T).mp hq).2) hf.1
  have hres : closure (convexHull ℝ (t.1 : Set E) \ (derivedNeighborhood T'.complex L).space) =
      closure (S.space \ (derivedNeighborhood S G).space) := by
    congr 1
    rw [show G = restrict L S.space from rfl,
      derivedNeighborhood_restrict_core_eq T'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      ← derivedNeighborhood_space_inter_subcomplex T'.complex S L (restrict_faces_subset _ _),
      hSspace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hres]
  exact isPLBall_closure_sdiff_derivedNeighborhood_boundary_graph S G hS hGB hGcard

theorem exists_isPLCellOn_section34GraphResidualTetrahedron
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
    [T2Space M] {T T' : LocallyFinitePLPieceIn Ea 3 M U}
    (hsub : IsSubdivision T'.complex T.complex) (hmap : T'.map = T.map)
    (t : Section34SimplexIndex T 4) :
    ∃ B, IsPLCellOn 3 (section34GraphResidualCell T T' t.1) B := by
  classical
  let N := (derivedNeighborhood T'.complex
    (restrict T'.complex (T'.map ⁻¹' graphSkeletonSpace T))).space
  have hball := isPLBall_closure_tetrahedron_sdiff_graph_derivedNeighborhood_of_subdivision
    hsub hmap t
  have hcl : closure (convexHull ℝ (t.1 : Set Ea) \ N) ⊆ convexHull ℝ (t.1 : Set Ea) :=
    closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  obtain ⟨B, hB⟩ := T'.exists_isPLCellOn_image
    (hcl.trans ((T.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset))
    (by omega) hball
  rw [image_closure_sdiff_derivedNeighborhood_eq_section34GraphResidualCell hsub hmap t.2.1] at hB
  exact ⟨B, hB⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34RefinedResidualBalls.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphTetrahedronBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

omit [T2Space M] in
theorem section34GraphResidualCell_inter_vertex_subset_frontier
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifoldWithBoundary 3 𝒦'.complex)
    (t : Finset Ea) (w : Section34VertexIndex 𝒦 𝒦') :
    section34GraphResidualCell 𝒦 𝒦' t ∩ section34GraphVertexCell 𝒦 𝒦' w ⊆
      frontier (section34GraphResidualCell 𝒦 𝒦' t) := by
  have hC := isPLCellOn_section34GraphVertexCell hsub hmap hK' w
  have hc : IsClosed (section34GraphResidualCell 𝒦 𝒦' t) := isClosed_closure
  rw [hc.frontier_eq]
  rintro x ⟨hxR, hxC⟩
  refine ⟨hxR, fun hxi => ?_⟩
  obtain ⟨y, hyR, hyC⟩ := mem_closure_iff.mp (hC.subset_closure_interior hxC)
    _ isOpen_interior hxi
  exact section34GraphResidualCell_subset_compl_interior_vertex_union t
    (interior_subset hyR) (interior_mono (subset_iUnion (section34GraphVertexCell 𝒦 𝒦') w) hyC)

theorem section34TriangleBody_subset_frontier_tetrahedronBody
    (s : Section34SimplexIndex 𝒦 3) (t : Section34SimplexIndex 𝒦 4) (hst : s.1 ⊆ t.1) :
    simplexBody 𝒦 s.1 ⊆ frontier (simplexBody 𝒦 t.1) := by
  classical
  let S := simplexComplex t.1 (𝒦.complex.indep t.2.1)
  have hS : S.space = convexHull ℝ (t.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces t.2.1)
  have hball : IsPLBall 3 S.space := hS.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (𝒦.complex.indep t.2.1) t.2.2
  have hcell := 𝒦.isPLCellOn_image_boundaryComplex S (simplexComplex_faces_finite _ _)
    (hS.symm ▸ 𝒦.complex.convexHull_subset_space t.2.1) (by omega) hball
  have hface : s.1 ∈ (simplexBoundary t.1 (𝒦.complex.indep t.2.1)).faces := by
    refine ⟨hst, 𝒦.complex.nonempty_of_mem_faces s.2.1, ?_⟩
    intro heq
    have := congrArg Finset.card heq
    rw [s.2.2, t.2.2] at this
    omega
  rw [hS] at hcell
  change 𝒦.map '' convexHull ℝ (s.1 : Set Ea) ⊆
    frontier (𝒦.map '' convexHull ℝ (t.1 : Set Ea))
  rw [← hcell.boundary_eq_frontier]
  change 𝒦.map '' convexHull ℝ (s.1 : Set Ea) ⊆
    𝒦.map '' (boundaryComplex 3 (simplexComplex t.1 (𝒦.complex.indep t.2.1))).space
  rw [boundaryComplex_simplexComplex
    (𝒦.complex.indep t.2.1) t.2.2]
  exact image_mono ((simplexBoundary t.1 (𝒦.complex.indep t.2.1)).convexHull_subset_space hface)

theorem section34GraphResidualTriangle_subset_frontier_tetrahedron
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s : Section34SimplexIndex 𝒦 3) (t : Section34SimplexIndex 𝒦 4) (hst : s.1 ⊆ t.1) :
    section34GraphResidualCell 𝒦 𝒦' s.1 ⊆ frontier (section34GraphResidualCell 𝒦 𝒦' t.1) := by
  have hRt : section34GraphResidualCell 𝒦 𝒦' s.1 ⊆ section34GraphResidualCell 𝒦 𝒦' t.1 :=
    (section34GraphResidualCell_subset_iff hsub hmap s.2.1 t.2.1 (by omega)).mpr hst
  have hc : IsClosed (section34GraphResidualCell 𝒦 𝒦' t.1) := isClosed_closure
  rw [hc.frontier_eq]
  intro x hx
  refine ⟨hRt hx, fun hxi => ?_⟩
  have hxf := section34TriangleBody_subset_frontier_tetrahedronBody s t hst
    (section34GraphResidualCell_subset_simplexBody s.2.1 hx)
  exact hxf.2 (interior_mono (section34GraphResidualCell_subset_simplexBody t.2.1) hxi)

theorem section34GraphResidualTetrahedron_frontier_eq_iUnion_proper_faces
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (t : Section34SimplexIndex 𝒦 4) :
    frontier (section34GraphResidualCell 𝒦 𝒦' t.1) =
      ⋃ m ∈ section34Face (section34GraphCutFamily 𝒦 𝒦') (.tetraBall t) \ {.tetraBall t},
        section34GraphCutFamily 𝒦 𝒦' m := by
  classical
  let C := section34GraphVertexCell 𝒦 𝒦'
  let R : Section34SimplexIndex 𝒦 4 → Set M := fun u => section34GraphResidualCell 𝒦 𝒦' u.1
  let F : Section34VertexIndex 𝒦 𝒦' ⊕ Section34SimplexIndex 𝒦 4 → Set M := Sum.elim C R
  have hC := isPLCellOn_section34GraphVertexCell hsub hmap
    hK'.isCombinatorialManifoldWithBoundary
  have hF : ∀ i, IsClosed (F i) := by
    rintro (v | u)
    · exact (hC v).isCompact.isClosed
    · exact isClosed_closure
  have hcover : (⋃ i, F i) = U := by
    rw [iUnion_sum]
    exact (eq_iUnion_section34GraphVertexCell_union_residuals 𝒦 𝒦' hK).symm
  have hlocal : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {i | (F i ∩ V).Nonempty}.Finite := by
    intro x hx
    obtain ⟨V, hV, hfV⟩ := locallyFinite_section34GraphVertexCell 𝒦 𝒦' x hx
    obtain ⟨W, hW, hfW⟩ := locallyFinite_section34GraphResidualCell 𝒦 𝒦' 4 x hx
    refine ⟨V ∩ W, Filter.inter_mem hV hW, ?_⟩
    apply ((hfV.image Sum.inl).union (hfW.image Sum.inr)).subset
    rintro (v | u) ⟨y, hy, hyV, hyW⟩
    · exact Or.inl ⟨v, ⟨y, hy, hyV⟩, rfl⟩
    · exact Or.inr ⟨u, ⟨y, hy, hyW⟩, rfl⟩
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp
      (frontier_subset_iUnion_of_locallyFinite_closed_cover hU F hF hcover hlocal (.inr t) hx)
    have hxR : x ∈ R t := isClosed_closure.frontier_subset hx
    rcases i with w | u
    · have hwt := (section34GraphVertexCell_inter_simplexBody_nonempty_iff
        hsub hmap w t.2.1).mp
          ⟨x, hxi, section34GraphResidualCell_subset_simplexBody t.2.1 hxR⟩
      let p : Section34PatchIndex 𝒦 𝒦' := ⟨(t, w), hwt⟩
      exact mem_iUnion₂.mpr ⟨.patch p, ⟨inter_subset_left, by simp⟩, hxR, hxi⟩
    · have hut : u ≠ t := fun heq => hi (congrArg Sum.inr heq)
      have hxI : x ∈ section34GraphResidualCell 𝒦 𝒦' (u.1 ∩ t.1) :=
        (section34GraphResidualCell_inter hsub hmap u.2.1 t.2.1).subset ⟨hxi, hxR⟩
      have hne : (u.1 ∩ t.1).Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he] at hxI
        simp [section34GraphResidualCell, simplexBody] at hxI
      have hface := 𝒦.complex.down_closed u.2.1 Finset.inter_subset_left hne
      have hcard : (u.1 ∩ t.1).card = 3 := by
        have hlt : (u.1 ∩ t.1).card < 4 := by
          have hn : u.1 ∩ t.1 ≠ u.1 := by
            intro he
            have hut' : u.1 ⊆ t.1 := he ▸ Finset.inter_subset_right
            exact hut (Subtype.ext (Finset.eq_of_subset_of_card_le hut' (by rw [u.2.2, t.2.2])))
          have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, hn⟩)
          omega
        by_contra h3
        have hem := section34GraphResidualCell_eq_empty_of_card_le_two hsub hmap hface
          (by omega)
        rw [hem] at hxI
        exact hxI
      let s : Section34SimplexIndex 𝒦 3 := ⟨u.1 ∩ t.1, hface, hcard⟩
      have hsR := (section34GraphResidualCell_subset_iff hsub hmap s.2.1 t.2.1
        (by omega)).mpr Finset.inter_subset_right
      exact mem_iUnion₂.mpr ⟨.faceDisk s, ⟨hsR, by simp⟩, hxI⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubR : section34GraphCutFamily 𝒦 𝒦' l ⊆ section34GraphResidualCell 𝒦 𝒦' t.1 := hl.1
    have hV : ∀ w x, x ∈ section34GraphVertexCell 𝒦 𝒦' w →
        x ∈ section34GraphResidualCell 𝒦 𝒦' t.1 →
        x ∈ frontier (section34GraphResidualCell 𝒦 𝒦' t.1) := fun w x hxC hxR =>
      section34GraphResidualCell_inter_vertex_subset_frontier hsub hmap
        hK'.isCombinatorialManifoldWithBoundary t.1 w ⟨hxR, hxC⟩
    have hE : ∀ e x, x ∈ section34GraphSplitCell 𝒦 𝒦' e →
        x ∈ section34GraphResidualCell 𝒦 𝒦' t.1 →
        x ∈ frontier (section34GraphResidualCell 𝒦 𝒦' t.1) := by
      intro e x hxe hxR
      obtain ⟨w, z, -, -, heq⟩ := exists_section34GraphSplitCell_endpoints hsub hmap e
      exact hV w x (heq.subset hxe).1 hxR
    cases l with
    | vertexBall w => exact fun x hx => hV w x hx (hsubR hx)
    | tetraBall u =>
        exact (hl.2 (congrArg Section34Label.tetraBall
          ((section34GraphResidualTetrahedron_subset_iff hsub hmap u t).mp hsubR))).elim
    | splitDisk e => exact fun x hx => hE e x hx (hsubR hx)
    | faceDisk s =>
        exact section34GraphResidualTriangle_subset_frontier_tetrahedron hsub hmap s t
          ((section34GraphResidualCell_subset_iff hsub hmap s.2.1 t.2.1 (by omega)).mp hsubR)
    | patch p => exact fun x hx => hV p.1.2 x hx.2 (hsubR hx)
    | faceArc a => exact fun x hx => hV a.1.2 x hx.1 (hsubR hx)
    | edgeArc i => exact fun x hx => hE i.1.2 x hx.2 (hsubR hx)
    | markedPoint p => exact fun x hx => hE p.1.2 x hx.1 (hsubR hx)

theorem isPLCellOn_section34GraphResidualTetrahedron_proper_faces
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (t : Section34SimplexIndex 𝒦 4) :
    IsPLCellOn 3 (section34GraphResidualCell 𝒦 𝒦' t.1)
      (⋃ m ∈ section34Face (section34GraphCutFamily 𝒦 𝒦') (.tetraBall t) \ {.tetraBall t},
        section34GraphCutFamily 𝒦 𝒦' m) := by
  obtain ⟨B, hB⟩ := exists_isPLCellOn_section34GraphResidualTetrahedron hsub hmap t
  rwa [hB.boundary_eq_frontier,
    section34GraphResidualTetrahedron_frontier_eq_iUnion_proper_faces hU hsub hmap hK hK'] at hB

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphTetrahedronBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphSplitBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
open Classical in
theorem splittingDisk_inter_subcomplex_residual_eq_geometricLink
    (K S L : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : S.faces ⊆ K.faces) (hL : L.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ L.faces) (hmax : ∀ s ∈ L.faces, s.card ≤ e.card) :
    (splittingDisk K e (hL he)).space ∩ closure (S.space \ (derivedNeighborhood K L).space) =
      (SimplicialComplex.geometricLink (barycentricSubdivision (dualCell K e (hL he)))
        {e.centroid ℝ id}).space ∩ S.space := by
  classical
  let X := barycentricSubdivision (dualCell K e (hL he))
  let c := e.centroid ℝ id
  have hlink : ∀ q, q ∈ (SimplicialComplex.geometricLink X {c}).faces ↔
      q ∈ (splittingDisk K e (hL he)).faces ∧ c ∉ q := by
    intro q
    rw [SimplicialComplex.mem_geometricLink_singleton]
    constructor
    · rintro ⟨hqne, hcq, hq⟩
      exact ⟨⟨X.down_closed hq (Finset.subset_insert c q) hqne, hq⟩, hcq⟩
    · rintro ⟨hq, hcq⟩
      exact ⟨X.nonempty_of_mem_faces hq.1, hcq, hq.2⟩
  have hlocal : S.space \ (derivedNeighborhood K L).space =
      S.space \ (derivedNeighborhood S L).space := by
    rw [← derivedNeighborhood_space_inter_subcomplex K S L hS]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hlocal, closure_space_sdiff_derivedNeighborhood_space hS hL]
  apply Subset.antisymm
  · rintro x ⟨hxD, hxR⟩
    obtain ⟨u, ⟨hu, huL⟩, hxu⟩ := mem_iUnion₂.mp hxR
    obtain ⟨q, hq, hxq⟩ := exists_face_mem_openSimplex (splittingDisk K e (hL he)) hxD
    have hxS : x ∈ S.space := derivedNeighborhoodCell_space_subset S u hxu
    have hxuK : x ∈ (derivedNeighborhoodCell K u).space :=
      ((derivedNeighborhoodCell_inter_subcomplex K S hS hu).symm.subset hxu).1
    have hqK := splittingDisk_faces_subset K (hL he) hq
    have hqu := mem_faces_of_mem_openSimplex_of_mem_space
      (derivedNeighborhoodCell_faces_subset K u) hqK hxq hxuK
    refine ⟨?_, hxS⟩
    apply (SimplicialComplex.geometricLink X {c}).convexHull_subset_space
      ((hlink q).mpr ⟨hq, ?_⟩) (openSimplex_subset_convexHull q hxq)
    intro hcq
    obtain ⟨D, hD, hDne, rfl⟩ := hqK
    have huc := (mem_derivedNeighborhoodCell_faces_iff_of_flag (hS hu) hD hDne).mp hqu
    obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp hcq
    have hde : d = {c} := injOn_faces_of_mem_openSimplex _
      (centroid_mem_openSimplex_of_mem_faces _) (hD.mem_faces hd)
      (singleton_centroid_mem_barycentricSubdivision K (hL he))
      (by simpa only [Finset.centroid_singleton, id_eq, c] using hdc)
    have huc' : u.centroid ℝ id = e.centroid ℝ id := by
      simpa only [hde, Finset.mem_singleton, c] using huc d hd
    exact huL ((injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) (hS hu) (hL he) huc').symm ▸ he)
  · rintro x ⟨hx, hxS⟩
    obtain ⟨q, hq, hxq⟩ := (SimplicialComplex.geometricLink X {c}).mem_space_iff.mp hx
    obtain ⟨hqD, hcq⟩ := (hlink q).mp hq
    refine ⟨(splittingDisk K e (hL he)).convexHull_subset_space hqD hxq, ?_⟩
    obtain ⟨D, hD, hDne, rfl⟩ := splittingDisk_faces_subset K (hL he) hqD
    obtain ⟨hdual, hcenter⟩ := (mem_splittingDisk_faces_iff_of_flag (hL he) hD hDne).mp hqD
    obtain ⟨d, hd, hbot⟩ := hD.exists_bot hDne
    have hcd : c ∈ d := hcenter d hd
    have hdne : d ≠ {c} := by
      intro hde
      apply hcq
      exact Finset.mem_image.mpr ⟨d, hd, by simp only [hde, Finset.centroid_singleton, id_eq]⟩
    obtain ⟨y, hyd, hyc⟩ : ∃ y ∈ d, y ≠ c := by
      by_contra h
      push Not at h
      exact hdne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hcd, h⟩)
    obtain ⟨F, hF, hFne, heF, hdF⟩ := (mem_dualCell_faces_iff K (hL he)).mp (hdual d hd)
    obtain ⟨u, huF, huy⟩ := Finset.mem_image.mp (hdF ▸ hyd)
    have hu : u ∈ K.faces := hF.mem_faces huF
    have heu : e ⊆ u := heF u huF
    have hue : u ≠ e := by
      intro hue
      exact hyc (huy.symm.trans (congrArg (fun z : Finset E => z.centroid ℝ id) hue))
    have huL : u ∉ L.faces := by
      intro huL
      exact hue (Finset.eq_of_subset_of_card_le heu (hmax u huL)).symm
    have huc : ∀ f ∈ D, u.centroid ℝ id ∈ f := by
      intro f hf
      exact hbot f hf (huy.symm ▸ hyd)
    have hxu : x ∈ (derivedNeighborhoodCell K u).space :=
      (derivedNeighborhoodCell K u).convexHull_subset_space
        ((mem_derivedNeighborhoodCell_faces_iff_of_flag hu hD hDne).mpr huc) hxq
    have huS := mem_faces_of_derivedNeighborhoodCell_inter_subcomplex_nonempty K S hS hu
      ⟨x, hxu, hxS⟩
    exact mem_iUnion₂.mpr ⟨u, ⟨huS, huL⟩,
      (derivedNeighborhoodCell_inter_subcomplex K S hS huS).subset ⟨hxu, hxS⟩⟩

open Classical in
theorem LocallyFinitePLPieceIn.boundaryComplex_splittingDisk_eq_geometricLink
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (T : LocallyFinitePLPieceIn E 3 M U)
    (hK : IsCombinatorialManifold 3 T.complex)
    (e : {s : Finset E // s ∈ T.complex.faces ∧ s.card = 2}) :
    boundaryComplex 2 (splittingDisk T.complex e.1 e.2.1) =
      SimplicialComplex.geometricLink (barycentricSubdivision (dualCell T.complex e.1 e.2.1))
        {e.1.centroid ℝ id} := by
  classical
  let _ : Finite (dualCell T.complex e.1 e.2.1).faces :=
    (T.dualCell_faces_finite e.2.1).to_subtype
  have hupper : (upperLink T.complex e.1).faces.Finite := by
    rw [← geometricLink_dualCell T.complex e.2.1]
    exact (T.dualCell_faces_finite e.2.1).subset (SimplicialComplex.geometricLink_le _ _)
  let _ : Finite (upperLink T.complex e.1).faces := hupper.to_subtype
  obtain ⟨f, hf⟩ := exists_isPLHomeomorphOn_upperLink_of_faces_finite T.complex e.2.1 hupper
  have hupperSphere : IsPLSphere 1 (upperLink T.complex e.1).space :=
    (T.isPLSphere_geometricLink hK e.2.1 (k := 1) e.2.2 (by omega)).of_isPLHomeomorphOn hf.symm
  let X := barycentricSubdivision (dualCell T.complex e.1 e.2.1)
  let c := e.1.centroid ℝ id
  have hc : {c} ∈ X.faces :=
    (barycentricSubdivision_isSubdivision _).singleton_mem
      (singleton_centroid_mem_dualCell T.complex e.2.1)
  have hball : IsPLBall 2 X.space := by
    rw [show X.space = (dualCell T.complex e.1 e.2.1).space from
      (barycentricSubdivision_isSubdivision _).space_eq]
    exact (isConeBase_upperLink T.complex e.2.1).isPLBall_of_isPLSphere hupperSphere
  have hlink : IsPLSphere 1 (SimplicialComplex.geometricLink X {c}).space := by
    rw [isPLSphere_geometricLink_iff_of_isSubdivision (barycentricSubdivision_isSubdivision _)
      (singleton_centroid_mem_dualCell T.complex e.2.1), geometricLink_dualCell]
    exact hupperSphere
  ext q
  change q ∈ (boundaryComplex (1 + 1) (starComplex X c)).faces ↔
    q ∈ (SimplicialComplex.geometricLink X {c}).faces
  rw [hball.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_starComplex_faces_iff
    hc hlink, SimplicialComplex.mem_geometricLink_singleton]
  exact ⟨fun h => ⟨X.nonempty_of_mem_faces h.1.1, h.2, h.1.2⟩,
    fun h => ⟨⟨X.down_closed h.2.2 (Finset.subset_insert c q) h.1, h.2.2⟩, h.2.1⟩⟩

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem section34GraphSplitCell_inter_residual_eq_boundary_inter_simplexBody
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (e : Section34EdgeIndex 𝒦 𝒦')
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) :
    section34GraphSplitCell 𝒦 𝒦' e ∩ section34GraphResidualCell 𝒦 𝒦' t =
      section34GraphSplitBoundary 𝒦 𝒦' e ∩ simplexBody 𝒦 t := by
  classical
  let S := restrict 𝒦'.complex (convexHull ℝ (t : Set Ea))
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  have hSspace : S.space = convexHull ℝ (t : Set Ea) :=
    restrict_space_of_eq_biUnion 𝒦'.complex _ (hsub.convexHull_eq_biUnion ht)
  have hS : S.faces ⊆ 𝒦'.complex.faces := restrict_faces_subset _ _
  have hL : L.faces ⊆ 𝒦'.complex.faces := restrict_faces_subset _ _
  have he : e.1 ∈ L.faces := ⟨e.2.1, fun x hx => e.2.2.2 (mem_image_of_mem _ hx)⟩
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hmax : ∀ s ∈ L.faces, s.card ≤ e.1.card := by
    intro s hs
    rw [e.2.2.1]
    exact hcore.card_le
      (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq).2) hs
  let _ : Finite S.faces := (𝒦'.restrict_faces_finite_of_isCompact
    (t.finite_toSet.isCompact_convexHull ℝ)
      ((𝒦.complex.convexHull_subset_space ht).trans hsub.space_eq.symm.subset)).to_subtype
  have hraw := splittingDisk_inter_subcomplex_residual_eq_geometricLink
    𝒦'.complex S L hS hL he hmax
  rw [← 𝒦'.boundaryComplex_splittingDisk_eq_geometricLink hK'
    ⟨e.1, e.2.1, e.2.2.1⟩, hSspace] at hraw
  have hbody : convexHull ℝ (t : Set Ea) ⊆ 𝒦'.complex.space :=
    (𝒦.complex.convexHull_subset_space ht).trans hsub.space_eq.symm.subset
  have hcl : closure (convexHull ℝ (t : Set Ea) \ (derivedNeighborhood 𝒦'.complex L).space) ⊆
      𝒦'.complex.space :=
    (closure_minimal sdiff_subset (t.finite_toSet.isCompact_convexHull ℝ).isClosed).trans hbody
  have hD := splittingDisk_space_subset 𝒦'.complex e.2.1
  have hB := (space_mono_of_faces_subset
    (boundaryComplex_faces_subset 2 (splittingDisk 𝒦'.complex e.1 e.2.1))).trans hD
  change (𝒦'.map '' (splittingDisk 𝒦'.complex e.1 e.2.1).space) ∩ _ =
    (𝒦'.map '' (boundaryComplex 2 (splittingDisk 𝒦'.complex e.1 e.2.1)).space) ∩ _
  rw [← image_closure_sdiff_derivedNeighborhood_eq_section34GraphResidualCell hsub hmap ht,
    show simplexBody 𝒦 t = 𝒦'.map '' convexHull ℝ (t : Set Ea) by rw [hmap]; rfl,
    ← 𝒦'.bijOn.injOn.image_inter hD hcl, ← 𝒦'.bijOn.injOn.image_inter hB hbody, hraw]

theorem section34GraphSplitBoundary_eq_iUnion_edgeArcs
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (e : Section34EdgeIndex 𝒦 𝒦') :
    section34GraphSplitBoundary 𝒦 𝒦' e =
      ⋃ t : Section34SimplexIndex 𝒦 4, ⋃ (_ : Section34Incident e.1 t.1),
        section34GraphResidualCell 𝒦 𝒦' t.1 ∩ section34GraphSplitCell 𝒦 𝒦' e := by
  apply Subset.antisymm
  · intro x hx
    have hxE := (isPLCellOn_section34GraphSplitCell hK' e).boundary_subset hx
    obtain ⟨z, hz, hzx⟩ := hxE
    have hzK := hsub.space_eq ▸ splittingDisk_space_subset 𝒦'.complex e.2.1 hz
    obtain ⟨s, hs, hzs⟩ := 𝒦.complex.mem_space_iff.mp hzK
    obtain ⟨t, ht, hst, hcard⟩ := 𝒦.exists_face_superset_card_eq hK hs
    let ti : Section34SimplexIndex 𝒦 4 := ⟨t, ht, hcard⟩
    have hxt : x ∈ simplexBody 𝒦 t :=
      ⟨z, convexHull_mono (Finset.coe_subset.mpr hst) hzs, hmap ▸ hzx⟩
    have hxE' : x ∈ section34GraphSplitCell 𝒦 𝒦' e := ⟨z, hz, hzx⟩
    have het := (section34GraphSplitCell_inter_simplexBody_nonempty_iff
      hsub hmap e ht).mp ⟨x, hxE', hxt⟩
    have hxR := ((section34GraphSplitCell_inter_residual_eq_boundary_inter_simplexBody
      hsub hmap hK' e ht).symm.subset ⟨hx, hxt⟩).2
    exact mem_iUnion₂.mpr ⟨ti, het, hxR, hxE'⟩
  · refine iUnion₂_subset fun t _ => ?_
    intro x hx
    exact ((section34GraphSplitCell_inter_residual_eq_boundary_inter_simplexBody
      hsub hmap hK' e t.2.1).subset ⟨hx.2, hx.1⟩).1

theorem section34GraphSplitBoundary_eq_iUnion_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (e : Section34EdgeIndex 𝒦 𝒦') :
    section34GraphSplitBoundary 𝒦 𝒦' e =
      ⋃ m ∈ section34Face (section34GraphCutFamily 𝒦 𝒦') (.splitDisk e) \ {.splitDisk e},
        section34GraphCutFamily 𝒦 𝒦' m := by
  classical
  have hE := isPLCellOn_section34GraphSplitCell hK' e
  apply Subset.antisymm
  · intro x hx
    rw [section34GraphSplitBoundary_eq_iUnion_edgeArcs hsub hmap hK hK'] at hx
    obtain ⟨t, het, hxt⟩ := mem_iUnion₂.mp hx
    let i : Section34EdgeArcIndex 𝒦 𝒦' := ⟨(t, e), het⟩
    exact mem_iUnion₂.mpr ⟨.edgeArc i, ⟨inter_subset_right, by simp⟩, hxt⟩
  · refine iUnion₂_subset fun l hl => ?_
    have hsubE : section34GraphCutFamily 𝒦 𝒦' l ⊆ section34GraphSplitCell 𝒦 𝒦' e := hl.1
    have hR : ∀ t, t ∈ 𝒦.complex.faces → ∀ x,
        x ∈ section34GraphResidualCell 𝒦 𝒦' t → x ∈ section34GraphSplitCell 𝒦 𝒦' e →
        x ∈ section34GraphSplitBoundary 𝒦 𝒦' e := fun t ht x hxR hxE =>
      ((section34GraphSplitCell_inter_residual_eq_boundary_inter_simplexBody
        hsub hmap hK' e ht).subset ⟨hxE, hxR⟩).1
    cases l with
    | vertexBall w =>
        exact ((isPLCellOn_section34GraphVertexCell hsub hmap
          hK'.isCombinatorialManifoldWithBoundary w).not_subset_of_lower_dimension
            hE (by omega) hsubE).elim
    | tetraBall t =>
        obtain ⟨B, hB⟩ := exists_isPLCellOn_section34GraphResidualTetrahedron hsub hmap t
        exact (hB.not_subset_of_lower_dimension hE (by omega) hsubE).elim
    | splitDisk d =>
        exact (hl.2 (congrArg Section34Label.splitDisk
          ((section34GraphSplitCell_subset_iff d e).mp hsubE))).elim
    | faceDisk s => exact fun x hx => hR s.1 s.2.1 x hx (hsubE hx)
    | patch p => exact fun x hx => hR p.1.1.1 p.1.1.2.1 x hx.1 (hsubE hx)
    | faceArc a => exact fun x hx => hR a.1.1.1 a.1.1.2.1 x hx.2 (hsubE hx)
    | edgeArc i => exact fun x hx => hR i.1.1.1 i.1.1.2.1 x hx.1 (hsubE hx)
    | markedPoint p => exact fun x hx => hR p.1.1.1 p.1.1.2.1 x hx.2 (hsubE hx)

theorem isPLCellOn_section34GraphSplitCell_proper_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦.complex)
    (hK' : IsCombinatorialManifold 3 𝒦'.complex) (e : Section34EdgeIndex 𝒦 𝒦') :
    IsPLCellOn 2 (section34GraphSplitCell 𝒦 𝒦' e)
      (⋃ m ∈ section34Face (section34GraphCutFamily 𝒦 𝒦') (.splitDisk e) \ {.splitDisk e},
        section34GraphCutFamily 𝒦 𝒦' m) := by
  rw [← section34GraphSplitBoundary_eq_iUnion_proper_faces hsub hmap hK hK']
  exact isPLCellOn_section34GraphSplitCell hK' e

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34GraphSplitBoundary.lean ======
