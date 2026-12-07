-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34ConnectedCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeCommonChart.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexIncidentEdge.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34VertexInteriorOverlap
import Submission.DG.Topology.PiecewiseLinear.Section34VertexBallStar
import Submission.DG.Topology.PiecewiseLinear.LocallyFiniteManifoldCofaces
import Submission.DG.Topology.PiecewiseLinear.Section34IncidentEdges

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ConnectedCarriers.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q Dv DvBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ :
    Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_image_vertexBall_subset_Q
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (w : Section34VertexIndex 𝒦 𝒦') :
    h '' src (.vertexBall w) ⊆ Q w := by
  obtain ⟨-, -, hsubs, -, -, -, hCcQ, -⟩ := hprep
  exact (image_mono (hsubs w).1).trans ((hCcQ w).trans interior_subset)

theorem section34_vertex_carrier_connected
    (hU : IsOpen U) (hh : Topology.IsEmbedding (U.domRestrict h))
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends
      Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hsep : ∀ w w', w ≠ w' →
      Disjoint (h '' simplexBody 𝒦' w.1) (G w' '' Cp w'))
    (hDvsub : ∀ w, Dv w ⊆ G w '' Cp w)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦))
    (w : Section34VertexIndex 𝒦 𝒦') :
    IsConnected (h '' src (.vertexBall w) ∪ Dv w) ∧
      h '' src (.vertexBall w) ∪ Dv w ⊆ Q w := by
  obtain ⟨-, -, -, hcell, -, -, -, -, hcover, -⟩ := id hframe
  have hsrcU : src (.vertexBall w) ⊆ U :=
    (subset_iUnion src (.vertexBall w)).trans hcover.subset
  have hcont : ContinuousOn h (src (.vertexBall w)) :=
    (continuousOn_iff_continuous_domRestrict.mpr hh.continuous).mono hsrcU
  have hsrcConn : IsConnected (h '' src (.vertexBall w)) :=
    (hcell (.vertexBall w)).isConnected.image h hcont
  have hDvConn : IsConnected (Dv w) := (hDv w).isConnected
  obtain ⟨y, hy₁, hy₂⟩ :=
    section34_source_target_vertex_interiors_meet hU hh hframe hsep hDvsub
      hDv hDvQ hQlf hDnbhd w
  have hinter : (h '' src (.vertexBall w) ∩ Dv w).Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hy₁
    exact ⟨h x, ⟨x, interior_subset hx, rfl⟩, interior_subset hy₂⟩
  exact ⟨hsrcConn.union hinter hDvConn,
    union_subset (section34_image_vertexBall_subset_Q hprep w) (hDvQ w)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ConnectedCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeCommonChart.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

open Classical in
theorem exists_section34Edge_triangle
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ s : Section34SimplexIndex 𝒦 3, Section34Incident e.1 s.1 := by
  classical
  have hman := hframe.1
  have hsub := hframe.2.1
  have hmap := hframe.2.2.1
  let x : Ea := e.1.centroid ℝ id
  have hxopen : x ∈ openSimplex e.1 :=
    centroid_mem_openSimplex (𝒦'.complex.nonempty_of_mem_faces e.2.1)
  have hxHull : x ∈ convexHull ℝ (e.1 : Set Ea) :=
    openSimplex_subset_convexHull e.1 hxopen
  have hxK' : x ∈ 𝒦'.complex.space := 𝒦'.complex.convexHull_subset_space e.2.1 hxHull
  have hxK : x ∈ 𝒦.complex.space := hsub.1 ▸ hxK'
  have hxGraph : 𝒦.map x ∈ graphSkeletonSpace 𝒦 := by
    rw [← hmap]
    exact e.2.2.2 ⟨x, hxHull, rfl⟩
  change 𝒦.map x ∈ ⋃ q ∈ {q : Finset Ea | q ∈ 𝒦.complex.faces ∧ q.card ≤ 2},
    simplexBody 𝒦 q at hxGraph
  obtain ⟨q, ⟨hq, hqcard⟩, y, hy, hyx⟩ := mem_iUnion₂.mp hxGraph
  have hyx' : y = x :=
    𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space hq hy) hxK hyx
  subst y
  have heq : convexHull ℝ (e.1 : Set Ea) ⊆ convexHull ℝ (q : Set Ea) :=
    hsub.convexHull_subset_of_mem_openSimplex hq e.2.1 hxopen hy
  obtain ⟨t, ht, hqt, htcard⟩ := 𝒦.exists_tetrahedron_superset hman hq
  obtain ⟨s, hqs, hst, hscard⟩ :=
    Finset.exists_subsuperset_card_eq hqt (by omega) (by omega : 3 ≤ t.card)
  have hs : s ∈ 𝒦.complex.faces :=
    𝒦.complex.down_closed ht hst (Finset.Nonempty.mono hqs (𝒦.complex.nonempty_of_mem_faces hq))
  refine ⟨⟨s, hs, hscard⟩, ?_⟩
  exact (subset_convexHull ℝ (e.1 : Set Ea)).trans
    (heq.trans (convexHull_mono (Finset.coe_subset.mpr hqs)))

open Classical in
theorem exists_section34Edge_common_chart
    {h : M₁ → M₂} {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
    {ct : Section34SimplexIndex 𝒦 3 →
      OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
    {Sd : Section34SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}
    {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
    {ends : Section34EdgeIndex 𝒦 𝒦' →
      Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (htor : Section34OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ s : Section34SimplexIndex 𝒦 3,
      Section34Incident e.1 s.1 ∧
      Section34Incident (ends e).1.1 s.1 ∧
      Section34Incident (ends e).2.1 s.1 ∧
      ct s ∈ (plGroupoid 3).maximalAtlas M₂ ∧
      Q (ends e).1 ∪ Q (ends e).2 ⊆ (ct s).source := by
  obtain ⟨s, hse⟩ := exists_section34Edge_triangle hframe e
  have hs₁ : Section34Incident (ends e).1.1 s.1 := by
    change ((ends e).1.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
    have hsub : ((ends e).1.1 : Set Ea) ⊆ (e.1 : Set Ea) := by
      rw [hends e]
      exact subset_union_left
    exact hsub.trans hse
  have hs₂ : Section34Incident (ends e).2.1 s.1 := by
    change ((ends e).2.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
    have hsub : ((ends e).2.1 : Set Ea) ⊆ (e.1 : Set Ea) := by
      rw [hends e]
      exact subset_union_right
    exact hsub.trans hse
  obtain ⟨hct, hsource⟩ := htor.1 s
  refine ⟨s, hse, hs₁, hs₂, hct, ?_⟩
  intro y hy
  rcases hy with hy | hy
  · exact hsource (mem_iUnion₂.mpr ⟨(ends e).1, hs₁, hy⟩)
  · exact hsource (mem_iUnion₂.mpr ⟨(ends e).2, hs₂, hy⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34EdgeCommonChart.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexIncidentEdge.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  [FiniteDimensional ℝ Ea] {M₁ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}

open Classical in
theorem exists_section34Vertex_triangle
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (w : Section34VertexIndex 𝒦 𝒦') :
    ∃ s : Section34SimplexIndex 𝒦 3, Section34Incident w.1 s.1 := by
  classical
  have hman := hframe.1
  have hsub := hframe.2.1
  have hmap := hframe.2.2.1
  let x : Ea := w.1.centroid ℝ id
  have hxopen : x ∈ openSimplex w.1 :=
    centroid_mem_openSimplex (𝒦'.complex.nonempty_of_mem_faces w.2.1)
  have hxHull : x ∈ convexHull ℝ (w.1 : Set Ea) :=
    openSimplex_subset_convexHull w.1 hxopen
  have hxK' : x ∈ 𝒦'.complex.space := 𝒦'.complex.convexHull_subset_space w.2.1 hxHull
  have hxK : x ∈ 𝒦.complex.space := hsub.1 ▸ hxK'
  have hxGraph : 𝒦.map x ∈ graphSkeletonSpace 𝒦 := by
    rw [← hmap]
    exact w.2.2.2 ⟨x, hxHull, rfl⟩
  change 𝒦.map x ∈ ⋃ q ∈ {q : Finset Ea | q ∈ 𝒦.complex.faces ∧ q.card ≤ 2},
    simplexBody 𝒦 q at hxGraph
  obtain ⟨q, ⟨hq, hqcard⟩, y, hy, hyx⟩ := mem_iUnion₂.mp hxGraph
  have hyx' : y = x :=
    𝒦.bijOn.injOn (𝒦.complex.convexHull_subset_space hq hy) hxK hyx
  subst y
  have heq : convexHull ℝ (w.1 : Set Ea) ⊆ convexHull ℝ (q : Set Ea) :=
    hsub.convexHull_subset_of_mem_openSimplex hq w.2.1 hxopen hy
  obtain ⟨t, ht, hqt, htcard⟩ := 𝒦.exists_tetrahedron_superset hman hq
  obtain ⟨s, hqs, hst, hscard⟩ :=
    Finset.exists_subsuperset_card_eq hqt (by omega) (by omega : 3 ≤ t.card)
  have hs : s ∈ 𝒦.complex.faces :=
    𝒦.complex.down_closed ht hst (Finset.Nonempty.mono hqs (𝒦.complex.nonempty_of_mem_faces hq))
  refine ⟨⟨s, hs, hscard⟩, ?_⟩
  exact (subset_convexHull ℝ (w.1 : Set Ea)).trans
    (heq.trans (convexHull_mono (Finset.coe_subset.mpr hqs)))

open Classical in
theorem exists_section34Vertex_incident_edge
    (hframe : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hends : ∀ e, (e.1 : Set Ea) =
      ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (w : Section34VertexIndex 𝒦 𝒦') :
    ∃ e : Section34EdgeIndex 𝒦 𝒦',
      w = (ends e).1 ∨ w = (ends e).2 := by
  obtain ⟨s, hs⟩ := exists_section34Vertex_triangle hframe w
  obtain ⟨e, -, -, -, -, hwe, -, -⟩ :=
    exists_section34EdgeIndex_pair_of_incident hframe.2.1 hframe.2.2.1 s w hs
  exact ⟨e, eq_or_eq_of_section34VertexIndex_subset e (hends e) hwe⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34VertexIncidentEdge.lean ======
