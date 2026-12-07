-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CellFaceOrderOfInteriors.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactLinkCondition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSource.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSplitBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualPatchBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterCarrier.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualOuterBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundedLabelUnion.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFlagBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualCellRecognition.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFlags.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualCutFrame.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CellFaceRecognition
import Submission.DG.Topology.PiecewiseLinear.LinkGraphConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34CompactVocabulary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactCellSeparation
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualCells
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualIncidence
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualVertexBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualSubcomplex
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualInteriorSeparation
import Submission.DG.Topology.PiecewiseLinear.DerivedNeighborhoodResidualRestriction
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualSplitSeparation
import Submission.DG.Topology.PiecewiseLinear.PLCellOnEndpoints
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualArcBoundary
import Submission.DG.Topology.PiecewiseLinear.PLCellOnIntrinsicInterior
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualBoundary
import Submission.DG.Topology.PiecewiseLinear.Section34CompactDualTraces
import Submission.DG.Topology.PiecewiseLinear.Section34CompactPatchRecognition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CellFaceOrderOfInteriors.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Λ X : Type*} {step : Λ → Λ → Prop} {dim : Λ → ℕ} {tc tcBd : Λ → Set X}

theorem subset_iff_reflTransGen_of_disjoint_interiors
    (hdim : ∀ m l, step m l → dim m < dim l)
    (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m)
    (hsub : ∀ l, tcBd l ⊆ tc l)
    (hne : ∀ l, (tc l \ tcBd l).Nonempty)
    (hmeet : ∀ k k', k ≠ k' → tc k ∩ tc k' ⊆ tcBd k ∪ tcBd k') {m l : Λ} :
    tc m ⊆ tc l ↔ Relation.ReflTransGen step m l := by
  constructor
  · intro hml
    obtain ⟨y, hym, hynm⟩ := hne m
    obtain ⟨k, hkl, hyk, hynk⟩ :=
      exists_reflTransGen_mem_sdiff_boundary hdim hbd l (hml hym)
    have hkm : k = m := by
      by_contra hkm
      rcases hmeet k m hkm ⟨hyk, hym⟩ with h | h
      · exact hynk h
      · exact hynm h
    exact hkm ▸ hkl
  · exact subset_of_reflTransGen_of_step hstep hsub

theorem boundary_inter_and_strict_of_disjoint_interiors
    (hdim : ∀ m l, step m l → dim m < dim l)
    (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m)
    (hsub : ∀ l, tcBd l ⊆ tc l)
    (hne : ∀ l, (tc l \ tcBd l).Nonempty)
    (hmeet : ∀ k k', k ≠ k' → tc k ∩ tc k' ⊆ tcBd k ∪ tcBd k') :
    (∀ l, tcBd l = ⋃ m ∈ {m | tc m ⊆ tc l} \ {l}, tc m) ∧
      (∀ l m, tc l ∩ tc m = ⋃ k ∈ {k | tc k ⊆ tc l} ∩ {k | tc k ⊆ tc m}, tc k) ∧
      ∀ l m, tc m ⊆ tc l → m = l ∨ dim m < dim l := by
  have hF : ∀ l m, m ∈ {m | tc m ⊆ tc l} ↔ Relation.ReflTransGen step m l :=
    fun _ _ => subset_iff_reflTransGen_of_disjoint_interiors hdim hstep hbd hsub hne hmeet
  obtain ⟨hb, hi⟩ := boundary_eq_and_inter_eq_of_step hF hdim hstep hbd hsub hmeet
  exact ⟨hb, hi, fun l m hml =>
    eq_or_dim_lt_of_reflTransGen hdim ((hF l m).mp hml)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CellFaceOrderOfInteriors.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactLinkCondition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCombinatorialManifoldWithBoundary.mem_connectedComponentIn_sdiff_openEdge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L) (hconn : IsConnected L.space)
    {e : Finset E} (he : e ∈ L.faces) (hcard : e.card = 2) {a b : E}
    (ha : {a} ∈ L.faces) (hb : {b} ∈ L.faces) :
    b ∈ connectedComponentIn (L.space \ (convexHull ℝ (e : Set E) \ (e : Set E))) a := by
  classical
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  set S := L.space \ (convexHull ℝ (({x, y} : Finset E) : Set E) \ (({x, y} : Finset E) : Set E))
  have hxv : x ∈ L.vertices :=
    L.down_closed he (Finset.singleton_subset_iff.mpr (by simp)) (Finset.singleton_nonempty x)
  have hyv : y ∈ L.vertices :=
    L.down_closed he (Finset.singleton_subset_iff.mpr (by simp)) (Finset.singleton_nonempty y)
  let u : L.vertices := ⟨x, hxv⟩
  let v : L.vertices := ⟨y, hyv⟩
  have huv : (SimplicialComplex.edgeGraph L).Adj u v := by
    refine ⟨fun h => hxy (congrArg Subtype.val h), ?_⟩
    convert he using 2
  have hG := edgeGraph_connected_delete_edge_of_isCombinatorialManifoldWithBoundary L hL hconn huv
  have hvertex : ∀ w : L.vertices, (w : E) ∈ S := by
    intro w
    have hw₁ : ({(w : E)} : Finset E) ∈ L.faces := w.2
    refine ⟨L.convexHull_subset_space hw₁ (subset_convexHull ℝ _ (by simp)), fun hw => hw.2 ?_⟩
    have hmem : (w : E) ∈ convexHull ℝ (({(w : E)} : Finset E) : Set E) ∩
        convexHull ℝ (({x, y} : Finset E) : Set E) :=
      ⟨subset_convexHull ℝ _ (by simp), hw.1⟩
    rw [L.convexHull_inter_convexHull hw₁ he] at hmem
    obtain ⟨z, hzw, hzxy⟩ := convexHull_nonempty_iff.mp ⟨_, hmem⟩
    rw [Finset.coe_singleton, mem_singleton_iff] at hzw
    rw [← hzw]
    exact hzxy
  have hstep : ∀ p q : L.vertices,
      ((SimplicialComplex.edgeGraph L).deleteEdges {s(u, v)}).Adj p q →
        (q : E) ∈ connectedComponentIn S p := by
    intro p q hpq
    rw [SimpleGraph.deleteEdges_adj] at hpq
    obtain ⟨⟨-, hface⟩, hnot⟩ := hpq
    have hseg : convexHull ℝ (({(p : E), (q : E)} : Finset E) : Set E) ⊆ S := by
      intro z hz
      refine ⟨L.convexHull_subset_space hface hz, fun hze => hze.2 ?_⟩
      have hmem : z ∈ convexHull ℝ (({(p : E), (q : E)} : Finset E) : Set E) ∩
          convexHull ℝ (({x, y} : Finset E) : Set E) := ⟨hz, hze.1⟩
      rw [L.convexHull_inter_convexHull hface he] at hmem
      have hboth : ¬ (x ∈ (({(p : E), (q : E)} : Finset E) : Set E) ∧
          y ∈ (({(p : E), (q : E)} : Finset E) : Set E)) := by
        rintro ⟨hx, hy⟩
        apply hnot
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hx hy
        have hpu : ∀ r : L.vertices, (r : E) = x → r = u := fun r hr => Subtype.ext hr
        have hpv : ∀ r : L.vertices, (r : E) = y → r = v := fun r hr => Subtype.ext hr
        rw [mem_singleton_iff]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hxy
        · rw [hpu p hx.symm, hpv q hy.symm]
        · rw [hpu q hx.symm, hpv p hy.symm, Sym2.eq_swap]
        · exact absurd (hx.trans hy.symm) hxy
      have hsub : (({(p : E), (q : E)} : Finset E) : Set E) ∩ (({x, y} : Finset E) : Set E) ⊆
          {x} ∨ (({(p : E), (q : E)} : Finset E) : Set E) ∩ (({x, y} : Finset E) : Set E) ⊆
          {y} := by
        by_cases hx : x ∈ (({(p : E), (q : E)} : Finset E) : Set E)
        · left
          rintro w ⟨hwpq, hwxy⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hwxy ⊢
          rcases hwxy with h | h
          · exact h
          · rw [h] at hwpq
            exact absurd ⟨hx, hwpq⟩ hboth
        · right
          rintro w ⟨hwpq, hwxy⟩
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at hwxy ⊢
          rcases hwxy with h | h
          · rw [h] at hwpq
            exact absurd hwpq hx
          · exact h
      rcases hsub with hsub | hsub
      · have hzx := convexHull_mono (𝕜 := ℝ) hsub hmem
        rw [convexHull_singleton, mem_singleton_iff] at hzx
        simp [hzx]
      · have hzy := convexHull_mono (𝕜 := ℝ) hsub hmem
        rw [convexHull_singleton, mem_singleton_iff] at hzy
        simp [hzy]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
      (subset_convexHull ℝ _ (by simp)) hseg (subset_convexHull ℝ _ (by simp))
  have hreach : ∀ p q : L.vertices,
      ((SimplicialComplex.edgeGraph L).deleteEdges {s(u, v)}).Reachable p q →
        (q : E) ∈ connectedComponentIn S p := by
    intro p q ⟨w⟩
    induction w with
    | nil => exact mem_connectedComponentIn (hvertex _)
    | @cons p r q hpr w ih =>
      rw [connectedComponentIn_eq (hstep p r hpr)]
      exact ih
  exact hreach ⟨a, ha⟩ ⟨b, hb⟩ (hG.preconnected _ _)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.section34CompactLinkCondition
    {K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))} (hK : K.faces.Finite)
    (hKm : IsCombinatorialManifoldWithBoundary 3 K) : Section34CompactLinkCondition K := by
  intro v hv e he hcard a b ha hb
  have : Finite (SimplicialComplex.geometricLink K {v}).faces :=
    (hK.subset (geometricLink_faces_subset K {v})).to_subtype
  have hlink : IsPLSphere 2 (SimplicialComplex.geometricLink K {v}).space ∨
      IsPLBall 2 (SimplicialComplex.geometricLink K {v}).space := by
    convert hKm v hv
  rcases hlink with hS | hB
  · exact hS.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      |>.mem_connectedComponentIn_sdiff_openEdge hS.isConnected he hcard ha hb
  · exact hB.isCombinatorialManifoldWithBoundary.mem_connectedComponentIn_sdiff_openEdge
      hB.isConnected he hcard ha hb

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactLinkCondition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSource.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem section34CompactCutStep_dim_lt
    {K K' : Geometry.SimplicialComplex ℝ E3} (m l : Section34CompactLabelOf K K')
    (h : Section34CompactCutStep m l) : section34BoundedDim m < section34BoundedDim l := by
  cases m <;> cases l <;> simp_all only [Section34CompactCutStep, section34BoundedDim] <;>
    omega

theorem compactVertexIndex_subset_vertexBall
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : Section34CompactVertexIndex K K) :
    (w.1 : Set E3) ⊆ compactDualVertexBall M K w := by
  classical
  let L := restrict K (section34CompactGraphSkeleton K)
  have hvL : {w.1.centroid ℝ id} ∈ L.faces := by
    rw [singleton_centroid_eq_compactVertexIndex w]
    exact ⟨w.2.1, w.2.2.2⟩
  have hv := mem_graphDualCell_space_of_singleton_mem M L
    ((restrict_faces_subset K _).trans hKM) hvL
  rw [← singleton_centroid_eq_compactVertexIndex w, Finset.coe_singleton,
    singleton_subset_iff]
  exact hv

theorem compactDualVertexBall_inter_convexHull_eq_empty
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : Section34CompactVertexIndex K K) {s : Finset E3} (hs : s ∈ K.faces)
    (hws : ¬ Section34Incident w.1 s) :
    compactDualVertexBall M K w ∩ convexHull ℝ (s : Set E3) = ∅ := by
  classical
  apply graphDualCell_space_inter_convexHull_eq_empty _
    (hKM (centroid_mem_vertices_compactVertexIndex w)) (hKM hs)
  intro hw
  apply hws
  rw [Section34Incident, ← singleton_centroid_eq_compactVertexIndex w,
    Finset.coe_singleton, singleton_subset_iff]
  exact subset_convexHull ℝ _ hw

theorem compactDualSplitDisk_inter_convexHull_eq_empty
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e : Section34CompactEdgeIndex K K) {s : Finset E3} (hs : s ∈ K.faces)
    (hes : ¬ Section34Incident e.1 s) :
    compactDualSplitDisk M K hKM e ∩ convexHull ℝ (s : Set E3) = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  rintro x ⟨hxe, hxs⟩
  have hsub := subset_of_mem_dualCell_of_mem_convexHull M (hKM e.2.1) (hKM hs)
    (splittingDisk_space_subset_dualCell M (hKM e.2.1) hxe) hxs
  exact hes ((Finset.coe_subset.mpr hsub).trans (subset_convexHull ℝ _))

theorem compactDualVertexBall_splitDisk_incidence
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (w : Section34CompactVertexIndex K K) (e : Section34CompactEdgeIndex K K)
    (h : (compactDualVertexBall M K w ∩ compactDualSplitDisk M K hKM e).Nonempty) :
    w.1 ⊆ e.1 :=
  compact_vertex_split_incidence hKM w e
    (singleton_centroid_eq_compactVertexIndex w).symm h

theorem compactDualSplitDisk_eq_inter_vertexBalls
    (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces)
    (e : Section34CompactEdgeIndex K K) :
    ∃ w w' : Section34CompactVertexIndex K K, w ≠ w' ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (w'.1 : Set E3) ∧
      compactDualSplitDisk M K hKM e =
        compactDualVertexBall M K w ∩ compactDualVertexBall M K w' := by
  classical
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp e.2.2.1
  have hue : u ∈ e.1 := by rw [he]; simp
  have hve : v ∈ e.1 := by rw [he]; simp
  have huK : {u} ∈ K.faces := K.down_closed e.2.1
    (Finset.singleton_subset_iff.mpr hue) (Finset.singleton_nonempty u)
  have hvK : {v} ∈ K.faces := K.down_closed e.2.1
    (Finset.singleton_subset_iff.mpr hve) (Finset.singleton_nonempty v)
  let w : Section34CompactVertexIndex K K := ⟨{u}, huK, by simp,
    convexHull_subset_section34CompactGraphSkeleton huK (by simp)⟩
  let w' : Section34CompactVertexIndex K K := ⟨{v}, hvK, by simp,
    convexHull_subset_section34CompactGraphSkeleton hvK (by simp)⟩
  refine ⟨w, w', ?_, ?_, ?_⟩
  · intro h
    have hval := congrArg Subtype.val h
    exact huv (Finset.singleton_injective hval)
  · simp only [w, w', he, Finset.coe_insert, Finset.coe_singleton, singleton_union]
  · let L := restrict K (section34CompactGraphSkeleton K)
    have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
    have hEq := graphDualCell_space_inter_of_mem M L hLM
      (fun _ hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs)
      (show e.1 ∈ L.faces from ⟨e.2.1, e.2.2.2⟩) hue hve huv
    simpa only [compactDualVertexBall, compactDualSplitDisk, w, w',
      Finset.centroid_singleton, id_eq] using hEq.symm

theorem compactDualCutCell_subset_top_cell
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (l : Section34CompactLabelOf K K) :
    ∃ m : Section34CompactLabelOf K K, section34BoundedDim m = 3 ∧
      compactDualCutCell M K hKM l ⊆ compactDualCutCell M K hKM m := by
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  have hE (e : Section34CompactEdgeIndex K K) :
      ∃ w : Section34CompactVertexIndex K K,
        compactDualSplitDisk M K hKM e ⊆ compactDualVertexBall M K w := by
    obtain ⟨w, w', -, -, hEq⟩ := compactDualSplitDisk_eq_inter_vertexBalls M K hKM e
    exact ⟨w, hEq.subset.trans inter_subset_left⟩
  cases l with
  | vertexBall w => exact ⟨.vertexBall w, rfl, subset_rfl⟩
  | tetraBall t => exact ⟨.tetraBall t, rfl, subset_rfl⟩
  | splitDisk e =>
    obtain ⟨w, hw⟩ := hE e
    exact ⟨.vertexBall w, rfl, hw⟩
  | faceDisk s =>
    obtain ⟨t, ht, hst, htc⟩ := hK.exists_face_superset_card_eq s.2.1
    let t' : Section34CompactSimplexIndex K 4 := ⟨t, ht, htc⟩
    refine ⟨.tetraBall t', rfl, ?_⟩
    exact compact_face_disk_subset_residual_ball s t'
      ((Finset.coe_subset.mpr hst).trans (subset_convexHull ℝ _))
  | patch x => exact ⟨.tetraBall x.1.1, rfl, inter_subset_left⟩
  | faceArc a => exact ⟨.vertexBall a.1.2, rfl, inter_subset_left⟩
  | edgeArc i => exact ⟨.tetraBall i.1.1, rfl, inter_subset_left⟩
  | markedPoint p =>
    obtain ⟨w, hw⟩ := hE p.1.2
    exact ⟨.vertexBall w, rfl, inter_subset_left.trans hw⟩
  | outerFace o =>
    have hc := isClosed_compactDualVertexBall M K o.1
    exact ⟨.vertexBall o.1, rfl, closure_minimal (sdiff_subset.trans hc.frontier_subset) hc⟩
  | outerArc q =>
    obtain ⟨w, hw⟩ := hE q.1
    refine ⟨.vertexBall w, rfl, Subset.trans ?_ hw⟩
    exact closure_minimal (sdiff_subset.trans (boundaryComplex_space_subset 2 _))
      (isClosed_compactDualSplitDisk M K hKM q.1)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSource.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSplitBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_splitDisk_eq_union
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (e : Section34CompactEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.splitDisk e) =
      (⋃ (i : Section34CompactEdgeArcIndex K K) (_ : i.1.2 = e),
        compactDualCutCell M K hKM (.edgeArc i)) ∪
      ⋃ (q : Section34CompactOuterEdgeIndex K K) (_ : q.1 = e),
        compactDualCutCell M K hKM (.outerArc q) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let _ : Finite (Section34CompactSimplexIndex K 4) :=
    finite_section34CompactSimplexIndex (Set.toFinite K.faces) 4
  let L := restrict K (section34CompactGraphSkeleton K)
  let G := splittingDisk M e.1 (hKM e.2.1)
  let D := compactDualSplitDisk M K hKM e
  let N := compactDualNeighborhood M K
  let _ : Finite G.faces := (splittingDisk_faces_finite M (hKM e.2.1)).to_subtype
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have heL : e.1 ∈ L.faces := ⟨e.2.1, e.2.2.2⟩
  have hLcard : ∀ s ∈ L.faces, s.card ≤ e.1.card := by
    intro s hs
    rw [e.2.2.1]
    exact card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs
  have hN : N = (derivedNeighborhood M L).space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
    rw [vertices_eq_setOf_restrict_section34CompactGraphSkeleton]
    exact iUnion_graphDualCell_space M L hLM
  have hNint : N ⊆ interior M.space := by
    rw [hN]
    exact derivedNeighborhood_space_subset_interior (n := 2) (by simp) hM hLM
      ((space_mono_of_faces_subset (restrict_faces_subset K _)).trans hint)
  have hDN : D ⊆ N := compactDualSplitDisk_subset_neighborhood M K hKM e
  have hDM : D ⊆ M.space := hDN.trans (hNint.trans interior_subset)
  have hvertices : ∀ v ∈ L.vertices, v ∈ interior M.space := by
    intro v hv
    exact hint (K.subset_space hv.1 (Finset.mem_singleton_self v))
  obtain ⟨r, hr, hfront⟩ := hM.exists_isPLHomeomorphOn_splittingDisk_inter_frontier
    (n := 2) (k := 1) (by simp) hLM hvertices heL e.2.2.1 (by decide) hLcard
  have hUnion : (⋃ v ∈ L.vertices, (graphDualCell M L v).space) = N :=
    (iUnion_graphDualCell_space M L hLM).trans hN.symm
  have hfrontN : D ∩ frontier N = r '' stdSimplexBoundary 2 :=
    (congrArg (fun P : Set E3 => D ∩ frontier P) hUnion).symm.trans hfront
  have hB : D ∩ frontier N = (boundaryComplex 2 G).space :=
    hfrontN.trans (hr.image_stdSimplexBoundary_eq_boundaryComplex G rfl)
  have hGTransport : @boundaryComplex E3 _ _ dNative 2 G = boundaryComplex 2 G :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 2 G)
      (Subsingleton.elim _ _)
  rw [compactDualCutBoundary_splitDisk M K hKM e, hGTransport]
  change (boundaryComplex 2 G).space = _
  apply Subset.antisymm
  · intro x hxB
    have hx := hB.symm ▸ hxB
    have hxD : x ∈ D := hx.1
    have hxFN : x ∈ frontier N := hx.2
    by_cases hxK : x ∈ K.space
    · have hxR : x ∈ closure (K.space \ N) := by
        rw [hN] at hxFN ⊢
        exact frontier_derivedNeighborhood_inter_subcomplex_subset_residual M K L hKM hLM
          (hN ▸ hNint) ⟨hxFN, hxK⟩
      have hcover : K.space \ N ⊆ ⋃ t : Section34CompactSimplexIndex K 4,
          compactDualResidualCell M K t.1 := by
        rintro y ⟨hyK, hyN⟩
        obtain ⟨s, hs, hys⟩ := K.mem_space_iff.mp hyK
        obtain ⟨t, ht, hst, htcard⟩ := hK.exists_face_superset_card_eq hs
        exact mem_iUnion.mpr ⟨⟨t, ht, htcard⟩, subset_closure
          ⟨convexHull_mono (Finset.coe_subset.mpr hst) hys, hyN⟩⟩
      have hclosed : IsClosed (⋃ t : Section34CompactSimplexIndex K 4,
          compactDualResidualCell M K t.1) := isClosed_iUnion_of_finite fun _ => isClosed_closure
      obtain ⟨t, hxt⟩ := mem_iUnion.mp (closure_minimal hcover hclosed hxR)
      have hxtconv : x ∈ convexHull ℝ (t.1 : Set E3) :=
        closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed hxt
      have het : e.1 ⊆ t.1 := subset_of_mem_dualCell_of_mem_convexHull M (hKM e.2.1)
        (hKM t.2.1) (splittingDisk_space_subset_dualCell M (hKM e.2.1) hxD) hxtconv
      have hinc : Section34Incident e.1 t.1 :=
        (Finset.coe_subset.mpr het).trans (subset_convexHull ℝ _)
      let i : Section34CompactEdgeArcIndex K K := ⟨(t, e), hinc⟩
      exact Or.inl (mem_iUnion₂.mpr ⟨i, rfl, hxt, hxD⟩)
    · let Q := subcomplexGeneratedBy M K.facesᶜ
      have hQM : Q.faces ⊆ M.faces := subcomplexGeneratedBy_faces_subset M K.facesᶜ
      have hQsp : Q.space = closure (M.space \ K.space) :=
        (closure_space_sdiff_space_eq_subcomplexGeneratedBy M M K Subset.rfl hKM).symm
      have hxQ : x ∈ Q.space := hQsp.symm ▸ subset_closure ⟨hDM hxD, hxK⟩
      have heQ := mem_faces_of_dualCell_inter_subcomplex M Q hQM (hKM e.2.1)
        (splittingDisk_space_subset_dualCell M (hKM e.2.1) hxD) hxQ
      have hdis : Disjoint K.space (boundaryComplex 3 M).space := by
        rw [← frontier_space_eq_boundaryComplex_space (n := 2) hM]
        exact disjoint_left.mpr fun y hyK hyB => hyB.2 (hint hyK)
      have hmeet := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary M K
        hM hK (space_mono_of_faces_subset hKM) hdis
      have heB : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space := by
        rw [frontier_space_eq_boundaryComplex_space (n := 2) hK, ← hmeet]
        intro y hy
        exact ⟨K.convexHull_subset_space e.2.1 hy,
          hQsp ▸ Q.convexHull_subset_space heQ hy⟩
      let q : Section34CompactOuterEdgeIndex K K := ⟨e, heB⟩
      have hxBNative : x ∈ (@boundaryComplex E3 _ _ dNative 2 G).space :=
        hGTransport.symm ▸ hxB
      exact Or.inr (mem_iUnion₂.mpr ⟨q, rfl, subset_closure ⟨hxBNative, hxK⟩⟩)
  · rintro x (hxI | hxQ)
    · obtain ⟨i, hie, hxi⟩ := mem_iUnion₂.mp hxI
      change x ∈ compactDualResidualCell M K i.1.1.1 ∩
        compactDualSplitDisk M K hKM i.1.2 at hxi
      rw [hie] at hxi
      apply hB.subset
      refine ⟨hxi.2, ?_⟩
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (hDN hxi.2), ?_⟩
      exact closure_mono (s := convexHull ℝ (i.1.1.1 : Set E3) \ compactDualNeighborhood M K)
        (fun y hy => hy.2) hxi.1
    · obtain ⟨q, hqe, hxq⟩ := mem_iUnion₂.mp hxQ
      subst e
      change x ∈ closure ((@boundaryComplex E3 _ _ dNative 2 G).space \ K.space) at hxq
      rw [hGTransport] at hxq
      exact closure_minimal sdiff_subset
        (isPolyhedron_space (boundaryComplex 2 G)).isClosed hxq

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualSplitBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualPatchBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem patch_incident_subset {K : Geometry.SimplicialComplex ℝ E3}
    {e s : Finset E3} (he : e ∈ K.faces) (hs : s ∈ K.faces)
    (h : Section34Incident e s) : e ⊆ s := by
  classical
  intro v hv
  have hvK := K.down_closed he (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)
  exact mem_of_mem_convexHull_of_singleton_mem K hvK hs (h hv)

open Classical in
theorem compactTetraBoundary_eq_iUnion_faces
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (t : Section34CompactSimplexIndex K 4) :
    (boundaryComplex 3 (restrict M (convexHull ℝ (t.1 : Set E3)))).space =
      ⋃ (s : Section34CompactSimplexIndex K 3) (_ : Section34Incident s.1 t.1),
        convexHull ℝ (s.1 : Set E3) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let B := boundaryComplex 3 S
  have hNativeBoundary : @boundaryComplex E3 _ _ dNative 3 S = B :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 S)
      (Subsingleton.elim _ _)
  change (@boundaryComplex E3 _ _ dNative 3 S).space = _
  rw [hNativeBoundary]
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 S).to_subtype
  have hSB : B = simplexBoundary t.1 (M.indep (hKM t.2.1)) := by
    dsimp only [B, S]
    rw [restrict_convexHull_eq_simplexComplex M (hKM t.2.1)]
    exact boundaryComplex_simplexComplex (M.indep (hKM t.2.1)) t.2.2
  have hSball : IsPLBall 3 S.space := by
    rw [show S.space = convexHull ℝ (t.1 : Set E3) from restrict_convexHull_space (hKM t.2.1)]
    exact isPLBall_convexHull_of_affineIndependent t.1 (M.indep (hKM t.2.1)) t.2.2
  have hB : IsPLSphere 2 B.space := isPLSphere_boundaryComplex_space_of_isPLBall S hSball
  apply Subset.antisymm
  · intro z hz
    obtain ⟨r, hr, hzr⟩ := B.mem_space_iff.mp hz
    obtain ⟨s, hsB, hrs, hsc⟩ := exists_face_superset_card_eq_of_isPLSphere B hB hr
    have hsS := boundaryComplex_faces_subset 3 S hsB
    obtain ⟨hsne, hst⟩ := (mem_restrict_convexHull_faces_iff M (hKM t.2.1)).mp hsS
    let f : Section34CompactSimplexIndex K 3 := ⟨s, K.down_closed t.2.1 hst hsne, hsc⟩
    exact mem_iUnion₂.mpr ⟨f,
      (Finset.coe_subset.mpr hst).trans (subset_convexHull ℝ _),
      convexHull_mono (Finset.coe_subset.mpr hrs) hzr⟩
  · intro z hz
    obtain ⟨s, hst, hzs⟩ := mem_iUnion₂.mp hz
    have hsub := patch_incident_subset s.2.1 t.2.1 hst
    have hsB : s.1 ∈ B.faces := by
      rw [hSB]
      refine ⟨hsub, K.nonempty_of_mem_faces s.2.1, ?_⟩
      intro heq
      have hc := congrArg Finset.card heq
      rw [s.2.2, t.2.2] at hc
      omega
    exact B.convexHull_subset_space hsB hzs

open Classical in
theorem compactDualPatch_inter_tetraBoundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (x : Section34CompactPatchIndex K K) :
    compactDualCutCell M K hKM (.patch x) ∩
        (boundaryComplex 3 (restrict M (convexHull ℝ (x.1.1.1 : Set E3)))).space =
      ⋃ (a : Section34CompactArcIndex K K)
        (_ : a.1.2 = x.1.2 ∧ Section34Incident a.1.1.1 x.1.1.1),
          compactDualCutCell M K hKM (.faceArc a) := by
  let : DecidableEq E3 := Classical.decEq E3
  let t := x.1.1
  let w := x.1.2
  let v := w.1.centroid ℝ id
  let L := restrict K (section34CompactGraphSkeleton K)
  have hvM : {v} ∈ M.faces := by
    rw [show ({v} : Finset E3) = w.1 from singleton_centroid_eq_compactVertexIndex w]
    exact hKM w.2.1
  rw [compactTetraBoundary_eq_iUnion_faces M K hKM t]
  apply Subset.antisymm
  · rintro z ⟨hp, hb⟩
    obtain ⟨s, hst, hzs⟩ := mem_iUnion₂.mp hb
    have hsub := patch_incident_subset s.2.1 t.2.1 hst
    have hzR : z ∈ compactDualResidualCell M K s.1 :=
      (compactDualResidualCell_inter_convexHull M K hKM t.2.1 s.2.1 hsub) ▸ ⟨hp.1, hzs⟩
    have hvs : v ∈ s.1 := by
      have hzD := graphDualCell_space_subset_closedStar M L v hp.2
      rw [closedStar_barycentricSubdivision_eq_dualCell M hvM] at hzD
      have h := subset_of_mem_dualCell_of_mem_convexHull M hvM (hKM s.2.1) hzD hzs
      exact Finset.singleton_subset_iff.mp h
    have hws : Section34Incident w.1 s.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      intro q hq
      have hqv : q = v := Finset.mem_singleton.mp hq
      subst q
      exact subset_convexHull ℝ _ hvs
    let a : Section34CompactArcIndex K K := ⟨(s, w), hws⟩
    exact mem_iUnion₂.mpr ⟨a, ⟨rfl, hst⟩, hp.2, hzR⟩
  · intro z hz
    obtain ⟨a, ⟨haw, hat⟩, hza⟩ := mem_iUnion₂.mp hz
    have hsub := patch_incident_subset a.1.1.2.1 t.2.1 hat
    have hzI : z ∈ compactDualResidualCell M K t.1 ∩
        convexHull ℝ (a.1.1.1 : Set E3) :=
      (compactDualResidualCell_inter_convexHull M K hKM t.2.1 a.1.1.2.1 hsub).symm ▸ hza.2
    refine ⟨⟨hzI.1, ?_⟩, mem_iUnion₂.mpr ⟨a.1.1, hat, hzI.2⟩⟩
    simpa only [haw] using hza.1

open Classical in
theorem compactDualCutBoundary_patch_eq_union
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (x : Section34CompactPatchIndex K K) :
    compactDualCutBoundary M K hKM (.patch x) =
      (⋃ (a : Section34CompactArcIndex K K)
        (_ : a.1.2 = x.1.2 ∧ Section34Incident a.1.1.1 x.1.1.1),
          compactDualCutCell M K hKM (.faceArc a)) ∪
      ⋃ (i : Section34CompactEdgeArcIndex K K)
        (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
          compactDualCutCell M K hKM (.edgeArc i) := by
  let : DecidableEq E3 := Classical.decEq E3
  let t := x.1.1
  let w := x.1.2
  let v := w.1.centroid ℝ id
  let L := restrict K (section34CompactGraphSkeleton K)
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let G := restrict L S.space
  let I := {e : Finset E3 // e ∈ G.faces ∧ e.card = 2 ∧ v ∈ e}
  have hSsp : S.space = convexHull ℝ (t.1 : Set E3) := restrict_convexHull_space (hKM t.2.1)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hLc : ∀ e ∈ L.faces, e.card ≤ 2 :=
    fun e he => card_le_two_of_mem_restrict_section34CompactGraphSkeleton he
  have hvw : v ∈ w.1 := by
    rw [← singleton_centroid_eq_compactVertexIndex w]
    exact Finset.mem_singleton_self _
  have hsplit (e : Section34CompactEdgeIndex K K) (hwe : w.1 ⊆ e.1) :
      compactDualSplitDisk M K hKM e ⊆ compactDualVertexBall M K w := by
    have hvE := hwe hvw
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by rw [e.2.2.1]; omega : 1 < e.1.card) v
    have heL : e.1 ∈ L.faces := ⟨e.2.1, e.2.2.2⟩
    have hi := graphDualCell_space_inter_of_mem M L hLM hLc heL hvE hu huv.symm
    exact hi.symm.subset.trans inter_subset_left
  obtain ⟨q, hq, hqb⟩ := exists_isPLHomeomorphOn_compactDualPatch_with_boundary M K hKM x
  have hlocal := isPLCellOn_id_of_isPLBall hq
  have hcanonical := isPLCellOn_compactDualCutCell_of_isPLBall M K hKM (.patch x) ⟨q, hq⟩
  rw [hcanonical.boundary_eq hlocal, hqb, inter_union_distrib_left,
    compactDualPatch_inter_tetraBoundary M K hKM x]
  congr 1
  change compactDualCutCell M K hKM (.patch x) ∩
      (⋃ e : I, (splittingDisk M e.1 (hKM e.2.1.1.1)).space) = _
  apply Subset.antisymm
  · rintro z ⟨hp, he⟩
    obtain ⟨e, hze⟩ := mem_iUnion.mp he
    let e' : Section34CompactEdgeIndex K K :=
      ⟨e.1, e.2.1.1.1, e.2.2.1, e.2.1.1.2⟩
    have het : Section34Incident e'.1 t.1 :=
      (subset_convexHull ℝ _).trans (e.2.1.2.trans hSsp.subset)
    let i : Section34CompactEdgeArcIndex K K := ⟨(t, e'), het⟩
    have hwe : w.1 ⊆ e'.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      exact Finset.singleton_subset_iff.mpr e.2.2.2
    exact mem_iUnion₂.mpr ⟨i, ⟨rfl, hwe⟩, hp.1, hze⟩
  · intro z hz
    obtain ⟨i, ⟨hit, hwe⟩, hzi⟩ := mem_iUnion₂.mp hz
    let e := i.1.2
    have het : Section34Incident e.1 t.1 := by simpa only [hit] using i.2
    have heS : convexHull ℝ (e.1 : Set E3) ⊆ S.space := by
      rw [hSsp]
      exact convexHull_min het (convex_convexHull ℝ _)
    let e' : I := ⟨e.1, ⟨⟨e.2.1, e.2.2.2⟩, heS⟩, e.2.2.1, hwe hvw⟩
    have hzR : z ∈ compactDualResidualCell M K t.1 := by simpa only [hit] using hzi.1
    exact ⟨⟨hzR, hsplit e hwe hzi.2⟩, mem_iUnion.mpr ⟨e', hzi.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualPatchBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterCarrier.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem boundaryComplex_splittingDisk_one_eq_upperLink
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) {e : Finset E} (he : e ∈ K.faces)
    (hcard : e.card = 2) :
    boundaryComplex 1 (splittingDisk K e he) =
      upperLink (dualCell K e he) {e.centroid ℝ id} := by
  let D := dualCell K e he
  let _ : Finite D.faces := (dualCell_faces_finite K he).to_subtype
  have hD : IsPLBall 1 D.space :=
    hK.isCombinatorialManifoldWithBoundary.isPLBall_dualCell K he (k := 1) hcard (by decide)
  have hc : {e.centroid ℝ id} ∈ D.faces := singleton_centroid_mem_dualCell K he
  have hlink : IsPLSphere 0 (SimplicialComplex.geometricLink D {e.centroid ℝ id}).space := by
    rw [show D = dualCell K e he from rfl, geometricLink_dualCell K he]
    exact hK.isPLSphere_upperLink K he (k := 1) hcard (by decide)
  have hsub := barycentricSubdivision_isSubdivision D
  have hlink' : IsPLSphere 0
      (SimplicialComplex.geometricLink (barycentricSubdivision D) {e.centroid ℝ id}).space :=
    (isPLSphere_geometricLink_iff_of_isSubdivision hsub hc).mpr hlink
  change boundaryComplex 1 (starComplex (barycentricSubdivision D) (e.centroid ℝ id)) = _
  rw [boundaryComplex_starComplex_eq_geometricLink _
    hD.isCombinatorialManifoldWithBoundary.barycentricSubdivision (hsub.singleton_mem hc) hlink',
    geometricLink_barycentricSubdivision_singleton D hc]

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_outerArc_eq_splitBoundary_inter_frontier
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.outerArc q) =
      compactDualCutBoundary M K hKM (.splitDisk q.1) ∩ frontier K.space := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  have hBM : B.faces ⊆ M.faces := (boundaryComplex_faces_subset 3 K).trans hKM
  have heB : q.1.1 ∈ B.faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K) q.1.2.1
      (centroid_mem_openSimplex_of_mem_faces K q.1.1 q.1.2.1)
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact q.2 (q.1.1.centroid_mem_convexHull (K.nonempty_of_mem_faces q.1.2.1))
  have heM : q.1.1 ∉ (boundaryComplex 3 M).faces :=
    hM.notMem_boundaryComplex_faces_of_forall_mem_interior (by simp) (hKM q.1.2.1)
      (fun v hv => hint (K.subset_space q.1.2.1 hv))
  let D := splittingDisk B q.1.1 heB
  let _ : Finite D.faces := (splittingDisk_faces_finite B heB).to_subtype
  have hD : IsPLBall 1 D.space := hB.isCombinatorialManifoldWithBoundary.isPLBall_splittingDisk
    B heB (k := 1) q.1.2.2.1 (by decide)
  have hDTransport : @boundaryComplex E3 _ _ dNative 2
      (splittingDisk M q.1.1 (hKM q.1.2.1)) =
        boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1)) :=
    congrArg (fun d : DecidableEq E3 =>
      @boundaryComplex E3 _ _ d 2 (splittingDisk M q.1.1 (hKM q.1.2.1)))
      (Subsingleton.elim _ _)
  have htrace : compactDualCutBoundary M K hKM (.splitDisk q.1) ∩ frontier K.space =
      (boundaryComplex 1 D).space := by
    have hsplit : compactDualCutBoundary M K hKM (.splitDisk q.1) =
        (boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space :=
      (compactDualCutBoundary_splitDisk M K hKM q.1).trans
        (congrArg Geometry.SimplicialComplex.space hDTransport)
    have hfront : frontier K.space = B.space :=
      frontier_space_eq_boundaryComplex_space (n := 2) hK
    calc
      _ = (boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space ∩
          frontier K.space := congrArg (fun S : Set E3 => S ∩ frontier K.space) hsplit
      _ = (boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space ∩ B.space :=
        congrArg (fun S : Set E3 =>
          (boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1))).space ∩ S) hfront
      _ = (upperLink (dualCell B q.1.1 heB) {q.1.1.centroid ℝ id}).space :=
        boundaryComplex_splittingDisk_inter_subcomplex M B hM hBM heB q.1.2.2.1 heM
      _ = (boundaryComplex 1 D).space :=
        (congrArg Geometry.SimplicialComplex.space
          (boundaryComplex_splittingDisk_one_eq_upperLink B hB heB q.1.2.2.1)).symm
  have hcell := isPLCellOn_compactDualCutCell_of_isPLBall M K hKM (.outerArc q)
    (isPLBall_compactDualCutCell_outerArc M K hM hK hKM hint q)
  obtain ⟨a, b, hab, habd⟩ := hcell.exists_boundary_eq_pair
  obtain ⟨c, d, hcd, hcdB⟩ := isPLSphere_zero_iff.mp
    (isPLSphere_boundaryComplex_space_of_isPLBall D hD)
  have hsub : compactDualCutBoundary M K hKM (.outerArc q) ⊆
      compactDualCutBoundary M K hKM (.splitDisk q.1) ∩ frontier K.space := by
    rw [compactDualCutBoundary_outerArc_eq_inter M K hM hK hKM hint q]
    rintro x ⟨hxO, hxK⟩
    have havoid : compactDualCutCell M K hKM (.outerArc q) ⊆ (interior K.space)ᶜ := by
      apply closure_minimal
      · exact fun _ hx hxi => hx.2 (interior_subset hxi)
      · exact isOpen_interior.isClosed_compl
    exact ⟨compactDualOuterArc_subset_splitBoundary M K hKM q hxO,
      subset_closure hxK, havoid hxO⟩
  have hfinite :
      (compactDualCutBoundary M K hKM (.splitDisk q.1) ∩ frontier K.space).Finite := by
    rw [htrace, hcdB]
    exact (finite_singleton d).insert c
  apply Set.eq_of_subset_of_ncard_le hsub ?_ hfinite
  rw [habd, htrace, hcdB, ncard_pair hab, ncard_pair hcd]

open Classical in
theorem compactDualOuterArc_eq_splitBoundary_inter_complement
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutCell M K hKM (.outerArc q) =
      compactDualCutBoundary M K hKM (.splitDisk q.1) ∩ closure (M.space \ K.space) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  have hdis : Disjoint K.space (boundaryComplex 3 M).space := by
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hM]
    exact disjoint_left.mpr fun x hxK hxB => hxB.2 (hint hxK)
  have hmeet := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary M K hM hK
    (space_mono_of_faces_subset hKM) hdis
  have hDsub : compactDualSplitDisk M K hKM q.1 ⊆ M.space := by
    exact (splittingDisk_space_subset_dualCell M (hKM q.1.2.1)).trans
      ((space_mono_of_faces_subset (dualCell_faces_subset M (hKM q.1.2.1))).trans
        (barycentricSubdivision_isSubdivision M).space_eq.subset)
  have hDTransport : @boundaryComplex E3 _ _ dNative 2
      (splittingDisk M q.1.1 (hKM q.1.2.1)) =
        boundaryComplex 2 (splittingDisk M q.1.1 (hKM q.1.2.1)) :=
    congrArg (fun d : DecidableEq E3 =>
      @boundaryComplex E3 _ _ d 2 (splittingDisk M q.1.1 (hKM q.1.2.1)))
      (Subsingleton.elim _ _)
  apply Subset.antisymm
  · intro x hx
    refine ⟨compactDualOuterArc_subset_splitBoundary M K hKM q hx, ?_⟩
    apply closure_mono (t := M.space \ K.space) ?_ hx
    rintro y ⟨hy, hyK⟩
    exact ⟨hDsub (boundaryComplex_space_subset 2 _ (hDTransport ▸ hy)), hyK⟩
  · rintro x ⟨hxD, hxQ⟩
    by_cases hxK : x ∈ K.space
    · have hxB : x ∈ frontier K.space := by
        rw [frontier_space_eq_boundaryComplex_space (n := 2) hK, ← hmeet]
        exact ⟨hxK, hxQ⟩
      have hxo : x ∈ compactDualCutBoundary M K hKM (.outerArc q) := by
        rw [compactDualCutBoundary_outerArc_eq_splitBoundary_inter_frontier
          M K hM hK hKM hint q]
        exact ⟨hxD, hxB⟩
      exact (isPLCellOn_compactDualCutCell_of_isPLBall M K hKM (.outerArc q)
        (isPLBall_compactDualCutCell_outerArc M K hM hK hKM hint q)).boundary_subset hxo
    · apply subset_closure
      rw [compactDualCutBoundary_splitDisk M K hKM q.1] at hxD
      exact ⟨hxD, hxK⟩

open Classical in
theorem compactDualOuterFace_eq_inter_frontier_complement
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K) :
    compactDualCutCell M K hKM (.outerFace o) =
      (compactDualVertexBall M K o.1 ∩ frontier (compactDualNeighborhood M K)) ∩
        closure (M.space \ K.space) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let L := restrict K (section34CompactGraphSkeleton K)
  let Q := subcomplexGeneratedBy M K.facesᶜ
  let G := restrict L Q.space
  let v := o.1.1.centroid ℝ id
  let C := compactDualVertexBall M K o.1
  let N := compactDualNeighborhood M K
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hQM : Q.faces ⊆ M.faces := subcomplexGeneratedBy_faces_subset M K.facesᶜ
  have hQsp : Q.space = closure (M.space \ K.space) :=
    (closure_space_sdiff_space_eq_subcomplexGeneratedBy M M K Subset.rfl hKM).symm
  have hvs : {v} = o.1.1 := singleton_centroid_eq_compactVertexIndex o.1
  have hvL : {v} ∈ L.faces := by
    rw [hvs]
    exact ⟨o.1.2.1, o.1.2.2.2⟩
  have hvB : {v} ∈ (boundaryComplex 3 K).faces := by
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 K)
      (show {v} ∈ K.faces by rw [hvs]; exact o.1.2.1)
      (by simpa only [Finset.centroid_singleton, id_eq] using
        centroid_mem_openSimplex (Finset.singleton_nonempty v))
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact o.2 (hvs ▸ Finset.mem_singleton_self v)
  have hdis : Disjoint K.space (boundaryComplex 3 M).space := by
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hM]
    exact disjoint_left.mpr fun x hxK hxB => hxB.2 (hint hxK)
  have hmeet := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary M K hM hK
    (space_mono_of_faces_subset hKM) hdis
  have hvQsp : v ∈ Q.space := by
    rw [hQsp]
    exact (hmeet.symm ▸ (boundaryComplex 3 K).subset_space hvB
      (Finset.mem_singleton_self v)).2
  have hvQ : {v} ∈ Q.faces := mem_faces_of_mem_openSimplex_of_mem_space hQM (hLM hvL)
    (by simpa only [Finset.centroid_singleton, id_eq] using
      centroid_mem_openSimplex (Finset.singleton_nonempty v)) hvQsp
  have hBTransport : @boundaryComplex E3 _ _ dNative 3 K = boundaryComplex 3 K :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 K)
      (Subsingleton.elim _ _)
  have hvBNative : {v} ∈ (@boundaryComplex E3 _ _ dNative 3 K).faces := hBTransport.symm ▸ hvB
  have hgen := graphDualCell_outer_boundary_eq_residual M K L hM hK hKM
    (restrict_faces_subset K _)
    (fun _ hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs)
    hint hvL hvBNative
  have hU : (⋃ e : {e : Finset E3 // e ∈ L.faces ∧ e.card = 2},
      (splittingDisk M e.1 (hKM ((restrict_faces_subset K _) e.2.1))).space) =
        ⋃ e : Section34CompactEdgeIndex K K, compactDualSplitDisk M K hKM e := by
    ext x
    constructor
    · intro hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨e.1, e.2.1.1, e.2.2, e.2.1.2⟩, hxe⟩
    · intro hx
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨e.1, ⟨e.2.1, e.2.2.2⟩, e.2.2.1⟩, hxe⟩
  dsimp only at hgen
  have hNTransport : @derivedNeighborhood E3 _ _ dNative Q G = derivedNeighborhood Q G :=
    congrArg (fun d : DecidableEq E3 => @derivedNeighborhood E3 _ _ d Q G)
      (Subsingleton.elim _ _)
  rw [hU, hNTransport] at hgen
  change compactDualCutCell M K hKM (.outerFace o) =
    (graphDualCell Q G v).space ∩ closure (Q.space \ (derivedNeighborhood Q G).space) at hgen
  have hCG : C ∩ Q.space = (graphDualCell Q G v).space :=
    graphDualCell_space_inter_subcomplex_restrict M Q L hQM hLM hvQ
  have hN : N = (derivedNeighborhood M L).space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
    rw [vertices_eq_setOf_restrict_section34CompactGraphSkeleton]
    exact iUnion_graphDualCell_space M L hLM
  have hres := closure_sdiff_derivedNeighborhood_inter_subcomplex M M Q L
    Subset.rfl hQM hLM
  rw [← hN] at hres
  rw [derivedNeighborhood_restrict_right M Q L hQM hLM, ← hres, ← hCG] at hgen
  have hCN : C ⊆ N := compactDualVertexBall_subset_neighborhood M K o.1
  have hNint : N ⊆ interior M.space := by
    rw [hN]
    exact derivedNeighborhood_space_subset_interior (n := 2) (by simp) hM hLM
      ((space_mono_of_faces_subset (restrict_faces_subset K _)).trans hint)
  have hCM : C ⊆ M.space := hCN.trans (hNint.trans interior_subset)
  have hrim : ∀ x ∈ C, x ∈ closure (M.space \ N) ↔ x ∈ frontier N := by
    intro x hxC
    constructor
    · intro hxR
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure (hCN hxC), closure_mono (s := M.space \ N) (fun y hy => hy.2) hxR⟩
    · intro hxF
      rw [hN] at hxF ⊢
      exact frontier_derivedNeighborhood_inter_subcomplex_subset_residual M M L
        Subset.rfl hLM (hN ▸ hNint) ⟨hxF, hCM hxC⟩
  rw [hgen, ← hQsp]
  change (C ∩ Q.space) ∩ (closure (M.space \ N) ∩ Q.space) = (C ∩ frontier N) ∩ Q.space
  ext x
  exact ⟨fun h => ⟨⟨h.1.1, (hrim x h.1.1).mp h.2.1⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, (hrim x h.1.1).mpr h.1.2, h.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactOuterCarrier.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualOuterBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem exists_compact_boundary_faceDisk_of_frontier_neighborhood
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) {x : E3}
    (hxN : x ∈ frontier (compactDualNeighborhood M K)) (hxK : x ∈ frontier K.space) :
    ∃ s : Section34CompactSimplexIndex K 3,
      convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space ∧ x ∈ compactDualResidualCell M K s.1 := by
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let _ : Finite (Section34CompactSimplexIndex K 3) :=
    finite_section34CompactSimplexIndex (Set.toFinite K.faces) 3
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let L := restrict K (section34CompactGraphSkeleton K)
  let N := compactDualNeighborhood M K
  have hBK : B.faces ⊆ K.faces := boundaryComplex_faces_subset 3 K
  have hBM : B.faces ⊆ M.faces := hBK.trans hKM
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hB := (isCombinatorialManifold_boundaryComplex K hK).isCombinatorialManifoldWithBoundary
  have hBsp : B.space = frontier K.space :=
    (frontier_space_eq_boundaryComplex_space (n := 2) hK).symm
  have hN : N = (derivedNeighborhood M L).space := by
    change (⋃ v ∈ K.vertices, (graphDualCell M L v).space) = _
    rw [vertices_eq_setOf_restrict_section34CompactGraphSkeleton]
    exact iUnion_graphDualCell_space M L hLM
  have hNint : N ⊆ interior M.space := by
    rw [hN]
    exact derivedNeighborhood_space_subset_interior (n := 2) (by simp) hM hLM
      ((space_mono_of_faces_subset (restrict_faces_subset K _)).trans hint)
  have hxR : x ∈ closure (B.space \ N) := by
    change x ∈ frontier N at hxN
    rw [hN] at hxN ⊢
    exact frontier_derivedNeighborhood_inter_subcomplex_subset_residual M B L hBM hLM
      (hN ▸ hNint) ⟨hxN, hBsp.symm ▸ hxK⟩
  let U := ⋃ (s : Section34CompactSimplexIndex K 3)
    (_ : convexHull ℝ (s.1 : Set E3) ⊆ frontier K.space), compactDualResidualCell M K s.1
  have hcover : B.space \ N ⊆ U := by
    rintro y ⟨hyB, hyN⟩
    obtain ⟨r, hr, hyr⟩ := B.mem_space_iff.mp hyB
    obtain ⟨s, hs, hrs, hsc⟩ := hB.exists_face_superset_card_eq hr
    let f : Section34CompactSimplexIndex K 3 := ⟨s, hBK hs, hsc⟩
    have hfB : convexHull ℝ (f.1 : Set E3) ⊆ frontier K.space :=
      (B.convexHull_subset_space hs).trans hBsp.subset
    exact mem_iUnion₂.mpr ⟨f, hfB, subset_closure
      ⟨convexHull_mono (Finset.coe_subset.mpr hrs) hyr, hyN⟩⟩
  have hUc : IsClosed U := isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_closure
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (closure_minimal hcover hUc hxR)
  exact ⟨s, hs, hxs⟩

open Classical in
theorem compactDualCutBoundary_outerArc_eq_union
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (q : Section34CompactOuterEdgeIndex K K) :
    compactDualCutBoundary M K hKM (.outerArc q) =
      ⋃ (p : Section34CompactMarkIndex K K)
        (_ : p.1.2 = q.1 ∧ convexHull ℝ (p.1.1.1 : Set E3) ⊆ frontier K.space),
          compactDualCutCell M K hKM (.markedPoint p) := by
  let : DecidableEq E3 := Classical.decEq E3
  rw [compactDualCutBoundary_outerArc_eq_splitBoundary_inter_frontier M K hM hK hKM hint q]
  apply Subset.antisymm
  · rintro x ⟨hxDbd, hxK⟩
    have hx := (compactDualCutBoundary_splitDisk_eq_inter_frontier M K hM hKM hint q.1)
      ▸ hxDbd
    obtain ⟨s, hsB, hxs⟩ := exists_compact_boundary_faceDisk_of_frontier_neighborhood
      M K hM hK hKM hint hx.2 hxK
    have hxconv : x ∈ convexHull ℝ (s.1 : Set E3) :=
      closure_minimal sdiff_subset (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed hxs
    have hes : q.1.1 ⊆ s.1 := subset_of_mem_dualCell_of_mem_convexHull M (hKM q.1.2.1)
      (hKM s.2.1) (splittingDisk_space_subset_dualCell M (hKM q.1.2.1) hx.1) hxconv
    have hinc : Section34Incident q.1.1 s.1 :=
      (Finset.coe_subset.mpr hes).trans (subset_convexHull ℝ _)
    let p : Section34CompactMarkIndex K K := ⟨(s, q.1), hinc⟩
    exact mem_iUnion₂.mpr ⟨p, ⟨rfl, hsB⟩, hx.1, hxs⟩
  · intro x hx
    obtain ⟨p, ⟨hpq, hpB⟩, hxp⟩ := mem_iUnion₂.mp hx
    change x ∈ compactDualSplitDisk M K hKM p.1.2 ∩ compactDualResidualCell M K p.1.1.1 at hxp
    rw [hpq] at hxp
    exact ⟨compactDualSplitDisk_inter_residual_subset_boundary M K hM hKM hint q.1
      p.1.1.1 hxp, hpB (closure_minimal sdiff_subset
        (p.1.1.1.finite_toSet.isCompact_convexHull ℝ).isClosed hxp.2)⟩

open Classical in
theorem compactDualCutBoundary_outerFace_eq_union
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKM : K.faces ⊆ M.faces)
    (hint : K.space ⊆ interior M.space) (o : Section34CompactOuterVertexIndex K K) :
    compactDualCutBoundary M K hKM (.outerFace o) =
      (⋃ (a : Section34CompactArcIndex K K)
        (_ : a.1.2 = o.1 ∧ convexHull ℝ (a.1.1.1 : Set E3) ⊆ frontier K.space),
          compactDualCutCell M K hKM (.faceArc a)) ∪
      ⋃ (q : Section34CompactOuterEdgeIndex K K) (_ : o.1.1 ⊆ q.1.1),
        compactDualCutCell M K hKM (.outerArc q) := by
  let : DecidableEq E3 := Classical.decEq E3
  let _ : Finite K.faces := ((Set.toFinite M.faces).subset hKM).to_subtype
  let L := restrict K (section34CompactGraphSkeleton K)
  let v := o.1.1.centroid ℝ id
  have hvs : {v} = o.1.1 := singleton_centroid_eq_compactVertexIndex o.1
  have hvL : {v} ∈ L.faces := by
    rw [hvs]
    exact ⟨o.1.2.1, o.1.2.2.2⟩
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hLcard : ∀ s ∈ L.faces, s.card ≤ 2 :=
    fun _ hs => card_le_two_of_mem_restrict_section34CompactGraphSkeleton hs
  have hdis : Disjoint K.space (boundaryComplex 3 M).space := by
    rw [← frontier_space_eq_boundaryComplex_space (n := 2) hM]
    exact disjoint_left.mpr fun x hxK hxB => hxB.2 (hint hxK)
  have hmeet : K.space ∩ closure (M.space \ K.space) = frontier K.space := by
    rw [frontier_space_eq_boundaryComplex_space (n := 2) hK]
    exact inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary M K hM hK
      (space_mono_of_faces_subset hKM) hdis
  apply Subset.antisymm
  · intro x hxB
    have hx := (compactDualCutBoundary_outerFace_eq_inter M K hM hK hKM hint o) ▸ hxB
    have hxo := (compactDualOuterFace_eq_inter_frontier_complement M K hM hK hKM hint o)
      ▸ hx.1
    rcases hx.2 with hxK | hxD
    · have hxKB : x ∈ frontier K.space := hmeet ▸ ⟨hxK, hxo.2⟩
      obtain ⟨s, hsB, hxs⟩ := exists_compact_boundary_faceDisk_of_frontier_neighborhood
        M K hM hK hKM hint hxo.1.2 hxKB
      have hxconv : x ∈ convexHull ℝ (s.1 : Set E3) :=
        closure_minimal sdiff_subset (s.1.finite_toSet.isCompact_convexHull ℝ).isClosed hxs
      have hvs' : v ∈ s.1 := by
        by_contra hvs'
        have h := graphDualCell_space_inter_convexHull_eq_empty L (hLM hvL) (hKM s.2.1) hvs'
        exact (h ▸ (show x ∈ (graphDualCell M L v).space ∩
          convexHull ℝ (s.1 : Set E3) from ⟨hxo.1.1, hxconv⟩)).elim
      have hinc : Section34Incident o.1.1 s.1 := by
        rw [← hvs]
        intro z hz
        have hzv : z = v := by simpa only [Finset.coe_singleton, mem_singleton_iff] using hz
        subst z
        exact subset_convexHull ℝ _ hvs'
      let a : Section34CompactArcIndex K K := ⟨(s, o.1), hinc⟩
      exact Or.inl (mem_iUnion₂.mpr ⟨a, ⟨rfl, hsB⟩, hxo.1.1, hxs⟩)
    · obtain ⟨e, hxe⟩ := mem_iUnion.mp hxD
      let Q := subcomplexGeneratedBy M K.facesᶜ
      have hQM : Q.faces ⊆ M.faces := subcomplexGeneratedBy_faces_subset M K.facesᶜ
      have hQsp : Q.space = closure (M.space \ K.space) :=
        (closure_space_sdiff_space_eq_subcomplexGeneratedBy M M K Subset.rfl hKM).symm
      have heQ := mem_faces_of_dualCell_inter_subcomplex M Q hQM (hKM e.2.1)
        (splittingDisk_space_subset_dualCell M (hKM e.2.1) hxe) (hQsp.symm ▸ hxo.2)
      have heB : convexHull ℝ (e.1 : Set E3) ⊆ frontier K.space := by
        intro y hy
        exact hmeet ▸ ⟨K.convexHull_subset_space e.2.1 hy,
          hQsp ▸ Q.convexHull_subset_space heQ hy⟩
      let q : Section34CompactOuterEdgeIndex K K := ⟨e, heB⟩
      have hve := mem_of_graphDualCell_inter_splittingDisk_nonempty M L (hLM hvL)
        (hKM e.2.1) ⟨x, hxo.1.1, hxe⟩
      have hwe : o.1.1 ⊆ q.1.1 := by rw [← hvs]; exact Finset.singleton_subset_iff.mpr hve
      refine Or.inr (mem_iUnion₂.mpr ⟨q, hwe, ?_⟩)
      rw [compactDualOuterArc_eq_splitBoundary_inter_complement M K hM hK hKM hint q,
        compactDualCutBoundary_splitDisk_eq_inter_frontier M K hM hKM hint q.1]
      exact ⟨⟨hxe, hxo.1.2⟩, hxo.2⟩
  · rintro x (hxA | hxQ)
    · obtain ⟨a, ⟨hao, haB⟩, hxa⟩ := mem_iUnion₂.mp hxA
      change x ∈ compactDualVertexBall M K a.1.2 ∩ compactDualResidualCell M K a.1.1.1 at hxa
      rw [hao] at hxa
      have hxK : x ∈ K.space := compactDualResidualCell_subset_space M K a.1.1.2.1 hxa.2
      have hxKB : x ∈ frontier K.space := haB (closure_minimal sdiff_subset
        (a.1.1.1.finite_toSet.isCompact_convexHull ℝ).isClosed hxa.2)
      have hxQ : x ∈ closure (M.space \ K.space) := (hmeet.symm ▸ hxKB).2
      have havoid : compactDualResidualCell M K a.1.1.1 ⊆
          (interior (compactDualNeighborhood M K))ᶜ := by
        apply closure_minimal
        · exact fun _ hy hyi => hy.2 (interior_subset hyi)
        · exact isOpen_interior.isClosed_compl
      have hxN : x ∈ frontier (compactDualNeighborhood M K) :=
        ⟨subset_closure (compactDualVertexBall_subset_neighborhood M K o.1 hxa.1), havoid hxa.2⟩
      have hxO : x ∈ compactDualCutCell M K hKM (.outerFace o) := by
        rw [compactDualOuterFace_eq_inter_frontier_complement M K hM hK hKM hint o]
        exact ⟨⟨hxa.1, hxN⟩, hxQ⟩
      exact compactDualCutCell_outerFace_inter_base_subset_boundary M K hM hK hKM hint o
        ⟨hxO, hxK⟩
    · obtain ⟨q, hoq, hxq⟩ := mem_iUnion₂.mp hxQ
      have hqx := (compactDualOuterArc_eq_splitBoundary_inter_complement M K hM hK hKM hint q)
        ▸ hxq
      have hx := (compactDualCutBoundary_splitDisk_eq_inter_frontier M K hM hKM hint q.1)
        ▸ hqx.1
      have hve : v ∈ q.1.1 := hoq (hvs ▸ Finset.mem_singleton_self v)
      obtain ⟨u, hue, huv⟩ := Finset.exists_mem_ne
        (by rw [q.1.2.2.1]; omega : 1 < q.1.1.card) v
      have heL : q.1.1 ∈ L.faces := ⟨q.1.2.1, q.1.2.2.2⟩
      have hI := graphDualCell_space_inter_of_mem M L hLM hLcard heL hve hue huv.symm
      have hxV : x ∈ compactDualVertexBall M K o.1 := (hI.symm.subset hx.1).1
      have hxO : x ∈ compactDualCutCell M K hKM (.outerFace o) := by
        rw [compactDualOuterFace_eq_inter_frontier_complement M K hM hK hKM hint o]
        exact ⟨⟨hxV, hx.2⟩, hqx.2⟩
      rw [compactDualCutBoundary_outerFace_eq_inter M K hM hK hKM hint o]
      exact ⟨hxO, Or.inr (mem_iUnion.mpr ⟨q.1, hx.1⟩)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualOuterBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundedLabelUnion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

variable {Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe : Type u} {X : Type v}

theorem iUnion_section34BoundedLabel
    (f : Section34BoundedLabel Vx Tt Ed Fc Pa Ar Eg Mk Ov Oe → Set X) :
    (⋃ l, f l) =
      (⋃ v, f (.vertexBall v)) ∪ (⋃ t, f (.tetraBall t)) ∪
      (⋃ e, f (.splitDisk e)) ∪ (⋃ s, f (.faceDisk s)) ∪
      (⋃ x, f (.patch x)) ∪ (⋃ a, f (.faceArc a)) ∪
      (⋃ i, f (.edgeArc i)) ∪ (⋃ p, f (.markedPoint p)) ∪
      (⋃ o, f (.outerFace o)) ∪ (⋃ q, f (.outerArc q)) := by
  ext x
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨l, hl⟩
    cases l with
    | vertexBall a =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨a, hl⟩)))))))))
    | tetraBall a =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hl⟩))))))))
    | splitDisk a =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hl⟩)))))))
    | faceDisk a =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hl⟩))))))
    | patch a =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hl⟩)))))
    | faceArc a =>
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hl⟩))))
    | edgeArc a =>
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hl⟩)))
    | markedPoint a =>
      exact Or.inl (Or.inl (Or.inr ⟨a, hl⟩))
    | outerFace a =>
      exact Or.inl (Or.inr ⟨a, hl⟩)
    | outerArc a =>
      exact Or.inr ⟨a, hl⟩
  · rintro (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    all_goals obtain ⟨a, ha⟩ := h
    all_goals first
      | exact ⟨.vertexBall a, ha⟩
      | exact ⟨.tetraBall a, ha⟩
      | exact ⟨.splitDisk a, ha⟩
      | exact ⟨.faceDisk a, ha⟩
      | exact ⟨.patch a, ha⟩
      | exact ⟨.faceArc a, ha⟩
      | exact ⟨.edgeArc a, ha⟩
      | exact ⟨.markedPoint a, ha⟩
      | exact ⟨.outerFace a, ha⟩
      | exact ⟨.outerArc a, ha⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundedLabelUnion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFlagBoundary.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactDualCutBoundary_markedPoint_eq_empty
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (p : Section34CompactMarkIndex K K) :
    compactDualCutBoundary M K hKM (.markedPoint p) = ∅ := by
  obtain ⟨P, r, u, -, -, -, hbd⟩ := isPLCellOn_compactDualMarkedPoint M K hKM p
  rw [hbd, stdSimplexBoundary_zero, image_empty, image_empty]

theorem compactDualCutBoundary_eq_iUnion_step
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space)
    (l : Section34CompactLabelOf K K) :
    compactDualCutBoundary M K hKM l =
      ⋃ (m : Section34CompactLabelOf K K) (_ : Section34CompactCutStep m l),
        compactDualCutCell M K hKM m := by
  rw [iUnion_section34BoundedLabel]
  cases l with
  | vertexBall w =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_vertexBall_eq_union M K hM hK hKM hint w
  | tetraBall t =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_tetraBall_eq_union M K hKM hM t
  | splitDisk e =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_splitDisk_eq_union M K hM hK hKM hint e
  | faceDisk s =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_faceDisk_eq_iUnion_faceArc M K hKM s
  | patch x =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_patch_eq_union M K hKM x
  | faceArc a =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_faceArc_eq_iUnion_markedPoint M K hKM a
  | edgeArc i =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_edgeArc_eq_iUnion_markedPoint M K hKM i
  | markedPoint p =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_markedPoint_eq_empty M K hKM p
  | outerFace o =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_outerFace_eq_union M K hM hK hKM hint o
  | outerArc q =>
    simpa only [Section34CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_outerArc_eq_union M K hM hK hKM hint q

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFlagBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualCellRecognition.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLCellOn_compactDualCutCell
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space)
    (l : Section34CompactLabelOf K K) :
    IsPLCellOn (section34BoundedDim l) (compactDualCutCell M K hKM l)
      (compactDualCutBoundary M K hKM l) := by
  cases l with
  | vertexBall w => exact isPLCellOn_compactDualVertexBall M K hKM hM w
  | tetraBall t => exact isPLCellOn_compactDualTetraBall M K hKM t
  | splitDisk e => exact isPLCellOn_compactDualSplitDisk M K hKM hM e
  | faceDisk s => exact isPLCellOn_compactDualFaceDisk M K hKM s
  | patch x =>
    exact isPLCellOn_compactDualCutCell_of_isPLBall M K hKM (.patch x)
      (isPLBall_compactDualCutCell_patch M K hKM x)
  | faceArc a => exact isPLCellOn_compactDualFaceArc M K hKM a
  | edgeArc i => exact isPLCellOn_compactDualEdgeArc M K hKM i
  | markedPoint p => exact isPLCellOn_compactDualMarkedPoint M K hKM p
  | outerFace o =>
    exact isPLCellOn_compactDualCutCell_of_isPLBall M K hKM (.outerFace o)
      (isPLBall_compactDualCutCell_outerFace M K hM hK hKM hint o)
  | outerArc q =>
    exact isPLCellOn_compactDualCutCell_of_isPLBall M K hKM (.outerArc q)
      (isPLBall_compactDualCutCell_outerArc M K hM hK hKM hint q)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualCellRecognition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFlags.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactDualCutCell_flag_incidence
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space) :
    (∀ l, compactDualCutBoundary M K hKM l =
      ⋃ m ∈ section34Face (compactDualCutCell M K hKM) l \ {l},
        compactDualCutCell M K hKM m) ∧
    (∀ l m, compactDualCutCell M K hKM l ∩ compactDualCutCell M K hKM m =
      ⋃ k ∈ section34Face (compactDualCutCell M K hKM) l ∩
        section34Face (compactDualCutCell M K hKM) m, compactDualCutCell M K hKM k) ∧
    ∀ l m, compactDualCutCell M K hKM m ⊆ compactDualCutCell M K hKM l →
      m = l ∨ section34BoundedDim m < section34BoundedDim l := by
  have hbd := compactDualCutBoundary_eq_iUnion_step M K hKM hM hK hint
  have hcell := isPLCellOn_compactDualCutCell M K hKM hM hK hint
  have hstep (m l : Section34CompactLabelOf K K) (h : Section34CompactCutStep m l) :
      compactDualCutCell M K hKM m ⊆ compactDualCutBoundary M K hKM l := by
    rw [hbd l]
    exact subset_iUnion₂_of_subset m h subset_rfl
  exact boundary_inter_and_strict_of_disjoint_interiors section34CompactCutStep_dim_lt hstep
    (fun l => (hbd l).subset) (fun l => (hcell l).boundary_subset)
    (fun l => (hcell l).sdiff_boundary_nonempty)
    (compactDualCutCell_inter_subset_boundaries M K hM hK hKM hint hstep)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualFlags.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualCutFrame.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem section34CompactCutFrame_compactDual
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space) :
    Section34CompactCutFrame K.space K K (compactDualCutCell M K hKM)
      (compactDualCutBoundary M K hKM) := by
  have hfin : K.faces.Finite := (Set.toFinite M.faces).subset hKM
  let _ : Finite K.faces := hfin.to_subtype
  have hcell := isPLCellOn_compactDualCutCell M K hKM hM hK hint
  obtain ⟨hbd, hinter, hdim⟩ := compactDualCutCell_flag_incidence M K hKM hM hK hint
  have hres (s : Finset E3) :
      compactDualResidualCell M K s ⊆ convexHull ℝ (s : Set E3) :=
    closure_minimal sdiff_subset (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have havoidV (s : Finset E3) (hs : s ∈ K.faces) (w : Section34CompactVertexIndex K K)
      (hws : ¬ Section34Incident w.1 s) :
      compactDualResidualCell M K s ∩ compactDualVertexBall M K w = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxR, hxV⟩
    exact (eq_empty_iff_forall_notMem.mp
      (compactDualVertexBall_inter_convexHull_eq_empty M K hKM w hs hws)) x
      ⟨hxV, hres s hxR⟩
  have havoidE (s : Finset E3) (hs : s ∈ K.faces) (e : Section34CompactEdgeIndex K K)
      (hes : ¬ Section34Incident e.1 s) :
      compactDualResidualCell M K s ∩ compactDualSplitDisk M K hKM e = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxR, hxE⟩
    exact (eq_empty_iff_forall_notMem.mp
      (compactDualSplitDisk_inter_convexHull_eq_empty M K hKM e hs hes)) x
      ⟨hxE, hres s hxR⟩
  refine ⟨rfl, hfin, hfin, hK, IsSubdivision.refl K,
    IsCombinatorialManifoldWithBoundary.section34CompactLinkCondition hfin hK,
    hcell, hbd, hinter, hdim, ?_, compactDualCutCell_faceArc M K hKM,
    compactDualCutCell_markedPoint M K hKM, compactDualCutCell_patch M K hKM,
    compactDualCutCell_edgeArc M K hKM, compactDualCutCell_outerFace M K hKM hM,
    compactDualCutCell_outerArc M K hKM, compactDualCutCell_faceDisk M K hKM,
    compactDualCutCell_tetraBall M K hKM,
    (fun s w h => havoidV s.1 s.2.1 w h), (fun s e h => havoidE s.1 s.2.1 e h),
    (fun t w h => havoidV t.1 t.2.1 w h), (fun t e h => havoidE t.1 t.2.1 e h),
    compactDualCutCell_subset_top_cell M K hKM hK,
    compactVertexIndex_subset_vertexBall M K hKM,
    compactDualVertexBall_splitDisk_incidence M K hKM,
    compactDualSplitDisk_eq_inter_vertexBalls M K hKM,
    (fun t s h => compact_face_disk_subset_residual_ball s t h), ?_⟩
  · rw [← compactDualNeighborhood_eq_cutNeighborhood M K hKM]
    exact iUnion_compactDualCutCell M K hKM hK
  · intro s
    obtain ⟨t, ht, hst, htc⟩ := hK.exists_face_superset_card_eq s.2.1
    exact ⟨⟨t, ht, htc⟩, (Finset.coe_subset.mpr hst).trans (subset_convexHull ℝ _)⟩

theorem IsPLBall.exists_compactDualCutFrame {C V : Set E3}
    (hC : IsPLBall 3 C) (hV : IsOpen V) (hCV : C ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M K : Geometry.SimplicialComplex ℝ E3) (hKM : K.faces ⊆ M.faces),
      M.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 M ∧ M.space ⊆ V ∧
      C ⊆ interior M.space ∧ K.space = C ∧
      (∀ s ∈ M.faces, Metric.diam (convexHull ℝ (s : Set E3)) < δ) ∧
      Section34CompactCutFrame C K K (compactDualCutCell M K hKM)
        (compactDualCutBoundary M K hKM) := by
  obtain ⟨M, hMfin, hM, hMV, hint, hKC, hmesh⟩ :=
    hC.exists_collarTriangulation hV hCV hδ
  let _ : Finite M.faces := hMfin.to_subtype
  let K := restrict M C
  have hKM : K.faces ⊆ M.faces := restrict_faces_subset M C
  let _ : Finite K.faces := (hMfin.subset hKM).to_subtype
  have hKB : IsPLBall 3 K.space := hKC.symm ▸ hC
  have hK : IsCombinatorialManifoldWithBoundary 3 K :=
    hKB.isCombinatorialManifoldWithBoundary
  refine ⟨M, K, hKM, hMfin, hM, hMV, hint, hKC, hmesh, ?_⟩
  have hcut := section34CompactCutFrame_compactDual M K hKM hM hK (hKC.symm ▸ hint)
  have hKC' : K.space = C := hKC
  exact hKC' ▸ hcut

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDualCutFrame.lean ======
