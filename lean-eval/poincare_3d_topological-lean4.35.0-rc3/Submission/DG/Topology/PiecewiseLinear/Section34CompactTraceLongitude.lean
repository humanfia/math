-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingReturn.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingOperations.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceNonseparating.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceDegree.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceLongitude.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.OutermostCircleCrosscut
import Submission.DG.Topology.PiecewiseLinear.Section34CompactInnermostReturn
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTraceLocalization
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSeparatingTrace
import Submission.DG.Topology.PiecewiseLinear.TorusMeridianLongitude
import Submission.DG.Topology.PiecewiseLinear.Section34CompactMouthAvoidance

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingReturn.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}
  {H : Finset E3 → Set E3}
  {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_compact_vertex_return_arc_of_torus_disk
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fbl fblBd)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J Δ : Set E3}
    (hJ : IsPLSphere 1 J)
    (hJcomp : J ∈ section34CompactTraceComponents
      (section34CompactVertexBallImage src f₁) fblBd s)
    (hΔ : IsPLCellOn 2 Δ J)
    (hΔT : Δ ⊆ frontier (section34CompactFaceTorus
      (section34CompactVertexBallImage src f₁) s)) :
    ∃ (w : Section34CompactVertexIndex K K')
      (e : Section34CompactEdgeIndex K K') (B : Set E3) (η : ℝ → E3),
      IsPLHomeomorphOn η (Icc 0 1) B ∧
      B ⊆ J ∧
      B ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
      ({η 0, η 1} : Set E3) ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧
      B ∩ (⋃ e' : Section34CompactEdgeIndex K K',
        section34CompactSplitDiskImage src f₁ e') = {η 0, η 1} := by
  classical
  have hf₁ := hgraph.2.1
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  have hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
    obtain ⟨x, _, hxJ⟩ := hJcomp
    rw [← hxJ]
    exact connectedComponentIn_subset _ _
  let I := {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1}
  let G : I → Set E3 := fun e => section34CompactSplitDiskImage srcBd f₁ e.1
  have hG : ∀ i, IsPLSphere 1 (G i) :=
    fun i => (hcut.isPLCellOn_splitDiskImage hf₁ i.1).isPLSphere_one_of_two
  obtain ⟨q, hq, hqJ⟩ := hΔ.exists_isPLHomeomorphOn_stdSimplex
  have hγ : ∀ x ∈ J, ∀ e : Section34CompactEdgeIndex K K',
      x ∈ section34CompactSplitDiskImage src f₁ e →
        x ∈ section34CompactSplitDiskImage srcBd f₁ e := by
    intro x hx e hxe
    by_contra hxγ
    exact (hJT hx).2.2 (hcut.splitDiskImage_sdiff_subset_interior hf₁ e ⟨hxe, hxγ⟩)
  have hinc : ∀ x ∈ J, ∀ e : Section34CompactEdgeIndex K K',
      x ∈ section34CompactSplitDiskImage src f₁ e → Section34Incident e.1 s.1 := by
    intro x hx e hxe
    by_contra he
    exact Set.disjoint_left.mp (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ s e he)
      ((hinv.1 s).boundary_subset (hJT hx).1) hxe
  have hmeet : (J ∩ ⋃ i, G i).Nonempty := by
    by_contra hempty
    have hJE : ∀ e : Section34CompactEdgeIndex K K',
        Disjoint J (section34CompactSplitDiskImage src f₁ e) := by
      intro e
      apply Set.disjoint_left.mpr
      intro x hx hxe
      exact hempty ⟨x, hx, mem_iUnion.mpr ⟨⟨e, hinc x hx e hxe⟩, hγ x hx e hxe⟩⟩
    have hN : IsClosed (⋃ w, section34CompactVertexBallImage src f₁ w) :=
      isClosed_iUnion_of_finite fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed
    obtain ⟨w, hw⟩ := hcut.exists_vertex_ball_of_connected_avoiding_split_disks hf₁ hJ.isConnected
      (fun x hx => hN.frontier_subset (hJT hx).2) hJE
    exact hinv.not_circle_subset_vertexBall_of_no_compression hcut hgraph hnc s w hJ
      (fun x hx => (hJT hx).1) (fun x hx => (hJT hx).2) hw
  have hGΘ : ∀ i, G i ⊆ frontier
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
    intro i x hx
    exact ((hcut.splitDiskImage_faceTorus_boundary hf₁ s i.1 i.2).2.1.symm.subset hx).1
  have hno : ∀ i, ¬ G i ⊆ Δ := by
    intro i hi
    obtain ⟨D, r, hr, hDΔ, hrG⟩ := hq.exists_disk_subset_of_circle_subset (hG i) hi
    exact (hcut.splitDiskBoundary_is_essential hf₁ s i.1 i.2).2
      ⟨D, r, hr, hDΔ.trans hΔT, hrG.symm⟩
  have hGdis : Pairwise fun i j => Disjoint (G i) (G j) := by
    intro i j hij
    exact (hcut.disjoint_splitDiskImage hf₁ (fun heq => hij (Subtype.ext heq))).mono
      (hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset
      (hcut.isPLCellOn_splitDiskImage hf₁ j.1).boundary_subset
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  obtain ⟨L, hLfin, hL, -, hLΘ⟩ := hT.isPLTorus_frontier.exists_combinatorial_triangulation
  have : Finite L.faces := hLfin.to_subtype
  obtain ⟨-, -, -, -, -, -, -, hfinite, -⟩ := id hinv
  have hfin : (J ∩ ⋃ i, G i).Finite := (hfinite s).subset (by
    rintro x ⟨hxJ, hxG⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxG
    exact ⟨(hJT hxJ).1, mem_iUnion.mpr ⟨i.1, hxi⟩⟩)
  have hcross : ∀ i, ∀ x ∈ J ∩ G i, HasPLCurveCrossingOnAt L.space J (G i) x := by
    intro i x hx
    rw [hLΘ]
    exact hinv.curve_crossing_on_face_torus hcut hf₁ s hJ hJT i.1 hx
  obtain ⟨i, B, η, hη, hBJ, hends, hBG⟩ :=
    exists_boundary_arc_avoiding_disjoint_circles L hL hq hqJ.symm
      (hΔT.trans hLΘ.symm.subset) hG (fun i => (hGΘ i).trans hLΘ.symm.subset)
      hGdis hfin hno hcross hmeet
  have hBE : B ∩ (⋃ e, section34CompactSplitDiskImage src f₁ e) = {η 0, η 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxE⟩
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hxE
      exact hBG.subset ⟨hxB, mem_iUnion.mpr
        ⟨⟨e, hinc x (hBJ hxB) e hxe⟩, hγ x (hBJ hxB) e hxe⟩⟩
    · intro x hx
      exact ⟨(pair_subset (hη.bijOn.mapsTo (by norm_num))
        (hη.bijOn.mapsTo (by norm_num))) hx,
        mem_iUnion.mpr ⟨i.1, (hcut.isPLCellOn_splitDiskImage hf₁ i.1).boundary_subset (hends hx)⟩⟩
  obtain ⟨w, hw⟩ := hcut.exists_vertex_boundary_of_arc_avoiding_split_disks hf₁ hη
    (fun x hx => (hJT (hBJ hx)).2) (by
      intro e
      apply Set.disjoint_left.mpr
      rintro x ⟨hxB, hxends⟩ hxe
      exact hxends (hBE.subset ⟨hxB, mem_iUnion.mpr ⟨e, hxe⟩⟩))
  exact ⟨w, i.1, B, η, hη, hBJ, hw, hends, hBE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingReturn.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingOperations.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}
  {H : Finset E3 → Set E3}
  {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_admissible_operation_of_separating_trace
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fbl fblBd)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJcomp : J ∈ section34CompactTraceComponents
      (section34CompactVertexBallImage src f₁) fblBd s)
    (hsep : ¬ IsPreconnected
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) \ J)) :
    ∃ t : Section34CompactSimplexIndex K 3,
      Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
        (section34CompactSplitDiskImage src f₁) fbl fblBd t ∨
      Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
        (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fblBd t := by
  classical
  by_cases hcomp : ∃ t, Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁) fbl fblBd t
  · obtain ⟨t, ht⟩ := hcomp
    exact ⟨t, Or.inl ht⟩
  have hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t :=
    fun t ht => hcomp ⟨t, ht⟩
  have hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
    obtain ⟨x, _, hxJ⟩ := hJcomp
    rw [← hxJ]
    exact connectedComponentIn_subset _ _
  have hJΘ : J ⊆ frontier
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :=
    fun x hx => ((hinv.inter_frontier_faceTorus_eq hcut hgraph.2.1 s).symm.subset (hJT hx)).2
  obtain ⟨_, _, _, _, _, _, _, _, hnest, _⟩ := id hgraph
  obtain ⟨_, _, _, _, hT, _⟩ := hnest s
  obtain ⟨Δ, q, hq, hΔT, hqJ⟩ :=
    hT.isPLTorus_frontier.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hJ hJΘ hsep
  have hΔ : IsPLCellOn 2 Δ J := by
    rw [hqJ]
    exact isPLCellOn_id_of_isPLBall hq
  obtain ⟨w, e, B, η, hη, hBJ, hBS, hends, hmeet⟩ :=
    exists_compact_vertex_return_arc_of_torus_disk hcut hgraph hinv hnc s hJ hJcomp hΔ hΔT
  obtain ⟨t, ht⟩ := exists_admissible_bigon_of_returning_arc hinv hcut hgraph hnc s w e hη
    (fun x hx => (hJT (hBJ hx)).1) hBS hends hmeet
  exact ⟨t, Or.inr ht⟩

theorem Section34CompactFaceBallInvariants.trace_circle_nonseparating_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJcomp : J ∈ section34CompactTraceComponents
      (section34CompactVertexBallImage src f₁) fblBd s) :
    IsPreconnected
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) \ J) := by
  by_contra hsep
  obtain ⟨t, ht | ht⟩ :=
    exists_admissible_operation_of_separating_trace hcut hgraph hinv s hJ hJcomp hsep
  · exact hnc t ht
  · exact hnb t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingOperations.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceNonseparating.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactFaceBallInvariants.trace_circle_mem_components
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    J ∈ section34CompactTraceComponents (section34CompactVertexBallImage src f₁) fblBd s := by
  obtain ⟨ι, hι, F, hF, hdis, htrace, -⟩ :=
    exists_finite_trace_circles_of_crossings hcut hf₁ hinv s
  have : Finite ι := hι
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hJrange : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJT.trans htrace.subset⟩
  obtain ⟨x, hx⟩ := hJ.nonempty
  have hxT := hJT hx
  have hcover : connectedComponentIn
      (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) x ⊆
        ⋃₀ range F := by
    simpa only [sUnion_range, ← htrace] using connectedComponentIn_subset
      (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) x
  obtain ⟨A, ⟨hA, hsub⟩, -⟩ :=
    existsUnique_subset_of_isConnected_of_finite_closed_partition
      (isConnected_connectedComponentIn_iff.mpr hxT) (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact (hF i).isPolyhedron.isClosed) hpair hcover
  have hAJ : A = J := by
    by_contra hne
    exact Set.disjoint_left.mp (hpair hA hJrange hne)
      (hsub (mem_connectedComponentIn hxT)) hx
  refine ⟨x, hxT, Subset.antisymm ?_ ?_⟩
  · rwa [hAJ] at hsub
  · exact hJ.isConnected.isPreconnected.subset_connectedComponentIn hx hJT

theorem Section34CompactFaceBallInvariants.trace_circle_nonseparating_of_subset_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    IsPreconnected
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) \ J) := by
  exact hinv.trace_circle_nonseparating_of_no_operation hcut hgraph hnc hnb s hJ
    (hinv.trace_circle_mem_components hcut hgraph.2.1 s hJ hJT)

theorem Section34CompactFaceBallInvariants.trace_circle_homologyMap_ne_zero_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hsub : J ⊆ section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :
    integralSingularHomologyMap 1
      (⟨inclusion hsub, continuous_inclusion hsub⟩ :
        C(J, section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) ≠ 0 := by
  have hnonsep :=
    hinv.trace_circle_nonseparating_of_subset_of_no_operation hcut hgraph hnc hnb s hJ hJT
  obtain ⟨n, F, -, hF, hdis, hFN, hFΘ, hcarry, -⟩ :=
    exists_positive_finite_compact_trace_circles hcut hgraph hinv s
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hJrange : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJT.trans hFN.subset⟩
  obtain ⟨i, rfl⟩ := hJrange
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  have hFsub : ∀ k, F k ⊆
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
    intro k x hx
    exact (hFΘ.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)).2
  intro hzero
  exact trace_circle_separates_of_zero_homology_image hT hF hFsub hdis hcarry i hsub hzero
    hnonsep

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceNonseparating.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceDegree.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

namespace Section34CompactFaceBallInvariants

theorem trace_circle_carriesFirstHomologyOnto_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    CarriesFirstHomologyOnto J
      (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  have hnonsep :=
    hinv.trace_circle_nonseparating_of_subset_of_no_operation hcut hgraph hnc hnb s hJ hJT
  obtain ⟨n, F, -, hF, hdis, hFN, hFΘ, hcarry, -⟩ :=
    exists_positive_finite_compact_trace_circles hcut hgraph hinv s
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hJrange : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJT.trans hFN.subset⟩
  obtain ⟨i, rfl⟩ := hJrange
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  have hFsub : ∀ k, F k ⊆
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
    intro k x hx
    exact (hFΘ.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)).2
  exact carriesFirstHomologyOnto_trace_circle_of_isPreconnected
    hT hF hFsub hdis hcarry i hnonsep

theorem trace_circle_exists_primitive_homology_coordinates_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    ∃ (hsub : J ⊆ section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)
      (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
      (eT : integralSingularHomology 1
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ≃ₗ[ℤ] ℤ),
      eT (integralSingularHomologyMap 1
          (⟨inclusion hsub, continuous_inclusion hsub⟩ :
            C(J, section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
          (eJ.symm 1)) = 1 ∨
        eT (integralSingularHomologyMap 1
          (⟨inclusion hsub, continuous_inclusion hsub⟩ :
            C(J, section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
          (eJ.symm 1)) = -1 := by
  have hcarry :=
    hinv.trace_circle_carriesFirstHomologyOnto_of_no_operation hcut hgraph hnc hnb s hJ hJT
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  obtain ⟨eJ, eT, hdegree⟩ := hJ.exists_primitive_homology_coordinates hT.1 hcarry
  exact ⟨hcarry.1, eJ, eT, hdegree⟩

end Section34CompactFaceBallInvariants

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceDegree.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceLongitude.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

namespace Section34CompactFaceBallInvariants

theorem exists_primitive_marked_meridian_coordinates_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    ∃ (M Q : Set E3) (f : E3 × E3 → E3)
      (hf : IsPLHomeomorphOn f (M ×ˢ Q)
        (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)))
      (p : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1} → Q)
      (hJΘ : J ⊆ frontier
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
      (eJ : integralSingularHomology 1 J ≃ₗ[ℤ] ℤ)
      (eQ : integralSingularHomology 1 Q ≃ₗ[ℤ] ℤ),
      IsPLSphere 1 M ∧ IsPLSphere 1 Q ∧ Function.Injective p ∧
        (∀ e, section34CompactSplitDiskImage srcBd f₁ e.1 =
          f '' (M ×ˢ {(p e : E3)})) ∧
        let φ := (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
        let ρ := ContinuousMap.snd.comp ((φ.symm : C(_, M × Q)).comp
          (⟨inclusion hJΘ, continuous_inclusion hJΘ⟩ : C(J, _)))
        (∀ x : J, Function.Surjective (FundamentalGroup.map ρ x)) ∧
          (eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = 1 ∨
            eQ (integralSingularHomologyMap 1 ρ (eJ.symm 1)) = -1) := by
  obtain ⟨M, Q, f, p, hM, hQ, hf, hp, hpinj, hmarked, hdisks⟩ :=
    split_disks_form_marked_meridian_system hcut hgraph s
  let T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  have hJΘ : J ⊆ frontier T := by
    intro x hx
    exact ((hinv.inter_frontier_faceTorus_eq hcut hgraph.2.1 s).symm.subset (hJT hx)).2
  let φ : (M × Q) ≃ₜ frontier T :=
    (Homeomorph.Set.prod M Q).symm.trans hf.homeomorph
  let p' : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1} → Q :=
    fun e => ⟨p e, hp e⟩
  have hp'inj : Function.Injective p' := by
    intro a b hab
    exact hpinj (congrArg Subtype.val hab)
  obtain ⟨n, v, -, hv, -⟩ := exists_cycle_order_compact_face_vertex_balls hcut hgraph.2.1 s
  have hv0 := (hv (v 0)).mpr ⟨0, rfl⟩
  obtain ⟨e, _, _, he, _, _⟩ :=
    exists_section34CompactEdgeIndex_pair_of_incident hcut.2.2.2.2.1 hcut.2.2.1 s (v 0) hv0
  let i : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1} := ⟨e, he⟩
  let D := section34CompactSplitDiskImage src f₁ e
  have hcell := hcut.isPLCellOn_splitDiskImage hgraph.2.1 e
  obtain ⟨r, hr, -⟩ := hcell.exists_isPLHomeomorphOn_stdSimplex
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hDT : D ⊆ T := (hdisks i).1
  have hfiber : ∀ m : M, (φ (m, p' i) : E3) ∈ D := by
    intro m
    apply hcell.boundary_subset
    rw [hmarked i]
    exact ⟨((m : E3), p i), ⟨m.property, rfl⟩, rfl⟩
  have hcarry :=
    hinv.trace_circle_carriesFirstHomologyOnto_of_no_operation hcut hgraph hnc hnb s hJ hJT
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  obtain ⟨eJ, eQ, hdegree⟩ := exists_primitive_longitude_coordinates_of_meridian_disk
    hT.1 hJ hQ φ hJΘ hcarry hD hDT (p' i) hfiber
  refine ⟨M, Q, f, hf, p', hJΘ, eJ, eQ, hM, hQ, hp'inj, hmarked, ?_⟩
  exact ⟨fun x => surjective_longitude_fundamentalGroup_of_meridian_disk
    hT.1 hJ hQ φ hJΘ hcarry hD hDT (p' i) hfiber x, hdegree⟩

end Section34CompactFaceBallInvariants

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceLongitude.lean ======
