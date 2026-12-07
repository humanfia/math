-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BallUnionBoundarySurface.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexOperations.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCrossing.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPolygonFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPuncturedSphere.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactReturnDisks.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceFamily.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeamArcSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundarySurface.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactReturnDiskDescent.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactInnermostReturn.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.BallUnionFrontier
import Submission.DG.Topology.PiecewiseLinear.ExistsGeneralPositionSolidTorusRelative
import Submission.DG.Topology.PiecewiseLinear.LocalSurfaceLink
import Submission.DG.Topology.PiecewiseLinear.LocalInnermostDisk
import Submission.DG.Topology.PiecewiseLinear.Section34CompactMouthAvoidance
import Submission.DG.Topology.PiecewiseLinear.TorusDisjointCircleFilling
import Submission.DG.Topology.PiecewiseLinear.Section34CompactPuncturedLink
import Submission.DG.Topology.PiecewiseLinear.DiskCrosscutPair
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSeparatingTrace
import Submission.DG.Topology.PiecewiseLinear.CrossingBallSeam
import Submission.DG.Topology.PiecewiseLinear.OutermostCircleCrosscut
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTargetCells
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskSeparation
import Submission.DG.Topology.Connected.FinitePartition
import Submission.DG.Topology.PiecewiseLinear.CircleClosedCover
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskContainment

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallUnionBoundarySurface.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_combinatorial_surface_frontier_iUnion {ι : Type*} [Finite ι] {B : ι → Set E3}
    (hB : ∀ i, IsPLBall 3 (B i))
    (hD : ∀ i j, i ≠ j → (B i ∩ B j).Nonempty →
      IsPLBall 2 (B i ∩ B j) ∧ B i ∩ B j ⊆ frontier (B i))
    (h3 : ∀ i j k, i ≠ j → k ≠ i → k ≠ j → Disjoint (B i ∩ B j) (B k)) :
    ∃ L : Geometry.SimplicialComplex ℝ E3, L.faces.Finite ∧
      IsCombinatorialManifold 2 L ∧ L.space = frontier (⋃ i, B i) := by
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  have hP : IsPolyhedron (⋃ i, B i) := IsPolyhedron.iUnion fun i => (hB i).isPolyhedron
  obtain ⟨L, hLfin, hLspace⟩ := hP.frontier.exists_simplicialComplex
  have : Finite L.faces := hLfin.to_subtype
  refine ⟨L, hLfin, ?_, hLspace⟩
  intro v hv
  have hvL : v ∈ L.space := L.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
  have hvF := hLspace.subset hvL
  obtain ⟨O, hO, hvO, S, hS, hOS⟩ :=
    exists_isOpen_inter_frontier_iUnion_eq_isPLSphere hB hD h3 hvF
  have hvS : v ∈ S := (hOS.subset ⟨hvO, hvF⟩).2
  obtain ⟨W, hW, hvW, U, hU, ⟨ψ⟩⟩ := exists_isOpen_inter_homeomorph_of_inter_eq hO hOS hvO
    (hS.exists_isOpen_inter_homeomorph_of_two hvS)
  apply isPLSphere_one_geometricLink_of_homeomorph L hU ψ hv
  filter_upwards [hW.mem_nhds hvW] with y hy
  rw [hLspace]
  exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallUnionBoundarySurface.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexOperations.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactCutFrame.frontier_eventually_eq_vertexBallBoundary
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (w : Section34CompactVertexIndex K K') {x : E3}
    (hxw : x ∈ section34CompactVertexBallImage src f₁ w)
    (hxE : ∀ e : Section34CompactEdgeIndex K K', x ∉ section34CompactSplitDiskImage src f₁ e) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ v, section34CompactVertexBallImage src f₁ v) ↔
      y ∈ section34CompactVertexBallImage srcBd f₁ w := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  have hloc := eventually_mem_frontier_iUnion_iff_pair
    (fun v => (hcut.isPLCellOn_vertexBallImage hf₁ v).isCompact.isClosed)
    (i := w) (j := w) (x := x) (by
      intro v hvw _ hxv
      obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ hvw hxv hxw
      exact hxE e hxe)
  simpa only [union_self, ← (hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier] using hloc

theorem exists_compact_compression_of_vertex_trace_circle
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v)) :
    ∃ t : Section34CompactSimplexIndex K 3,
      Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
        (section34CompactSplitDiskImage src f₁) fbl fblBd t := by
  classical
  have := finite_section34CompactSimplexIndex hcut.2.1 3
  have hf₁ := hgraph.2.1
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hS : IsPLSphere 2 (section34CompactVertexBallImage srcBd f₁ w) := by
    rw [hV.boundary_eq_frontier]
    exact hV.isPLBall_three.isPLSphere_frontier
  let T := frontier (⋃ v, section34CompactVertexBallImage src f₁ v)
  obtain ⟨D₀, q₀, hq₀, hq₀J, hD₀S, hD₀E⟩ :=
    exists_vertex_disk_avoiding_all_split_disks hinv hcut hgraph s w hJ hJP hJV hJN
  have hlocal : ∀ x ∈ D₀, ∀ᶠ y in 𝓝 x, y ∈ T ↔
      y ∈ section34CompactVertexBallImage srcBd f₁ w := by
    intro x hx
    exact hcut.frontier_eventually_eq_vertexBallBoundary hf₁ w (hV.boundary_subset (hD₀S hx))
      fun e hxe => Set.disjoint_left.mp (hD₀E e) hx hxe
  have hD₀T : D₀ ⊆ T := fun x hx => (hlocal x hx).self_of_nhds.mpr (hD₀S hx)
  have hfamily : ∀ t : Section34CompactSimplexIndex K 3,
      ∃ (n : ℕ) (F : Fin n → Set E3), (∀ i, IsPLSphere 1 (F i)) ∧
        (Pairwise fun i j => Disjoint (F i) (F j)) ∧ fblBd t ∩ T = ⋃ i, F i := by
    intro t
    obtain ⟨n, F, -, hF, hdis, htrace, -⟩ :=
      exists_positive_finite_compact_trace_circles hcut hgraph hinv t
    exact ⟨n, F, hF, hdis, htrace⟩
  choose r F hF hdis htrace using hfamily
  let I := Σ t : Section34CompactSimplexIndex K 3, Fin (r t)
  let G : I → Set E3 := fun i => F i.1 i.2
  have hG : ∀ i, IsPLSphere 1 (G i) := fun i => hF i.1 i.2
  have hGP : ∀ i, G i ⊆ fblBd i.1 := fun i x hx =>
    (htrace i.1).symm.subset (mem_iUnion.mpr ⟨i.2, hx⟩) |>.1
  have hGT : ∀ i, G i ⊆ T := fun i x hx =>
    (htrace i.1).symm.subset (mem_iUnion.mpr ⟨i.2, hx⟩) |>.2
  have hGdis : Pairwise fun i j => Disjoint (G i) (G j) := by
    rintro ⟨t, i⟩ ⟨u, j⟩ hne
    by_cases htu : t = u
    · subst u
      exact hdis t (fun hij => hne (by cases hij; rfl))
    · apply Set.disjoint_left.mpr
      intro x hxi hxj
      exact (hGT ⟨t, i⟩ hxi).2
        (hinv.2.2.2.1 t u htu
          ⟨(hinv.1 t).boundary_subset (hGP ⟨t, i⟩ hxi),
            (hinv.1 u).boundary_subset (hGP ⟨u, j⟩ hxj)⟩)
  have hJU : J ⊆ ⋃ i, G i := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp ((htrace s).subset ⟨hJP hx, hJN hx⟩)
    exact mem_iUnion.mpr ⟨⟨s, i⟩, hxi⟩
  have hpair : (range G).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hGdis (fun hij => hne (congrArg G hij))
  have hmem : J ∈ range G :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range G)
      (by rintro _ ⟨i, rfl⟩; exact hG i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJU⟩
  obtain ⟨i₀, hi₀⟩ := hmem
  obtain ⟨i, D, q, hq, hDD₀, hqG, hclean⟩ :=
    hS.exists_innermost_disk_subset_of_eventually_eq hq₀ hD₀S hlocal hG hGT hGdis i₀
      (hq₀J.trans hi₀.symm)
  have hDT : D ⊆ T := hDD₀.trans hD₀T
  have hGD : G i ⊆ D := by
    rw [← hqG, ← hq.image_eq]
    exact image_mono fun x hx => hx.1
  have hDG : D ∩ fblBd i.1 = G i := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxP⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp ((htrace i.1).subset ⟨hxP, hDT hxD⟩)
      by_cases hji : (⟨i.1, j⟩ : I) = i
      · exact hji ▸ hxj
      · exact (Set.disjoint_left.mp (hclean ⟨i.1, j⟩ hji) hxD hxj).elim
    · exact fun x hx => ⟨hGD hx, hGP i hx⟩
  have hball : ∀ t : Section34CompactSimplexIndex K 3, t ≠ i.1 → Disjoint D (fbl t) := by
    intro t hti
    have hbd : Disjoint D (fblBd t) := by
      apply Set.disjoint_left.mpr
      intro x hxD hxP
      obtain ⟨j, hxj⟩ := mem_iUnion.mp ((htrace t).subset ⟨hxP, hDT hxD⟩)
      exact Set.disjoint_left.mp (hclean ⟨t, j⟩ (fun heq => hti (congrArg Sigma.fst heq))) hxD hxj
    have hfr : Disjoint D (frontier (fbl t)ᶜ) := by
      rw [frontier_compl, ← (hinv.1 t).boundary_eq_frontier]
      exact hbd
    obtain ⟨x, hx⟩ := (hG i).nonempty
    have hnot : x ∉ fbl t := fun hxt => (hGT i hx).2
      (hinv.2.2.2.1 i.1 t hti.symm ⟨(hinv.1 i.1).boundary_subset (hGP i hx), hxt⟩)
    have hsub : D ⊆ (fbl t)ᶜ := IsPreconnected.subset_of_disjoint_frontier
      (show IsPLBall 2 D from ⟨q, hq⟩).isConnected.isPreconnected ⟨x, hGD hx, hnot⟩ hfr
    exact Set.disjoint_left.mpr fun y hy hyt => hsub hy hyt
  refine ⟨i.1, w, D, G i, ?_, hDD₀.trans hD₀S, hGP i, hDG, ?_, ?_⟩
  · rw [← hqG]
    exact isPLCellOn_id_of_isPLBall hq
  · exact fun e => (hD₀E e).mono_left hDD₀
  · exact fun t hti => (hball t hti).mono_left sdiff_subset

theorem Section34CompactFaceBallInvariants.not_circle_subset_vertexBall_of_no_compression
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t : Section34CompactSimplexIndex K 3,
      ¬ Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
        (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v)) :
    ¬ J ⊆ section34CompactVertexBallImage src f₁ w := by
  intro hJV
  obtain ⟨t, ht⟩ := exists_compact_compression_of_vertex_trace_circle
    hinv hcut hgraph s w hJ hJP hJV hJN
  exact hnc t ht
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexOperations.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCrossing.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactFaceBallInvariants.curve_crossing_trace_circle
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (e : Section34CompactEdgeIndex K K') {x : E3}
    (hx : x ∈ J ∩ section34CompactSplitDiskImage srcBd f₁ e) :
    HasPLCurveCrossingOnAt (frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
      J (section34CompactSplitDiskImage srcBd f₁ e) x := by
  obtain ⟨ι, hι, F, hF, hdis, htrace, -⟩ :=
    exists_finite_trace_circles_of_crossings hcut hf₁ hinv s
  have : Finite ι := hι
  have hloc := eventually_trace_eq_circle hF hdis hJ (hJT.trans htrace.subset) hx.1
  rw [← htrace] at hloc
  obtain ⟨-, -, -, -, -, hc, -⟩ := id hinv
  have hc' : HasPLCurveCrossingOnAt
      (frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
      (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
      (section34CompactSplitDiskImage srcBd f₁ e) x := hc s e x ⟨(hJT hx.1).1, hx.2⟩
  exact hc'.congr
    (Filter.Eventually.of_forall fun _ => Iff.rfl) hloc
    (Filter.Eventually.of_forall fun _ => Iff.rfl)

theorem Section34CompactFaceBallInvariants.eventually_frontier_face_torus_eq
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : Section34CompactSimplexIndex K 3) {x : E3} (hx : x ∈ fblBd s) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) ↔
      y ∈ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  let O := (⋃ w ∈ {w : Section34CompactVertexIndex K K' | ¬ Section34Incident w.1 s.1},
    section34CompactVertexBallImage src f₁ w)ᶜ
  have hO : IsOpen O := ((Set.toFinite _).isClosed_biUnion fun w _ =>
    (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed).isOpen_compl
  have hxO : x ∈ O := by
    intro hbad
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hbad
    exact Set.notMem_empty x (hinv.2.2.1 s w hw ▸ ⟨(hinv.1 s).boundary_subset hx, hxw⟩)
  have hNO : (⋃ w, section34CompactVertexBallImage src f₁ w) ∩ O =
      section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s ∩ O := by
    ext y
    constructor
    · rintro ⟨hy, hyO⟩
      obtain ⟨w, hyw⟩ := mem_iUnion.mp hy
      by_cases hw : Section34Incident w.1 s.1
      · exact ⟨mem_iUnion₂.mpr ⟨⟨(s, w), hw⟩, rfl, hyw⟩, hyO⟩
      · exact (hyO (mem_iUnion₂.mpr ⟨w, hw, hyw⟩)).elim
    · rintro ⟨hy, hyO⟩
      obtain ⟨a, -, hya⟩ := mem_iUnion₂.mp hy
      exact ⟨mem_iUnion.mpr ⟨a.1.2, hya⟩, hyO⟩
  have hfr : frontier (⋃ w, section34CompactVertexBallImage src f₁ w) ∩ O =
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∩ O := by
    rw [← frontier_inter_open_inter hO, hNO, frontier_inter_open_inter hO]
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact ⟨fun h => (hfr.subset ⟨h, hy⟩).1, fun h => (hfr.symm.subset ⟨h, hy⟩).1⟩

theorem Section34CompactFaceBallInvariants.curve_crossing_on_face_torus
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : Section34CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (e : Section34CompactEdgeIndex K K') {x : E3}
    (hx : x ∈ J ∩ section34CompactSplitDiskImage srcBd f₁ e) :
    HasPLCurveCrossingOnAt
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
      J (section34CompactSplitDiskImage srcBd f₁ e) x := by
  exact (hinv.curve_crossing_trace_circle hcut hf₁ s hJ hJT e hx).congr
    (hinv.eventually_frontier_face_torus_eq hcut hf₁ s (hJT hx.1).1)
    (Filter.Eventually.of_forall fun _ => Iff.rfl) (Filter.Eventually.of_forall fun _ => Iff.rfl)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCrossing.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPolygonFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_vertex_disk_of_disjoint_face_trace
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (t : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (hwt : Section34Incident w.1 t.1) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
    (hJP : Disjoint J (fblBd t))
    (hJγ : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 →
      Disjoint J (section34CompactSplitDiskImage srcBd f₁ e)) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = J ∧
        D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
        ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 →
          Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  let T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t
  have hVT : section34CompactVertexBallImage src f₁ w ⊆ T :=
    fun x hx => mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hx⟩
  have hTN : T ⊆ ⋃ v, section34CompactVertexBallImage src f₁ v := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  have hJΘ : J ⊆ frontier T := fun x hx =>
    ⟨subset_closure (hVT (hJV hx)), fun hi => (hJN hx).2 (interior_mono hTN hi)⟩
  obtain ⟨-, hf₁, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest t
  obtain ⟨n, F, -, hF, hdis, -, htrace, hcarry, -⟩ :=
    exists_positive_finite_compact_trace_circles hcut hgraph hinv t
  have hFT : ∀ i, F i ⊆ frontier T := fun i x hx =>
    (htrace.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).2
  have hJF : ∀ i, Disjoint J (F i) := fun i => hJP.mono_right fun x hx =>
    (htrace.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hnull := (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three.nullhomotopic_inclusion
    hJV hVT
  obtain ⟨D, q, hq, hDT, hqJ⟩ := exists_disk_of_nullhomotopic_circle_disjoint_carrier
    hT hF hFT hdis hcarry hJ hJΘ hJF hnull
  obtain ⟨hDS, hDE⟩ := hcut.disk_subset_vertexBall_of_boundary_subset hgraph t w hwt hq hDT
    (by rwa [← hqJ]) (by simpa only [← hqJ] using hJγ)
  exact ⟨D, q, hq, hqJ.symm, hDS, hDE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPolygonFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPuncturedSphere.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactFaceBallInvariants.disjoint_splitDiskImage_of_not_incident
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : Section34CompactSimplexIndex K 3) (e : Section34CompactEdgeIndex K K')
    (he : ¬ Section34Incident e.1 s.1) :
    Disjoint (fbl s) (section34CompactSplitDiskImage src f₁ e) := by
  apply Set.disjoint_left.mpr
  intro x hxP hxE
  obtain ⟨a, b, -, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hinc : ∀ w : Section34CompactVertexIndex K K',
      x ∈ section34CompactVertexBallImage src f₁ w → Section34Incident w.1 s.1 := by
    intro w hxw
    by_contra hnot
    exact Set.notMem_empty x (hinv.2.2.1 s w hnot ▸ ⟨hxP, hxw⟩)
  apply he
  change (e.1 : Set E3) ⊆ convexHull ℝ (s.1 : Set E3)
  rw [heab]
  exact union_subset (hinc a (heq.subset hxE).1) (hinc b (heq.subset hxE).2)

theorem Section34CompactCutFrame.splitDiskBoundary_subset_frontier_vertexBallImages
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src)) (e : Section34CompactEdgeIndex K K') :
    section34CompactSplitDiskImage srcBd f₁ e ⊆
      frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  obtain ⟨a, b, -, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hV : ∀ w, IsPLBall 3 (section34CompactVertexBallImage src f₁ w) :=
    fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three
  have hcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  obtain ⟨q, hq, -⟩ := hcell.exists_isPLHomeomorphOn_stdSimplex
  have hD : IsPLBall 2 (section34CompactVertexBallImage src f₁ a ∩
      section34CompactVertexBallImage src f₁ b) := ⟨q, heq ▸ hq⟩
  have hDa : section34CompactSplitDiskImage src f₁ e ⊆
      frontier (section34CompactVertexBallImage src f₁ a) := by
    rw [heq]
    exact (hV b).inter_subset_frontier_of_isPLBall hD (by decide)
  have hfr := boundary_subset_frontier_union_of_inter_eq (hV a) (hV b) hcell heq.symm hDa
  intro x hx
  have hxE := hcell.boundary_subset hx
  have hloc := eventually_mem_frontier_iUnion_iff_pair (fun w => (hV w).isPolyhedron.isClosed)
    (i := a) (j := b) (x := x) (by
      intro w hwa hwb hxw
      rcases eq_or_eq_of_section34CompactVertexIndex_subset e heab
        (hcut.subset_of_mem_splitDiskImage hf₁ hxE hxw) with hw | hw
      · exact hwa hw
      · exact hwb hw)
  exact hloc.self_of_nhds.mpr (hfr hx)

theorem exists_connected_set_containing_other_split_disks
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (e₀ : Section34CompactEdgeIndex K K') (hwe₀ : w.1 ⊆ e₀.1)
    (he₀s : Section34Incident e₀.1 s.1) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
    (hJP : J ⊆ fblBd s ∪ section34CompactSplitDiskImage srcBd f₁ e₀)
    (hJE : ∀ e : Section34CompactEdgeIndex K K', e ≠ e₀ →
      Disjoint J (section34CompactSplitDiskImage src f₁ e)) :
    ∃ Y : Set E3, IsConnected Y ∧ Y ⊆ section34CompactVertexBallImage srcBd f₁ w \ J ∧
      ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → e ≠ e₀ →
        section34CompactSplitDiskImage src f₁ e ⊆ Y := by
  classical
  have hf₁ := hgraph.2.1
  have hcell := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hS : IsPLSphere 2 (section34CompactVertexBallImage srcBd f₁ w) := by
    rw [hcell.boundary_eq_frontier]
    exact hcell.isPLBall_three.isPLSphere_frontier
  have hJt : ∀ t : Section34CompactSimplexIndex K 3, ¬ Section34Incident e₀.1 t.1 →
      Disjoint J (fblBd t) := by
    intro t ht
    have hst : s ≠ t := fun h => ht (h ▸ he₀s)
    apply Set.disjoint_left.mpr
    intro x hxJ hxt
    rcases hJP hxJ with hxs | hxe
    · exact (hJN hxJ).2 (hinv.2.2.2.1 s t hst
        ⟨(hinv.1 s).boundary_subset hxs, (hinv.1 t).boundary_subset hxt⟩)
    · exact Set.disjoint_left.mp (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ t e₀ ht)
        ((hinv.1 t).boundary_subset hxt)
        ((hcut.isPLCellOn_splitDiskImage hf₁ e₀).boundary_subset hxe)
  choose p hp using fun e : Section34CompactEdgeIndex K K' =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).nonempty
  let S := section34CompactVertexBallImage srcBd f₁ w \ J
  let c := fun e : Section34CompactEdgeIndex K K' => connectedComponentIn S (p e)
  have hDE : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → e ≠ e₀ →
      section34CompactSplitDiskImage src f₁ e ⊆ S := by
    intro e hwe he x hx
    exact ⟨hcut.splitDiskImage_subset_vertexBallBoundary hf₁ w e hwe hx,
      fun hxJ => Set.disjoint_left.mp (hJE e he) hxJ hx⟩
  have hface : ∀ t : Section34CompactSimplexIndex K 3, ¬ Section34Incident e₀.1 t.1 →
      ∀ e d : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d := by
    intro t ht e d hwe hwd het hdt
    have he₀ : e ≠ e₀ := fun h => ht (h ▸ het)
    have hd₀ : d ≠ e₀ := fun h => ht (h ▸ hdt)
    have hwt : Section34Incident w.1 t.1 := (Finset.coe_subset.mpr hwe).trans het
    obtain ⟨D, q, hq, hqJ, hDS, hDdis⟩ := exists_vertex_disk_of_disjoint_face_trace
      hinv hcut hgraph t w hwt hJ hJV hJN (hJt t ht) (by
        intro a hat
        exact (hJE a (fun h => ht (h ▸ hat))).mono_right
          (hcut.isPLCellOn_splitDiskImage hf₁ a).boundary_subset)
    have hconn := hS.isConnected_sdiff_of_isPLBall_two (show IsPLBall 2 D from ⟨q, hq⟩) hDS
    have hJD : J ⊆ D := by
      rw [← hqJ, ← hq.image_eq]
      exact image_mono fun x hx => hx.1
    have hsub : section34CompactVertexBallImage srcBd f₁ w \ D ⊆ S :=
      fun x hx => ⟨hx.1, fun hxJ => hx.2 (hJD hxJ)⟩
    have hpe : p e ∈ section34CompactVertexBallImage srcBd f₁ w \ D :=
      ⟨(hDE e hwe he₀ (hp e)).1, fun hxD => Set.disjoint_left.mp (hDdis e het) hxD (hp e)⟩
    have hpd : p d ∈ section34CompactVertexBallImage srcBd f₁ w \ D :=
      ⟨(hDE d hwd hd₀ (hp d)).1, fun hxD => Set.disjoint_left.mp (hDdis d hdt) hxD (hp d)⟩
    exact connectedComponentIn_eq (hconn.isPreconnected.subset_connectedComponentIn hpe hsub hpd)
  have hconstant := hcut.eq_on_other_edges_of_eq_on_faces_avoiding_edge w e₀ hwe₀ c hface
  have hws : Section34Incident w.1 s.1 := (Finset.coe_subset.mpr hwe₀).trans he₀s
  obtain ⟨e₁, e₂, h₁₂, -, -, hw₁, hw₂, -⟩ :=
    exists_section34CompactEdgeIndex_pair_of_incident hcut.2.2.2.2.1 hcut.2.2.1 s w hws
  obtain ⟨b, hwb, hb₀⟩ : ∃ b : Section34CompactEdgeIndex K K', w.1 ⊆ b.1 ∧ b ≠ e₀ := by
    by_cases h₁₀ : e₁ = e₀
    · exact ⟨e₂, hw₂, fun h₂₀ => h₁₂ (h₁₀.trans h₂₀.symm)⟩
    · exact ⟨e₁, hw₁, h₁₀⟩
  let Y := c b
  have hYS : Y ⊆ S := connectedComponentIn_subset _ _
  refine ⟨Y, ⟨⟨p b, mem_connectedComponentIn (hDE b hwb hb₀ (hp b))⟩,
    isPreconnected_connectedComponentIn⟩, hYS, fun e hwe he₀ x hx => ?_⟩
  obtain ⟨q, hq, -⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hD : IsPLBall 2 (section34CompactSplitDiskImage src f₁ e) := ⟨q, hq⟩
  have hmem := hD.isConnected.isPreconnected.subset_connectedComponentIn (hp e) (hDE e hwe he₀) hx
  change x ∈ c e at hmem
  change x ∈ c b
  rwa [hconstant e b hwe hwb he₀ hb₀] at hmem

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactPuncturedSphere.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactReturnDisks.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_vertex_return_disk_avoiding_split_disks
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (e₀ : Section34CompactEdgeIndex K K') {B : Set E3} {η : ℝ → E3}
    (hη : IsPLHomeomorphOn η (Icc 0 1) B) (hBP : B ⊆ fblBd s)
    (hBS : B ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hends : ({η 0, η 1} : Set E3) ⊆ section34CompactSplitDiskImage srcBd f₁ e₀)
    (hmeet : B ∩ (⋃ e, section34CompactSplitDiskImage src f₁ e) = {η 0, η 1}) :
    ∃ (R D : Set E3) (q : (Fin 3 → ℝ) → E3) (δ : ℝ → E3),
      IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = η 0 ∧ δ 1 = η 1 ∧
      R ⊆ section34CompactSplitDiskImage srcBd f₁ e₀ ∧ B ∩ R = {η 0, η 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = B ∪ R ∧
      D ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
        frontier (⋃ v, section34CompactVertexBallImage src f₁ v) ∧
      D ∩ section34CompactSplitDiskImage src f₁ e₀ = R ∧
      ∀ e : Section34CompactEdgeIndex K K', e ≠ e₀ →
        Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  classical
  have hf₁ := hgraph.2.1
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hE := hcut.isPLCellOn_splitDiskImage hf₁ e₀
  have hη0 : η 0 ∈ B := hη.bijOn.mapsTo (by norm_num)
  have hη1 : η 1 ∈ B := hη.bijOn.mapsTo (by norm_num)
  have hηE : η 0 ∈ section34CompactSplitDiskImage src f₁ e₀ :=
    hE.boundary_subset (hends (by simp))
  have hwe₀ := hcut.subset_of_mem_splitDiskImage hf₁ hηE (hV.boundary_subset (hBS hη0))
  have he₀s : Section34Incident e₀.1 s.1 := by
    by_contra he
    exact Set.disjoint_left.mp (hinv.disjoint_splitDiskImage_of_not_incident hcut hf₁ s e₀ he)
      ((hinv.1 s).boundary_subset (hBP hη0)) hηE
  have hS : IsPLSphere 2 (section34CompactVertexBallImage srcBd f₁ w) := by
    rw [hV.boundary_eq_frontier]
    exact hV.isPLBall_three.isPLSphere_frontier
  have hES := hcut.splitDiskImage_subset_vertexBallBoundary hf₁ w e₀ hwe₀
  obtain ⟨p, hp, hpγ⟩ := hE.exists_isPLHomeomorphOn_stdSimplex
  have hED : IsPLBall 2 (section34CompactSplitDiskImage src f₁ e₀) := ⟨p, hp⟩
  let Q := closure (section34CompactVertexBallImage srcBd f₁ w \
    section34CompactSplitDiskImage src f₁ e₀)
  have hQS : Q ⊆ section34CompactVertexBallImage srcBd f₁ w :=
    closure_minimal sdiff_subset hS.isPolyhedron.isClosed
  obtain ⟨r, hr⟩ : IsPLBall 2 Q := hS.isPLBall_closure_sdiff hED hES
  have hQγ : Q ∩ section34CompactSplitDiskImage src f₁ e₀ =
      section34CompactSplitDiskImage srcBd f₁ e₀ := by
    rw [inter_comm]
    exact (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hp hES).trans hpγ.symm
  have hrγ : r '' stdSimplexBoundary 2 = section34CompactSplitDiskImage srcBd f₁ e₀ :=
    (hS.image_stdSimplexBoundary_complement hED hES hr).trans hQγ
  have hBQ : B ⊆ Q := by
    change B ⊆ closure (section34CompactVertexBallImage srcBd f₁ w \
      section34CompactSplitDiskImage src f₁ e₀)
    rw [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hp hES, ← hpγ]
    intro x hxB
    exact ⟨hBS hxB, fun hxE => hxE.2 (hends
      (hmeet.subset ⟨hxB, mem_iUnion.mpr ⟨e₀, hxE.1⟩⟩))⟩
  have hBγ : B ∩ section34CompactSplitDiskImage srcBd f₁ e₀ = {η 0, η 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxγ⟩
      exact hmeet.subset ⟨hxB, mem_iUnion.mpr ⟨e₀, hE.boundary_subset hxγ⟩⟩
    · intro x hx
      exact ⟨(pair_subset hη0 hη1) hx, hends hx⟩
  have hγN := hcut.splitDiskBoundary_subset_frontier_vertexBallImages hf₁ e₀
  have hBN : B ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v) := by
    intro x hxB
    by_cases hxE : x ∈ ⋃ e, section34CompactSplitDiskImage src f₁ e
    · exact hγN (hends (hmeet.subset ⟨hxB, hxE⟩))
    · exact (hcut.frontier_eventually_eq_vertexBallBoundary hf₁ w
        (hV.boundary_subset (hBS hxB))
        (fun e hxe => hxE (mem_iUnion.mpr ⟨e, hxe⟩))).self_of_nhds.mpr (hBS hxB)
  obtain ⟨D₁, D₂, R₁, R₂, q₁, q₂, δ₁, δ₂, hq₁, hq₂, hδ₁, hδ₂,
    hδ₁0, hδ₁1, hδ₂0, hδ₂1, hDunion, hDinter, hq₁B, hq₂B, hD₁R, hD₂R, hRunion, -⟩ :=
    exists_disk_pair_with_boundary_arcs_of_proper_arc hr hη hBQ (by rw [hrγ]; exact hBγ)
  rw [hrγ] at hD₁R hD₂R hRunion
  have hD₁Q : D₁ ⊆ Q := subset_union_left.trans hDunion.subset
  have hD₂Q : D₂ ⊆ Q := subset_union_right.trans hDunion.subset
  have hR₁γ : R₁ ⊆ section34CompactSplitDiskImage srcBd f₁ e₀ :=
    subset_union_left.trans hRunion.subset
  have hJ : IsPLSphere 1 (B ∪ R₁) := hq₁B ▸ hq₁.isPLSphere_image_stdSimplexBoundary
  have hJ₁ : B ∪ R₁ ⊆ D₁ := by
    rw [← hq₁B, ← hq₁.image_eq]
    exact image_mono fun x hx => hx.1
  have hJE : ∀ e : Section34CompactEdgeIndex K K', e ≠ e₀ →
      Disjoint (B ∪ R₁) (section34CompactSplitDiskImage src f₁ e) := by
    intro e he
    apply Set.disjoint_left.mpr
    intro x hx hxE
    have hxE₀ : x ∈ section34CompactSplitDiskImage src f₁ e₀ := by
      rcases hx with hxB | hxR
      · exact hE.boundary_subset (hends (hmeet.subset ⟨hxB, mem_iUnion.mpr ⟨e, hxE⟩⟩))
      · exact hE.boundary_subset (hR₁γ hxR)
    exact Set.disjoint_left.mp (hcut.disjoint_splitDiskImage hf₁ he) hxE hxE₀
  obtain ⟨Y, hY, hYS, hEY⟩ := exists_connected_set_containing_other_split_disks
    hinv hcut hgraph s w e₀ hwe₀ he₀s hJ
    (hJ₁.trans (hD₁Q.trans (hQS.trans hV.boundary_subset)))
    (union_subset hBN (hR₁γ.trans hγN)) (union_subset_union hBP hR₁γ) hJE
  have hselect : ∀ (D R : Set E3) (q : (Fin 3 → ℝ) → E3) (δ : ℝ → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D →
      IsPLHomeomorphOn δ (Icc 0 1) R → δ 0 = η 0 → δ 1 = η 1 →
      D ⊆ Q → q '' stdSimplexBoundary 2 = B ∪ R →
      D ∩ section34CompactSplitDiskImage srcBd f₁ e₀ = R → Disjoint D Y →
      ∃ (R D : Set E3) (q : (Fin 3 → ℝ) → E3) (δ : ℝ → E3),
        IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = η 0 ∧ δ 1 = η 1 ∧
        R ⊆ section34CompactSplitDiskImage srcBd f₁ e₀ ∧ B ∩ R = {η 0, η 1} ∧
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = B ∪ R ∧
        D ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
          frontier (⋃ v, section34CompactVertexBallImage src f₁ v) ∧
        D ∩ section34CompactSplitDiskImage src f₁ e₀ = R ∧
        ∀ e : Section34CompactEdgeIndex K K', e ≠ e₀ →
          Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
    intro D R q δ hq hδ hδ0 hδ1 hDQ hqB hDR hDY
    have hDS := hDQ.trans hQS
    have hRγ := hDR.symm.subset.trans inter_subset_right
    have hRends : ({η 0, η 1} : Set E3) ⊆ R := by
      rw [← hδ0, ← hδ1]
      exact pair_subset (hδ.bijOn.mapsTo (by norm_num)) (hδ.bijOn.mapsTo (by norm_num))
    have hBR : B ∩ R = {η 0, η 1} := Subset.antisymm
      (fun x hx => hBγ.subset ⟨hx.1, hRγ hx.2⟩)
      (fun x hx => ⟨(pair_subset hη0 hη1) hx, hRends hx⟩)
    have hforeign : ∀ e : Section34CompactEdgeIndex K K', e ≠ e₀ →
        Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
      intro e he
      by_cases hwe : w.1 ⊆ e.1
      · exact hDY.mono_right (hEY e hwe he)
      · exact Set.disjoint_left.mpr fun x hxD hxE => hwe
          (hcut.subset_of_mem_splitDiskImage hf₁ hxE (hV.boundary_subset (hDS hxD)))
    have hDE : D ∩ section34CompactSplitDiskImage src f₁ e₀ = R := by
      calc D ∩ section34CompactSplitDiskImage src f₁ e₀ =
          D ∩ (Q ∩ section34CompactSplitDiskImage src f₁ e₀) := by
            rw [← inter_assoc, inter_eq_left.mpr hDQ]
        _ = D ∩ section34CompactSplitDiskImage srcBd f₁ e₀ := by rw [hQγ]
        _ = R := hDR
    have hDN : D ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v) := by
      intro x hxD
      by_cases hxE₀ : x ∈ section34CompactSplitDiskImage src f₁ e₀
      · exact hγN (hRγ (hDE.subset ⟨hxD, hxE₀⟩))
      · exact (hcut.frontier_eventually_eq_vertexBallBoundary hf₁ w
          (hV.boundary_subset (hDS hxD)) (by
            intro e hxe
            by_cases he : e = e₀
            · exact hxE₀ (he ▸ hxe)
            · exact Set.disjoint_left.mp (hforeign e he) hxD hxe)).self_of_nhds.mpr (hDS hxD)
    exact ⟨R, D, q, δ, hδ, hδ0, hδ1, hRγ, hBR, hq, hqB, subset_inter hDS hDN, hDE, hforeign⟩
  have hYJ : Disjoint Y (q₁ '' stdSimplexBoundary 2) := by
    rw [hq₁B]
    exact Set.disjoint_left.mpr fun x hx hxJ => (hYS hx).2 hxJ
  rcases hS.subset_or_disjoint_disk_of_eventually_eq hq₁ (hD₁Q.trans hQS)
      (fun _ _ => Filter.Eventually.of_forall fun _ => Iff.rfl)
      hY.isPreconnected (hYS.trans sdiff_subset) hYJ with hYD₁ | hD₁Y
  · have hD₂Y : Disjoint D₂ Y := by
      apply Set.disjoint_left.mpr
      intro x hxD₂ hxY
      exact (hYS hxY).2 (Or.inl (hDinter.subset ⟨hYD₁ hxY, hxD₂⟩))
    exact hselect D₂ R₂ q₂ δ₂ hq₂ hδ₂ hδ₂0 hδ₂1 hD₂Q hq₂B hD₂R hD₂Y
  · exact hselect D₁ R₁ q₁ δ₁ hq₁ hδ₁ hδ₁0 hδ₁1 hD₁Q hq₁B hD₁R hD₁Y

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactReturnDisks.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceFamily.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_finite_labelled_compact_trace_circles
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) :
    ∃ (ι : Type) (_ : Finite ι) (label : ι → Section34CompactSimplexIndex K 3) (J : ι → Set E3),
      (∀ i, IsPLSphere 1 (J i) ∧ J i ⊆ fblBd (label i) ∩
        frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      ∀ s, fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) =
        ⋃ i ∈ {i | label i = s}, J i := by
  classical
  have := finite_section34CompactSimplexIndex hcut.2.1 3
  have hlocal : ∀ s : Section34CompactSimplexIndex K 3,
      ∃ (n : ℕ) (F : Fin n → Set E3), (∀ i, IsPLSphere 1 (F i)) ∧
        (Pairwise fun i j => Disjoint (F i) (F j)) ∧
        fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) = ⋃ i, F i := by
    intro s
    obtain ⟨ι, hι, F, hF, hdis, htrace, -⟩ :=
      exists_finite_trace_circles_of_crossings hcut hf₁ hinv s
    have : Finite ι := hι
    let _ := Fintype.ofFinite ι
    let e := Fintype.equivFin ι
    have hU : (⋃ i : Fin (Fintype.card ι), F (e.symm i)) = ⋃ i, F i :=
      e.symm.surjective.iUnion_comp F
    exact ⟨Fintype.card ι, fun i => F (e.symm i), fun i => hF _,
      fun i j hij => hdis (fun heq => hij (e.symm.injective heq)), htrace.trans hU.symm⟩
  choose r F hF hdis htrace using hlocal
  let I := Σ s : Section34CompactSimplexIndex K 3, Fin (r s)
  let label : I → Section34CompactSimplexIndex K 3 := Sigma.fst
  let J : I → Set E3 := fun i => F i.1 i.2
  have hdata : ∀ i, IsPLSphere 1 (J i) ∧ J i ⊆ fblBd (label i) ∩
      frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
    intro i
    exact ⟨hF i.1 i.2, fun x hx => (htrace i.1).symm.subset (mem_iUnion.mpr ⟨i.2, hx⟩)⟩
  refine ⟨I, inferInstance, label, J, hdata, ?_, ?_⟩
  · rintro ⟨s, i⟩ ⟨t, j⟩ hne
    by_cases hst : s = t
    · subst t
      exact hdis s (fun hij => hne (by cases hij; rfl))
    · apply Set.disjoint_left.mpr
      intro x hxi hxj
      exact ((hdata ⟨s, i⟩).2 hxi).2.2
        (hinv.2.2.2.1 s t hst
          ⟨(hinv.1 s).boundary_subset ((hdata ⟨s, i⟩).2 hxi).1,
            (hinv.1 t).boundary_subset ((hdata ⟨t, j⟩).2 hxj).1⟩)
  · intro s
    rw [htrace]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨⟨s, i⟩, rfl, hxi⟩
    · intro hx
      obtain ⟨⟨t, i⟩, ht, hxi⟩ := mem_iUnion₂.mp hx
      change t = s at ht
      subst t
      exact mem_iUnion.mpr ⟨i, hxi⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeamArcSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}

theorem Section34CompactCutFrame.not_arc_interior_on_split_disk_boundary
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (w : Section34CompactVertexIndex K K') (e : Section34CompactEdgeIndex K K')
    {J A : Set E3} {α : ℝ → E3} (hα : IsPLHomeomorphOn α (Icc 0 1) A)
    (hAJ : A ⊆ J) (hAV : A ⊆ section34CompactVertexBallImage src f₁ w) {x : E3}
    (hxγ : x ∈ section34CompactSplitDiskImage srcBd f₁ e)
    (hc : HasPLCurveCrossingOnAt (frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
      J (section34CompactSplitDiskImage srcBd f₁ e) x) : x ∉ A \ {α 0, α 1} := by
  intro hx
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  have hV : ∀ v, IsPLBall 3 (section34CompactVertexBallImage src f₁ v) :=
    fun v => (hcut.isPLCellOn_vertexBallImage hf₁ v).isPLBall_three
  have hxE := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset hxγ
  have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hxE (hAV hx.1)
  obtain ⟨u, _, hends, heq⟩ : ∃ u : Section34CompactVertexIndex K K', w ≠ u ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (u.1 : Set E3) ∧
      section34CompactSplitDiskImage src f₁ e = section34CompactVertexBallImage src f₁ w ∩
        section34CompactVertexBallImage src f₁ u := by
    obtain ⟨a, b, hab, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁ e
    rcases eq_or_eq_of_section34CompactVertexIndex_subset e heab hwe with rfl | rfl
    · exact ⟨b, hab, heab, heq⟩
    · exact ⟨a, hab.symm, heab.trans (union_comm _ _), heq.trans (inter_comm _ _)⟩
  have hlocal := eventually_mem_frontier_iUnion_iff_pair
    (fun v => (hV v).isPolyhedron.isClosed) (i := w) (j := u) (x := x) (by
      intro v hvw hvu hxv
      rcases eq_or_eq_of_section34CompactVertexIndex_subset e hends
        (hcut.subset_of_mem_splitDiskImage hf₁ hxE hxv) with hv | hv
      · exact hvw hv
      · exact hvu hv)
  have hlocalA := hc.swap.eventually_mem_arc_iff hα hAJ hx
  obtain ⟨q, hq, hqb⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (section34CompactVertexBallImage src f₁ w ∩ section34CompactVertexBallImage src f₁ u) :=
    heq ▸ hq
  have hDU : section34CompactVertexBallImage src f₁ w ∩
      section34CompactVertexBallImage src f₁ u ⊆
        frontier (section34CompactVertexBallImage src f₁ u) := by
    have hD : IsPLBall 2 (section34CompactVertexBallImage src f₁ u ∩
        section34CompactVertexBallImage src f₁ w) := by
      rw [inter_comm]
      exact ⟨q, hq'⟩
    rw [inter_comm]
    exact (hV w).inter_subset_frontier_of_isPLBall hD (by decide)
  have hc' := hc.congr hlocal (by filter_upwards [hlocalA] with y hy using hy.symm)
    (Filter.Eventually.of_forall fun y => by rw [hqb])
  exact hc'.not_subset_of_ball_seam (hV w).isPolyhedron.isClosed
    (hV u).isPolyhedron.isClosed (hV u).isPLSphere_frontier hq' hDU hAV

theorem Section34CompactCutFrame.ne_initial_points_of_arcs_in_vertex_ball
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (w : Section34CompactVertexIndex K K') (e : Section34CompactEdgeIndex K K')
    {J A B : Set E3} {α β : ℝ → E3}
    (hα : IsPLHomeomorphOn α (Icc 0 1) A) (hβ : IsPLHomeomorphOn β (Icc 0 1) B)
    (hAJ : A ⊆ J) (hBJ : B ⊆ J)
    (hAV : A ⊆ section34CompactVertexBallImage src f₁ w)
    (hBV : B ⊆ section34CompactVertexBallImage src f₁ w)
    (hAB : A ∩ B ⊆ {α 0, α 1})
    (hxγ : α 0 ∈ section34CompactSplitDiskImage srcBd f₁ e)
    (hc : HasPLCurveCrossingOnAt (frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
      J (section34CompactSplitDiskImage srcBd f₁ e) (α 0)) : α 0 ≠ β 0 := by
  intro hp
  have ha : IsPLHomeomorphOn (fun t => α ((1 / 2 : ℝ) * t)) (Icc 0 1) (α '' Icc 0 (1 / 2)) := by
    simpa only [sub_zero, add_zero] using isPLHomeomorphOn_comp_mul_add_Icc hα
      (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have hb : IsPLHomeomorphOn (fun t => β ((1 / 2 : ℝ) * t)) (Icc 0 1) (β '' Icc 0 (1 / 2)) := by
    simpa only [sub_zero, add_zero] using isPLHomeomorphOn_comp_mul_add_Icc hβ
      (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)
  have hasub : α '' Icc 0 (1 / 2) ⊆ A :=
    (image_mono (Icc_subset_Icc le_rfl (by norm_num))).trans hα.image_eq.subset
  have hbsub : β '' Icc 0 (1 / 2) ⊆ B :=
    (image_mono (Icc_subset_Icc le_rfl (by norm_num))).trans hβ.image_eq.subset
  have hinter : α '' Icc 0 (1 / 2) ∩ β '' Icc 0 (1 / 2) = {α 0} := by
    apply Subset.antisymm
    · rintro x ⟨hxA, hxB⟩
      rcases hAB ⟨hasub hxA, hbsub hxB⟩ with h0 | h1
      · exact h0
      · obtain ⟨t, ht, htx⟩ := hxA
        have ht1 : t = 1 := hα.bijOn.injOn ⟨ht.1, ht.2.trans (by norm_num)⟩
          (by norm_num) (htx.trans h1)
        norm_num [ht1] at ht
    · rintro x rfl
      exact ⟨⟨0, by norm_num, rfl⟩, ⟨0, by norm_num, hp.symm⟩⟩
  obtain ⟨γ, hγ, _, hγmid, _⟩ := exists_isPLHomeomorphOn_Icc_concat
    (isPLHomeomorphOn_comp_one_sub ha) hb (by simpa only [mul_zero, sub_self] using hp.symm)
    (by simpa only [sub_self, mul_zero] using hinter)
  have hmid : γ (1 / 2) = α 0 := by simpa only [sub_self, mul_zero] using hγmid
  have hxC : α 0 ∈ (α '' Icc 0 (1 / 2) ∪ β '' Icc 0 (1 / 2)) \ {γ 0, γ 1} := by
    refine ⟨hmid ▸ hγ.bijOn.mapsTo (by norm_num), ?_⟩
    rintro (h0 | h1)
    · have hm0 := hγ.bijOn.injOn (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
        (by norm_num) (hmid.trans h0)
      norm_num at hm0
    · have hm1 := hγ.bijOn.injOn (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
        (by norm_num) (hmid.trans h1)
      norm_num at hm1
  exact hcut.not_arc_interior_on_split_disk_boundary hf₁ w e hγ
    (union_subset (hasub.trans hAJ) (hbsub.trans hBJ))
    (union_subset (hasub.trans hAV) (hbsub.trans hBV)) hxγ hc hxC

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeamArcSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundarySurface.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}

theorem Section34CompactCutFrame.exists_boundary_surface
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src)) :
    ∃ L : Geometry.SimplicialComplex ℝ E3, L.faces.Finite ∧ IsCombinatorialManifold 2 L ∧
      L.space = frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  have hV : ∀ w, IsPLBall 3 (section34CompactVertexBallImage src f₁ w) :=
    fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three
  have hpair : ∀ a b : Section34CompactVertexIndex K K', a ≠ b →
      (section34CompactVertexBallImage src f₁ a ∩
        section34CompactVertexBallImage src f₁ b).Nonempty →
      ∃ e : Section34CompactEdgeIndex K K',
        section34CompactSplitDiskImage src f₁ e =
          section34CompactVertexBallImage src f₁ a ∩ section34CompactVertexBallImage src f₁ b ∧
        (e.1 : Set E3) = (a.1 : Set E3) ∪ (b.1 : Set E3) := by
    intro a b hab ⟨x, hxa, hxb⟩
    obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ hab hxa hxb
    obtain ⟨u, v, -, heuv, heq⟩ := hcut.splitDiskImage_eq_inter hf₁ e
    have ha := eq_or_eq_of_section34CompactVertexIndex_subset e heuv
      (hcut.subset_of_mem_splitDiskImage hf₁ hxe hxa)
    have hb := eq_or_eq_of_section34CompactVertexIndex_subset e heuv
      (hcut.subset_of_mem_splitDiskImage hf₁ hxe hxb)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨e, heq, heuv⟩
    · exact ⟨e, heq.trans (inter_comm _ _), heuv.trans (union_comm _ _)⟩
    · exact (hab rfl).elim
  apply exists_combinatorial_surface_frontier_iUnion hV
  · intro a b hab hmeet
    obtain ⟨e, heq, -⟩ := hpair a b hab hmeet
    obtain ⟨q, hq, -⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
    have hD : IsPLBall 2 (section34CompactVertexBallImage src f₁ a ∩
        section34CompactVertexBallImage src f₁ b) := ⟨q, heq ▸ hq⟩
    exact ⟨hD, (hV b).inter_subset_frontier_of_isPLBall hD (by decide)⟩
  · intro a b c hab hca hcb
    apply Set.disjoint_left.mpr
    intro x hxab hxc
    obtain ⟨e, heq, heab⟩ := hpair a b hab ⟨x, hxab⟩
    rcases eq_or_eq_of_section34CompactVertexIndex_subset e heab
        (hcut.subset_of_mem_splitDiskImage hf₁ (heq.symm.subset hxab) hxc) with hc | hc
    · exact hca hc
    · exact hcb hc

theorem Section34CompactCutFrame.inter_closure_sdiff_disk_on_frontier
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {D : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDN : D ⊆ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    D ∩ closure (frontier (⋃ w, section34CompactVertexBallImage src f₁ w) \ D) =
      q '' stdSimplexBoundary 2 := by
  obtain ⟨L, hLfin, hL, hLN⟩ := hcut.exists_boundary_surface hf₁
  have : Finite L.faces := hLfin.to_subtype
  rw [← hLN] at hDN ⊢
  exact hL.inter_closure_sdiff_disk L hq hDN

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactBoundarySurface.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactReturnDiskDescent.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}
  {H : Finset E3 → Set E3}
  {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_compact_trace_crosscut_in_return_disk
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fbl fblBd)
    (hnc : ∀ t, ¬ Section34CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (s : Section34CompactSimplexIndex K 3)
    (w : Section34CompactVertexIndex K K')
    (e : Section34CompactEdgeIndex K K')
    {B R D : Set E3} {η δ : ℝ → E3}
    (hη : IsPLHomeomorphOn η (Icc 0 1) B)
    (hBP : B ⊆ fblBd s)
    (hBS : B ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hends : ({η 0, η 1} : Set E3) ⊆
      section34CompactSplitDiskImage srcBd f₁ e)
    (hmeet : B ∩ (⋃ e' : Section34CompactEdgeIndex K K',
      section34CompactSplitDiskImage src f₁ e') = {η 0, η 1})
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) R)
    (hδ0 : δ 0 = η 0) (hδ1 : δ 1 = η 1)
    (hR : R ⊆ section34CompactSplitDiskImage srcBd f₁ e)
    (hBR : B ∩ R = {η 0, η 1})
    (hD : IsPLCellOn 2 D (B ∪ R))
    (hDloc : D ⊆ section34CompactVertexBallImage srcBd f₁ w ∩
      frontier (⋃ v : Section34CompactVertexIndex K K',
        section34CompactVertexBallImage src f₁ v))
    (hDE : D ∩ section34CompactSplitDiskImage src f₁ e = R)
    (hother : ∀ e' : Section34CompactEdgeIndex K K', e' ≠ e →
      Disjoint D (section34CompactSplitDiskImage src f₁ e'))
    (hdirty : ((D \ (B ∪ R)) ∩
      (⋃ t : Section34CompactSimplexIndex K 3, fblBd t)).Nonempty) :
    ∃ (t : Section34CompactSimplexIndex K 3) (A : Set E3) (α : ℝ → E3),
      IsPLHomeomorphOn α (Icc 0 1) A ∧
      A ⊆ fblBd t ∧ A ⊆ D ∧
      A ∩ (B ∪ R) = {α 0, α 1} ∧
      ({α 0, α 1} : Set E3) ⊆ R \ {η 0, η 1} := by
  classical
  have hf₁ := hgraph.2.1
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ w
  obtain ⟨q, hq, hqB⟩ := hD.exists_isPLHomeomorphOn_stdSimplex
  have hBN : B ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v) :=
    fun x hx => (hDloc (hD.boundary_subset (Or.inl hx))).2
  obtain ⟨ι, hι, label, F, hF, hdis, htrace⟩ :=
    exists_finite_labelled_compact_trace_circles hcut hf₁ hinv
  have : Finite ι := hι
  have hBU : B ⊆ ⋃ i, F i := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := mem_iUnion₂.mp ((htrace s).subset ⟨hBP hx, hBN hx⟩)
    exact mem_iUnion.mpr ⟨i, hxi⟩
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hdis (fun heq => hij (congrArg F heq))
  obtain ⟨G, ⟨hGF, hBG⟩, _⟩ :=
    existsUnique_subset_of_isConnected_of_finite_closed_partition
      (((isPLBall_Icc (by norm_num : (0 : ℝ) < 1)).of_isPLHomeomorphOn hη).isConnected)
      (finite_range F) (by rintro _ ⟨i, rfl⟩; exact (hF i).1.isPolyhedron.isClosed) hpair
      (by simpa only [sUnion_range] using hBU)
  obtain ⟨i₀, rfl⟩ := hGF
  obtain ⟨x, hxD, hxP⟩ := hdirty
  obtain ⟨t, hxt⟩ := mem_iUnion.mp hxP
  obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp ((htrace t).subset ⟨hxt, (hDloc hxD.1).2⟩)
  have hjno : ¬ F j ⊆ D := by
    intro hjD
    exact hinv.not_circle_subset_vertexBall_of_no_compression hcut hgraph hnc (label j) w
      (hF j).1 (fun y hy => ((hF j).2 hy).1) (fun y hy => ((hF j).2 hy).2)
      (hjD.trans (fun y hy => hV.boundary_subset (hDloc hy).1))
  have hrel : Disjoint (F j) B ∨ B ⊆ F j := by
    by_cases hji : j = i₀
    · exact Or.inr (hji.symm ▸ hBG)
    · exact Or.inl ((hdis hji).mono_right hBG)
  obtain ⟨_, _, _, _, _, _, _, hfinite, _⟩ := id hinv
  have hDall : D ∩ (⋃ d, section34CompactSplitDiskImage src f₁ d) = R := by
    apply Subset.antisymm
    · rintro y ⟨hyD, hyE⟩
      obtain ⟨d, hyd⟩ := mem_iUnion.mp hyE
      by_cases hde : d = e
      · exact hDE.subset ⟨hyD, hde ▸ hyd⟩
      · exact (Set.disjoint_left.mp (hother d hde) hyD hyd).elim
    · intro y hy
      have hyDE := hDE.symm.subset hy
      exact ⟨hyDE.1, mem_iUnion.mpr ⟨e, hyDE.2⟩⟩
  have hjfin : (F j ∩ R).Finite := (hfinite (label j)).subset (by
    rintro y ⟨hyF, hyR⟩
    obtain ⟨hyD, hyE⟩ := hDall.symm.subset hyR
    obtain ⟨d, hyd⟩ := mem_iUnion.mp hyE
    have hyγ : y ∈ section34CompactSplitDiskImage srcBd f₁ d := by
      by_contra hyγ
      exact (hDloc hyD).2.2 (hcut.splitDiskImage_sdiff_subset_interior hf₁ d ⟨hyd, hyγ⟩)
    exact ⟨((hF j).2 hyF).1, mem_iUnion.mpr ⟨d, hyγ⟩⟩)
  have hboundary : D ∩ closure
      (frontier (⋃ v, section34CompactVertexBallImage src f₁ v) \ D) = B ∪ R :=
    (hcut.inter_closure_sdiff_disk_on_frontier hf₁ hq (fun y hy => (hDloc hy).2)).trans hqB.symm
  obtain ⟨A, α, hα, hAFD, hα0R, hα1R, _, hopen, _⟩ :=
    exists_crossing_subarc_ending_on_boundary_arc (hF j).1 (fun y hy => ((hF j).2 hy).2)
      hD.isCompact.isClosed hboundary hη hBR hrel hjfin hjno ⟨hxj, hxD⟩
  have hAL : A ∩ (B ∪ R) = {α 0, α 1} := by
    apply Subset.antisymm
    · rintro y ⟨hyA, hyL⟩
      by_contra hy
      exact (hopen ⟨hyA, hy⟩).2 hyL
    · intro y hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hy, Or.inr ((pair_subset hα0R hα1R) hy)⟩
  have hcorner : ∀ γ : ℝ → E3, IsPLHomeomorphOn γ (Icc 0 1) A →
      ({γ 0, γ 1} : Set E3) = {α 0, α 1} → γ 0 ∉ ({η 0, η 1} : Set E3) := by
    intro γ hγ hγends hp
    have hpA : γ 0 ∈ A := hγ.bijOn.mapsTo (by norm_num)
    have hpF : γ 0 ∈ F j := (hAFD hpA).1
    have hpB : γ 0 ∈ B := (pair_subset (hη.bijOn.mapsTo (by norm_num))
      (hη.bijOn.mapsTo (by norm_num))) hp
    have hBFj : B ⊆ F j := hrel.resolve_left fun hd => Set.disjoint_left.mp hd hpF hpB
    have hpE := (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset (hends hp)
    have hpOld := hmeet.subset ⟨hpB, mem_iUnion.mpr ⟨e, hpE⟩⟩
    have hpR : γ 0 ∈ R := by
      rw [← hδ0, ← hδ1] at hpOld
      exact (pair_subset (hδ.bijOn.mapsTo (by norm_num))
        (hδ.bijOn.mapsTo (by norm_num))) hpOld
    have hpγ := hR hpR
    have hc := hinv.curve_crossing_trace_circle hcut hf₁ (label j) (hF j).1 (hF j).2 e
      ⟨hpF, hpγ⟩
    have hAB : A ∩ B ⊆ {γ 0, γ 1} :=
      fun y hy => hγends.symm.subset (hAL.subset ⟨hy.1, Or.inl hy.2⟩)
    have hAV : A ⊆ section34CompactVertexBallImage src f₁ w :=
      fun y hy => hV.boundary_subset (hDloc (hAFD hy).2).1
    have hBV : B ⊆ section34CompactVertexBallImage src f₁ w := hBS.trans hV.boundary_subset
    rcases hp with hp0 | hp1
    · exact hcut.ne_initial_points_of_arcs_in_vertex_ball hf₁ w e hγ hη
        (fun y hy => (hAFD hy).1) hBFj hAV hBV hAB hpγ hc hp0
    · have hrev := isPLHomeomorphOn_comp_one_sub hη
      exact hcut.ne_initial_points_of_arcs_in_vertex_ball hf₁ w e hγ hrev
        (fun y hy => (hAFD hy).1) hBFj hAV hBV hAB hpγ hc
        (by simpa only [sub_zero, mem_singleton_iff] using hp1)
  have h0 := hcorner α hα rfl
  have h1 : α 1 ∉ ({η 0, η 1} : Set E3) := by
    have hr := hcorner (fun t => α (1 - t)) (isPLHomeomorphOn_comp_one_sub hα)
      (by simp only [sub_zero, sub_self, pair_comm])
    simpa only [sub_zero] using hr
  refine ⟨label j, A, α, hα, fun y hy => ((hF j).2 (hAFD hy).1).1,
    fun y hy => (hAFD hy).2, hAL, ?_⟩
  exact pair_subset ⟨hα0R, h0⟩ ⟨hα1R, h1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactReturnDiskDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactInnermostReturn.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_admissible_bigon_of_returning_arc
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t : Section34CompactSimplexIndex K 3,
      ¬ Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
        (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (e₀ : Section34CompactEdgeIndex K K') {B₀ : Set E3} {η : ℝ → E3}
    (hη : IsPLHomeomorphOn η (Icc 0 1) B₀) (hBP : B₀ ⊆ fblBd s)
    (hBS : B₀ ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hends : ({η 0, η 1} : Set E3) ⊆ section34CompactSplitDiskImage srcBd f₁ e₀)
    (hmeet : B₀ ∩ (⋃ e, section34CompactSplitDiskImage src f₁ e) = {η 0, η 1}) :
    ∃ t : Section34CompactSimplexIndex K 3,
      Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
        (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fblBd t := by
  classical
  have hf₁ := hgraph.2.1
  have := finite_section34CompactSimplexIndex hcut.2.1 3
  let F := ⋃ t : Section34CompactSimplexIndex K 3, fblBd t
  let P := fun (t : Section34CompactSimplexIndex K 3) (v : Section34CompactVertexIndex K K')
      (e : Section34CompactEdgeIndex K K') (B R D : Set E3) (q : (Fin 3 → ℝ) → E3)
      (β δ : ℝ → E3) =>
    IsPLHomeomorphOn β (Icc 0 1) B ∧ B ⊆ fblBd t ∧
      B ⊆ section34CompactVertexBallImage srcBd f₁ v ∧
      ({β 0, β 1} : Set E3) ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧
      B ∩ (⋃ d, section34CompactSplitDiskImage src f₁ d) = {β 0, β 1} ∧
      IsPLHomeomorphOn δ (Icc 0 1) R ∧ δ 0 = β 0 ∧ δ 1 = β 1 ∧
      R ⊆ section34CompactSplitDiskImage srcBd f₁ e ∧ B ∩ R = {β 0, β 1} ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = B ∪ R ∧
      D ⊆ section34CompactVertexBallImage srcBd f₁ v ∩
        frontier (⋃ u, section34CompactVertexBallImage src f₁ u) ∧
      D ∩ section34CompactSplitDiskImage src f₁ e = R ∧
      ∀ d : Section34CompactEdgeIndex K K', d ≠ e →
        Disjoint D (section34CompactSplitDiskImage src f₁ d)
  obtain ⟨R₀, D₀, q₀, δ₀, hδ₀, hδ₀0, hδ₀1, hR₀γ, hB₀R₀, hq₀, hq₀B, hD₀, hD₀E, hforeign⟩ :=
    exists_vertex_return_disk_avoiding_split_disks hinv hcut hgraph s w e₀
      hη hBP hBS hends hmeet
  have hinit : P s w e₀ B₀ R₀ D₀ q₀ η δ₀ :=
    ⟨hη, hBP, hBS, hends, hmeet, hδ₀, hδ₀0, hδ₀1, hR₀γ, hB₀R₀,
      hq₀, hq₀B, hD₀, hD₀E, hforeign⟩
  have hex : ∃ n, ∃ (t : Section34CompactSimplexIndex K 3) (v : Section34CompactVertexIndex K K')
      (e : Section34CompactEdgeIndex K K') (B R D : Set E3) (q : (Fin 3 → ℝ) → E3)
      (β δ : ℝ → E3), P t v e B R D q β δ ∧ (R ∩ F).ncard = n :=
    ⟨_, s, w, e₀, B₀, R₀, D₀, q₀, η, δ₀, hinit, rfl⟩
  obtain ⟨t, v, e, B, R, D, q, β, δ, hdata, hn⟩ := Nat.find_spec hex
  obtain ⟨hβ, hBP', hBV, hends', hBE, hδ, hδ0, hδ1, hRγ, hBR,
    hq, hqB, hDloc, hDE, hother⟩ := hdata
  have hV := hcut.isPLCellOn_vertexBallImage hf₁ v
  have hE := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hDcell : IsPLCellOn 2 D (B ∪ R) := by
    rw [← hqB]
    exact isPLCellOn_id_of_isPLBall hq
  have hRcell : IsPLCellOn 1 R {β 0, β 1} := by
    rw [← hδ0, ← hδ1]
    exact isPLCellOn_one_of_isPLHomeomorphOn_Icc hδ
  refine ⟨t, v, e, B, R, {β 0, β 1}, D, B ∪ R,
    isPLCellOn_one_of_isPLHomeomorphOn_Icc hβ, hBP', hBV, hends', hBE, hRcell,
    hRγ, hBR, hDcell, hDloc, rfl, ?_⟩
  intro u
  apply Set.disjoint_left.mpr
  intro x hxD hxP
  have hdirty : ((D \ (B ∪ R)) ∩ ⋃ a : Section34CompactSimplexIndex K 3, fblBd a).Nonempty :=
    ⟨x, hxD, mem_iUnion.mpr ⟨u, hxP⟩⟩
  obtain ⟨a, A, α, hα, hAP, hAD, hAL, hαends⟩ :=
    exists_compact_trace_crosscut_in_return_disk hcut hgraph hinv hnc t v e
      hβ hBP' hBV hends' hBE hδ hδ0 hδ1 hRγ hBR hDcell hDloc hDE hother hdirty
  have hαne : α 0 ≠ α 1 := fun heq => zero_ne_one
    (hα.bijOn.injOn (by norm_num) (by norm_num) heq)
  have hαR : ({α 0, α 1} : Set E3) ⊆ R \ {δ 0, δ 1} := by
    simpa only [hδ0, hδ1] using hαends
  obtain ⟨R', δ', hδ', hδ'0, hδ'1, hR'⟩ :=
    exists_subarc_between_interior_points hδ (hαR (by simp)) (hαR (by simp)) hαne
  rw [hδ0, hδ1] at hR'
  have hR'R : R' ⊆ R := hR'.trans sdiff_subset
  have hendsR' : ({α 0, α 1} : Set E3) ⊆ R' := by
    rw [← hδ'0, ← hδ'1]
    exact pair_subset (hδ'.bijOn.mapsTo (by norm_num)) (hδ'.bijOn.mapsTo (by norm_num))
  have hS : IsPLSphere 2 (section34CompactVertexBallImage srcBd f₁ v) := by
    rw [hV.boundary_eq_frontier]
    exact hV.isPLBall_three.isPLSphere_frontier
  obtain ⟨D', q', hq', hD'D, hq'A, hD'J⟩ :=
    hS.exists_disk_between_proper_arc_and_boundary_arc hq (fun y hy => (hDloc hy).1)
      hα hδ' hδ'0 hδ'1 hAD
      (hR'R.trans (subset_union_right.trans hqB.symm.subset)) (by rw [hqB]; exact hAL)
  rw [hqB] at hD'J
  have hD'R : D' ∩ R = R' := Subset.antisymm
    (fun y hy => hD'J.subset ⟨hy.1, Or.inr hy.2⟩)
    (fun y hy => ⟨(hD'J.symm.subset hy).1, hR'R hy⟩)
  have hD'E : D' ∩ section34CompactSplitDiskImage src f₁ e = R' := Subset.antisymm
    (fun y hy => hD'R.subset ⟨hy.1, hDE.subset ⟨hD'D hy.1, hy.2⟩⟩)
    (fun y hy => ⟨(hD'R.symm.subset hy).1, hE.boundary_subset (hRγ (hR'R hy))⟩)
  have hAD' : A ⊆ D' := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := hq'A.symm.subset (Or.inl hy)
    exact hzy ▸ hq'.bijOn.mapsTo hz.1
  have hAR' : A ∩ R' = {α 0, α 1} := Subset.antisymm
    (fun y hy => hAL.subset ⟨hy.1, Or.inr (hR'R hy.2)⟩)
    (fun y hy => ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
      (hα.bijOn.mapsTo (by norm_num))) hy, hendsR' hy⟩)
  have hAE : A ∩ (⋃ d, section34CompactSplitDiskImage src f₁ d) = {α 0, α 1} := by
    apply Subset.antisymm
    · rintro y ⟨hyA, hyE⟩
      obtain ⟨d, hyd⟩ := mem_iUnion.mp hyE
      by_cases hde : d = e
      · subst d
        exact hAR'.subset ⟨hyA, hD'E.subset ⟨hAD' hyA, hyd⟩⟩
      · exact (Set.disjoint_left.mp (hother d hde) (hAD hyA) hyd).elim
    · intro y hy
      exact ⟨(pair_subset (hα.bijOn.mapsTo (by norm_num))
        (hα.bijOn.mapsTo (by norm_num))) hy,
        mem_iUnion.mpr ⟨e, hE.boundary_subset (hRγ (hR'R (hendsR' hy)))⟩⟩
  have hnew : P a v e A R' D' q' α δ' :=
    ⟨hα, hAP, fun y hy => (hDloc (hAD hy)).1, hendsR'.trans (hR'R.trans hRγ), hAE,
      hδ', hδ'0, hδ'1, hR'R.trans hRγ, hAR', hq', hq'A, hD'D.trans hDloc, hD'E,
      fun d hd => (hother d hd).mono_left hD'D⟩
  obtain ⟨_, _, _, _, _, _, _, hfinite, _⟩ := id hinv
  have hZ : (⋃ b : Section34CompactSimplexIndex K 3,
      fblBd b ∩ ⋃ d : Section34CompactEdgeIndex K K',
        section34CompactSplitDiskImage srcBd f₁ d).Finite := finite_iUnion hfinite
  have hfin : (R ∩ F).Finite := hZ.subset (by
    rintro y ⟨hyR, hyF⟩
    obtain ⟨b, hyb⟩ := mem_iUnion.mp hyF
    exact mem_iUnion.mpr ⟨b, hyb, mem_iUnion.mpr ⟨e, hRγ hyR⟩⟩)
  have hcorners : ({β 0, β 1} : Set E3) ⊆ R ∩ F := by
    intro y hy
    exact ⟨(hBR.symm.subset hy).2, mem_iUnion.mpr ⟨t, hBP' ((pair_subset
      (hβ.bijOn.mapsTo (by norm_num)) (hβ.bijOn.mapsTo (by norm_num))) hy)⟩⟩
  have hβne : β 0 ≠ β 1 := fun heq => zero_ne_one
    (hβ.bijOn.injOn (by norm_num) (by norm_num) heq)
  have hdrop := Set.ncard_sdiff_add_ncard_of_subset hcorners hfin
  rw [Set.ncard_pair hβne] at hdrop
  have hcount : (R' ∩ F).ncard ≤ ((R ∩ F) \ {β 0, β 1}).ncard :=
    Set.ncard_le_ncard (fun y hy => ⟨⟨hR'R hy.1, hy.2⟩, (hR' hy.1).2⟩) hfin.sdiff
  have hmin := Nat.find_min' hex ⟨a, v, e, A, R', D', q', α, δ', hnew, rfl⟩
  omega

theorem Section34CompactFaceBallInvariants.not_returning_arc_of_no_operation
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t : Section34CompactSimplexIndex K 3,
      ¬ Section34CompactCompression K K' (section34CompactVertexBallImage srcBd f₁)
        (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t : Section34CompactSimplexIndex K 3,
      ¬ Section34CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
        (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
        (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (e₀ : Section34CompactEdgeIndex K K') {B : Set E3} {η : ℝ → E3}
    (hη : IsPLHomeomorphOn η (Icc 0 1) B) (hBP : B ⊆ fblBd s)
    (hBS : B ⊆ section34CompactVertexBallImage srcBd f₁ w)
    (hends : ({η 0, η 1} : Set E3) ⊆ section34CompactSplitDiskImage srcBd f₁ e₀) :
    B ∩ (⋃ e, section34CompactSplitDiskImage src f₁ e) ≠ {η 0, η 1} := by
  intro hmeet
  obtain ⟨t, ht⟩ := exists_admissible_bigon_of_returning_arc hinv hcut hgraph hnc
    s w e₀ hη hBP hBS hends hmeet
  exact hnb t ht

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactInnermostReturn.lean ======
