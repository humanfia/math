-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMeridianSystem.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDiskLocalization.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexTrace.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactLinkPropagation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMouthAvoidance.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CyclicBallMeridians
import Submission.DG.Topology.PiecewiseLinear.Section34CompactFaceCycle
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTraceSeams
import Submission.DG.Topology.PiecewiseLinear.SurfaceDiskSeparation
import Submission.DG.Topology.PiecewiseLinear.Section34CompactSeparatingTrace
import Submission.DG.Topology.PiecewiseLinear.CirclePartition
import Submission.DG.Topology.PiecewiseLinear.CrossingBallSeam
import Submission.DG.Topology.PiecewiseLinear.LinkGraphConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34CompactEdgeCarriers

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMeridianSystem.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3}

theorem Section34CompactCutFrame.splitDiskBoundary_is_essential
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src)) (s : Section34CompactSimplexIndex K 3)
    (e : Section34CompactEdgeIndex K K') (he : Section34Incident e.1 s.1) :
    IsConnected (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) \
      section34CompactSplitDiskImage srcBd f₁ e) ∧
      ¬ ∃ (D : Set E3) (r : (Fin 3 → ℝ) → E3),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
          D ⊆ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∧
          section34CompactSplitDiskImage srcBd f₁ e = r '' stdSimplexBoundary 2 := by
  obtain ⟨n, v, -, -, hadj, hnext, hedge, htriple, hU⟩ :=
    exists_cycle_order_compact_face_vertex_balls hcut hf₁ s
  let B := fun i => section34CompactVertexBallImage src f₁ (v i)
  have hB : ∀ i, IsPLBall 3 (B i) :=
    fun i => (hcut.isPLCellOn_vertexBallImage hf₁ (v i)).isPLBall_three
  have hnextB : ∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j → IsPLBall 2 (B i ∩ B j) := by
    intro i j hij
    obtain ⟨d, -, hD⟩ := hnext i j hij
    obtain ⟨q, hq, -⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ d).exists_isPLHomeomorphOn_stdSimplex
    exact hD ▸ (show IsPLBall 2 (section34CompactSplitDiskImage src f₁ d) from ⟨q, hq⟩)
  have hdisB : ∀ i j, i ≠ j → ¬ (SimpleGraph.cycleGraph (n + 3)).Adj i j →
      Disjoint (B i) (B j) := by
    intro i j hij hno
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp
      (fun hnon => hno ((hadj i j hij).mpr hnon)))
  obtain ⟨i, j, hij, hD⟩ := hedge e he
  obtain ⟨q, hq, hqb⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hess := cyclic_ball_seam_is_essential B hB hnextB hdisB htriple hij (hD ▸ hq)
  dsimp only [B] at hess
  rwa [hU, ← hqb] at hess

theorem split_disks_form_marked_meridian_system
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) :
    ∃ (J Q : Set E3) (f : E3 × E3 → E3)
      (p : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1} → E3),
      IsPLSphere 1 J ∧ IsPLSphere 1 Q ∧
      IsPLHomeomorphOn f (J ×ˢ Q)
        (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) ∧
      (∀ e, p e ∈ Q) ∧ Function.Injective p ∧
      (∀ e, section34CompactSplitDiskImage srcBd f₁ e.1 = f '' (J ×ˢ {p e})) ∧
      ∀ e : {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1},
        section34CompactSplitDiskImage src f₁ e.1 ⊆
            section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s ∧
          frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∩
            section34CompactSplitDiskImage src f₁ e.1 =
              section34CompactSplitDiskImage srcBd f₁ e.1 ∧
          section34CompactSplitDiskImage src f₁ e.1 \ section34CompactSplitDiskImage srcBd f₁ e.1 ⊆
            interior (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  classical
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 2
  obtain ⟨-, hf₁, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  let I := {e : Section34CompactEdgeIndex K K' // Section34Incident e.1 s.1}
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨n, v, -, hv, -⟩ := exists_cycle_order_compact_face_vertex_balls hcut hf₁ s
  have hv0 := (hv (v 0)).mpr ⟨0, rfl⟩
  obtain ⟨e₁, e₂, hne, he₁, he₂, -⟩ :=
    exists_section34CompactEdgeIndex_pair_of_incident hcut.2.2.2.2.1 hcut.2.2.1 s (v 0) hv0
  have hneI : (⟨e₁, he₁⟩ : I) ≠ ⟨e₂, he₂⟩ := fun h => hne (congrArg Subtype.val h)
  have hcard : 1 < Fintype.card I := by
    have hle := Finset.card_le_card (Finset.subset_univ ({⟨e₁, he₁⟩, ⟨e₂, he₂⟩} : Finset I))
    rw [Finset.card_pair hneI, Finset.card_univ] at hle
    omega
  let a := Fintype.equivFin I
  let G := fun i => section34CompactSplitDiskImage srcBd f₁ (a.symm i).1
  have hG : ∀ i, IsPLSphere 1 (G i) :=
    fun i => (hcut.isPLCellOn_splitDiskImage hf₁ (a.symm i).1).isPLSphere_one_of_two
  have hGΘ : ∀ i, G i ⊆
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
    intro i x hx
    exact ((hcut.splitDiskImage_faceTorus_boundary hf₁ s (a.symm i).1
      (a.symm i).2).2.1.symm.subset hx).1
  have hdisj : Pairwise fun i j => Disjoint (G i) (G j) := by
    intro i j hij
    apply (hcut.disjoint_splitDiskImage hf₁ (fun h => hij (a.symm.injective (Subtype.ext h)))).mono
      (hcut.isPLCellOn_splitDiskImage hf₁ (a.symm i).1).boundary_subset
      (hcut.isPLCellOn_splitDiskImage hf₁ (a.symm j).1).boundary_subset
  have hess := fun i => (hcut.splitDiskBoundary_is_essential hf₁ s (a.symm i).1 (a.symm i).2).2
  obtain ⟨J, Q, f, q, hJ, hQ, hf, hqQ, hqinj, hGq⟩ :=
    exists_product_coordinates_for_disjoint_essential_polygons hT G hcard hG hGΘ hdisj hess
  refine ⟨J, Q, f, q ∘ a, hJ, hQ, hf, fun e => hqQ (a e), hqinj.comp a.injective, ?_, ?_⟩
  · intro e
    simpa only [G, a.symm_apply_apply, Function.comp_apply] using hGq (a e)
  · intro e
    exact hcut.splitDiskImage_faceTorus_boundary hf₁ s e.1 e.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMeridianSystem.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDiskLocalization.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactCutFrame.disk_subset_vertexBall_of_boundary_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (hw : Section34Incident w.1 s.1) {D : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDT : D ⊆ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    (hJV : q '' stdSimplexBoundary 2 ⊆ section34CompactVertexBallImage src f₁ w)
    (hJdisj : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 s.1 →
      Disjoint (q '' stdSimplexBoundary 2) (section34CompactSplitDiskImage srcBd f₁ e)) :
    D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
      ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 s.1 →
        Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  obtain ⟨-, hf₁, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  have hDE : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 s.1 →
      Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
    intro e he
    have hcell := hcut.isPLCellOn_splitDiskImage hf₁ e
    have hmeet := (hcut.splitDiskImage_faceTorus_boundary hf₁ s e he).2.1
    have hBdT : section34CompactSplitDiskImage srcBd f₁ e ⊆
        frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :=
      fun x hx => (hmeet.symm.subset hx).1
    have hdis := hT.isPLTorus_frontier.disjoint_disk_of_essential_circle hq hDT
      hcell.isPLSphere_one_of_two hBdT (hJdisj e he).symm
      (hcut.splitDiskBoundary_is_essential hf₁ s e he).2
    exact Set.disjoint_left.mpr fun x hxD hxE =>
      Set.disjoint_left.mp hdis hxD (hmeet.subset ⟨hDT hxD, hxE⟩)
  have hDV : D ⊆ section34CompactVertexBallImage src f₁ w := by
    classical
    obtain ⟨n, v, -, hv, hadj, hnext, -, -, hU⟩ :=
      exists_cycle_order_compact_face_vertex_balls hcut hf₁ s
    obtain ⟨i₀, hi₀⟩ := (hv w).mp hw
    let O := ⋃ j ∈ {j : Fin (n + 3) | j ≠ i₀}, section34CompactVertexBallImage src f₁ (v j)
    have hO : IsClosed O := (Set.toFinite _).isClosed_biUnion fun j _ =>
      (hcut.isPLCellOn_vertexBallImage hf₁ (v j)).isCompact.isClosed
    have hcover : D ⊆ section34CompactVertexBallImage src f₁ (v i₀) ∪ O := by
      intro x hx
      have hxT := hT.isPolyhedron.isClosed.frontier_subset (hDT hx)
      rw [← hU] at hxT
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxT
      by_cases hji : j = i₀
      · exact Or.inl (hji ▸ hxj)
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, hxj⟩)
    have hinter : D ∩ (section34CompactVertexBallImage src f₁ (v i₀) ∩ O) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hxD, hx₀, hxO⟩
      obtain ⟨j, hji, hxj⟩ := mem_iUnion₂.mp hxO
      have hij := (hadj i₀ j hji.symm).mpr ⟨x, hx₀, hxj⟩
      obtain ⟨e, he, heq⟩ := hnext i₀ j hij
      exact Set.disjoint_left.mp (hDE e he) hxD (heq.symm.subset ⟨hx₀, hxj⟩)
    have hD : IsPLBall 2 D := ⟨q, hq⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hD.isConnected.isPreconnected
        (section34CompactVertexBallImage src f₁ (v i₀)) O
        (hcut.isPLCellOn_vertexBallImage hf₁ (v i₀)).isCompact.isClosed hO hcover hinter with
      hd | hd
    · rwa [hi₀] at hd
    · obtain ⟨x, hx⟩ := hq.isPLSphere_image_stdSimplexBoundary.nonempty
      have hxD : x ∈ D := by
        obtain ⟨a, ha, rfl⟩ := hx
        exact hq.bijOn.mapsTo ha.1
      have hxV : x ∈ section34CompactVertexBallImage src f₁ (v i₀) := hi₀.symm ▸ hJV hx
      exact (Set.notMem_empty x (hinter ▸ ⟨hxD, hxV, hd hxD⟩)).elim
  refine ⟨?_, hDE⟩
  rw [(hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier]
  have hVT : section34CompactVertexBallImage src f₁ w ⊆
      section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s :=
    fun x hx => mem_iUnion₂.mpr ⟨⟨(s, w), hw⟩, rfl, hx⟩
  exact fun x hx => ⟨subset_closure (hDV hx), fun hi => (hDT hx).2 (interior_mono hVT hi)⟩

theorem exists_vertex_disk_avoiding_other_face_seams
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {s t : Section34CompactSimplexIndex K 3} (hst : s ≠ t)
    (w : Section34CompactVertexIndex K K') (hwt : Section34Incident w.1 t.1)
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
    (hJdisj : ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 →
      Disjoint J (section34CompactSplitDiskImage srcBd f₁ e)) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = J ∧
        D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
        ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 →
          Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  have hsep := hinv.trace_circle_separates_other_face_torus hcut hgraph hst w hwt hJ hJP hJV hJN
  have hVT : section34CompactVertexBallImage src f₁ w ⊆
      section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t :=
    fun x hx => mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hx⟩
  have hTN : section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t ⊆
      ⋃ v, section34CompactVertexBallImage src f₁ v := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  have hJΘ : J ⊆
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t) :=
    fun x hx => ⟨subset_closure (hVT (hJV hx)), fun hi => (hJN hx).2 (interior_mono hTN hi)⟩
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest t
  obtain ⟨D, q, hq, hDT, hJq⟩ :=
    hT.isPLTorus_frontier.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hJ hJΘ hsep
  obtain ⟨hDV, hDE⟩ := hcut.disk_subset_vertexBall_of_boundary_subset hgraph t w hwt hq hDT
    (by rwa [← hJq]) (by simpa only [← hJq] using hJdisj)
  exact ⟨D, q, hq, hJq.symm, hDV, hDE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactDiskLocalization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem eventually_trace_eq_circle {ι : Type} [Finite ι] {F : ι → Set E3}
    (hF : ∀ i, IsPLSphere 1 (F i)) (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJU : J ⊆ ⋃ i, F i) {x : E3} (hx : x ∈ J) :
    ∀ᶠ y in 𝓝 x, y ∈ ⋃ i, F i ↔ y ∈ J := by
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hmem : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJU⟩
  obtain ⟨k, hk⟩ := hmem
  let O := (⋃ i ∈ {i | i ≠ k}, F i)ᶜ
  have hO : IsOpen O :=
    ((Set.toFinite _).isClosed_biUnion fun i _ => (hF i).isPolyhedron.isClosed).isOpen_compl
  have hxO : x ∈ O := by
    intro hbad
    obtain ⟨i, hik, hxi⟩ := mem_iUnion₂.mp hbad
    exact Set.disjoint_left.mp (hdis hik) hxi (hk.symm ▸ hx)
  filter_upwards [hO.mem_nhds hxO] with y hyO
  constructor
  · intro hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
    by_cases hik : i = k
    · exact hk ▸ hik ▸ hyi
    · exact (hyO (mem_iUnion₂.mpr ⟨i, hik, hyi⟩)).elim
  · intro hy
    exact mem_iUnion.mpr ⟨k, hk.symm ▸ hy⟩

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactFaceBallInvariants.disjoint_splitDiskImage_of_circle_subset_vertexBall
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
    (e : Section34CompactEdgeIndex K K') :
    Disjoint J (section34CompactSplitDiskImage src f₁ e) := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  have hV : ∀ v, IsPLBall 3 (section34CompactVertexBallImage src f₁ v) :=
    fun v => (hcut.isPLCellOn_vertexBallImage hf₁ v).isPLBall_three
  apply Set.disjoint_left.mpr
  intro x hxJ hxE
  have hxγ : x ∈ section34CompactSplitDiskImage srcBd f₁ e := by
    by_contra hnot
    exact (hJN hxJ).2 (hcut.splitDiskImage_sdiff_subset_interior hf₁ e ⟨hxE, hnot⟩)
  have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hxE (hJV hxJ)
  obtain ⟨u, hwu, hends, heq⟩ : ∃ u : Section34CompactVertexIndex K K', w ≠ u ∧
      (e.1 : Set E3) = (w.1 : Set E3) ∪ (u.1 : Set E3) ∧
      section34CompactSplitDiskImage src f₁ e =
        section34CompactVertexBallImage src f₁ w ∩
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
  obtain ⟨ι, hι, F, hF, hdis, htrace, -⟩ :=
    exists_finite_trace_circles_of_crossings hcut hf₁ hinv s
  have : Finite ι := hι
  have hJtrace : J ⊆ ⋃ i, F i := fun y hy => htrace.subset ⟨hJP hy, hJN hy⟩
  have hlocalJ := eventually_trace_eq_circle hF hdis hJ hJtrace hxJ
  rw [← htrace] at hlocalJ
  obtain ⟨-, -, -, -, -, hcross, -⟩ := id hinv
  have hc : HasPLCurveCrossingOnAt (frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
      (fblBd s ∩ frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
      (section34CompactSplitDiskImage srcBd f₁ e) x := hcross s e x ⟨hJP hxJ, hxγ⟩
  obtain ⟨q, hq, hqb⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hq' : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
      (section34CompactVertexBallImage src f₁ w ∩
        section34CompactVertexBallImage src f₁ u) := heq ▸ hq
  have hDU : section34CompactVertexBallImage src f₁ w ∩
      section34CompactVertexBallImage src f₁ u ⊆
        frontier (section34CompactVertexBallImage src f₁ u) := by
    have hD : IsPLBall 2 (section34CompactVertexBallImage src f₁ u ∩
        section34CompactVertexBallImage src f₁ w) := by
      rw [inter_comm]
      exact ⟨q, hq'⟩
    rw [inter_comm]
    exact (hV w).inter_subset_frontier_of_isPLBall hD (by decide)
  have hc' := hc.congr hlocal hlocalJ
    (Filter.Eventually.of_forall fun y => by rw [hqb])
  exact hc'.not_subset_of_ball_seam (hV w).isPolyhedron.isClosed
    (hV u).isPolyhedron.isClosed (hV u).isPLSphere_frontier hq' hDU hJV

theorem exists_vertex_disk_avoiding_other_face_split_disks
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    {s t : Section34CompactSimplexIndex K 3} (hst : s ≠ t)
    (w : Section34CompactVertexIndex K K') (hwt : Section34Incident w.1 t.1)
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v)) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = J ∧
        D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
        ∀ e : Section34CompactEdgeIndex K K', Section34Incident e.1 t.1 →
          Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  exact exists_vertex_disk_avoiding_other_face_seams hinv hcut hgraph hst w hwt hJ hJP hJV hJN
    fun e _ => (hinv.disjoint_splitDiskImage_of_circle_subset_vertexBall hcut hgraph.2.1
      s w hJ hJP hJV hJN e).mono_right
        (hcut.isPLCellOn_splitDiskImage hgraph.2.1 e).boundary_subset

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactVertexTrace.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactLinkPropagation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {α : Type*}

private theorem incident_edges_share_other_face_of_subdivision_vertex
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (hws : Section34Incident w.1 s.1) {v : E3} (hwv : w.1 = {v}) (hv : {v} ∉ K.faces)
    {e : Section34CompactEdgeIndex K K'} (hwe : w.1 ⊆ e.1) :
    ∃ t : Section34CompactSimplexIndex K 3, t ≠ s ∧
      ∀ d : Section34CompactEdgeIndex K K', w.1 ⊆ d.1 → Section34Incident d.1 t.1 := by
  classical
  have hsub := hcut.2.2.2.2.1
  obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_compact_edge hsub e
  have hvw : v ∈ w.1 := hwv.symm ▸ Finset.mem_singleton_self v
  obtain ⟨σ, hσ, hvσ⟩ := exists_face_mem_openSimplex K
    (K.convexHull_subset_space hE (heE (hwe hvw)))
  have hσE := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hE hvσ (heE (hwe hvw))
  have hσcard : σ.card = 2 := by
    have hle : σ.card ≤ 2 := hEcard ▸ Finset.card_le_card hσE
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hσ)
    have hne : σ.card ≠ 1 := by
      intro h1
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have hva : v = a := by
        have hvc := openSimplex_subset_convexHull σ hvσ
        simpa only [ha, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hvc
      exact hv (by simpa only [ha, hva] using hσ)
    omega
  have hσs := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ s.2.1 hvσ (hws hvw)
  obtain ⟨t, hts, hσt⟩ := exists_other_face_of_edge_subset hcut s hσcard hσs
  refine ⟨t, hts, fun d hwd => ?_⟩
  obtain ⟨D, hD, hDcard, hdD⟩ := exists_coarse_edge_of_compact_edge hsub d
  have hσD := face_subset_of_mem_openSimplex_of_mem_convexHull K hσ hD hvσ (hdD (hwd hvw))
  have heq : σ = D := Finset.eq_of_subset_of_card_le hσD (by rw [hσcard, hDcard])
  rw [← heq] at hdD
  exact hdD.trans (convexHull_mono (Finset.coe_subset.mpr hσt))

theorem Section34CompactCutFrame.eq_on_incident_edges_of_eq_on_other_faces
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    (hws : Section34Incident w.1 s.1) (c : Section34CompactEdgeIndex K K' → α)
    (hface : ∀ t : Section34CompactSimplexIndex K 3, t ≠ s →
      ∀ e d : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d) :
    ∀ e d : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → w.1 ⊆ d.1 → c e = c d := by
  classical
  let _ : DecidableEq E3 := fun a b => Classical.propDecidable (a = b)
  obtain ⟨v, hwv⟩ := Finset.card_eq_one.mp w.2.2.1
  by_cases hv : ({v} : Finset E3) ∈ K.faces
  swap
  · intro e d hwe hwd
    obtain ⟨t, hts, ht⟩ :=
      incident_edges_share_other_face_of_subdivision_vertex hcut s w hws hwv hv hwe
    exact hface t hts e d hwe hwd (ht e hwe) (ht d hwd)
  obtain ⟨-, hKfin, hK'fin, hKm, hsub, -⟩ := id hcut
  let L := SimplicialComplex.geometricLink K {v}
  have : Finite L.faces := (hKfin.subset (geometricLink_faces_subset K {v})).to_subtype
  have hL : IsCombinatorialManifoldWithBoundary 2 L ∧ IsConnected L.space := by
    rcases hKm v hv with hS | hB
    · exact ⟨hS.isCombinatorialManifold.isCombinatorialManifoldWithBoundary, hS.isConnected⟩
    · exact ⟨hB.isCombinatorialManifoldWithBoundary, hB.isConnected⟩
  have hneighbor : ∀ x : L.vertices, (x : E3) ≠ v ∧ ({v, (x : E3)} : Finset E3) ∈ K.faces := by
    intro x
    obtain ⟨-, hvx, hpair⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton K v {(x : E3)}).mp x.2
    exact ⟨fun h => hvx (by simp [h]), by simpa using hpair⟩
  choose f hfw hfE hfuniq using fun x : L.vertices =>
    exists_unique_compact_edge_at_coarse_edge hsub hK'fin w hwv
      (hneighbor x).2 (Finset.card_pair (hneighbor x).1.symm) (by simp)
  have hsurj : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → ∃ x, e = f x := by
    intro e hwe
    obtain ⟨E, hE, hEcard, heE⟩ := exists_coarse_edge_of_compact_edge hsub e
    have hvE : v ∈ E := mem_of_mem_convexHull_of_singleton_mem K hv hE
      (heE (hwe (hwv.symm ▸ Finset.mem_singleton_self v)))
    have hcard : (E.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvE, hEcard]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have hAE : a ∈ E.erase v := ha.symm ▸ Finset.mem_singleton_self a
    have hEa : E = {v, a} := by rw [← Finset.insert_erase hvE, ha]
    have haL : ({a} : Finset E3) ∈ L.faces := by
      apply (SimplicialComplex.mem_geometricLink_singleton K v {a}).mpr
      refine ⟨by simp, ?_, ?_⟩
      · simpa only [Finset.mem_singleton] using (Finset.mem_erase.mp hAE).1.symm
      · simpa only [hEa] using hE
    exact ⟨⟨a, haL⟩, hfuniq ⟨a, haL⟩ e hwe (by rwa [← hEa])⟩
  have hvs : v ∈ s.1 := mem_of_mem_convexHull_of_singleton_mem K hv s.2.1
    (hws (hwv.symm ▸ Finset.mem_singleton_self v))
  have hcard : (s.1.erase v).card = 2 := by rw [Finset.card_erase_of_mem hvs, s.2.2]
  obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp hcard
  have habL : ({a, b} : Finset E3) ∈ L.faces := by
    apply (SimplicialComplex.mem_geometricLink_singleton K v {a, b}).mpr
    refine ⟨by simp, ?_, ?_⟩
    · rw [← hsab]
      exact Finset.notMem_erase v s.1
    · rw [← hsab, Finset.insert_erase hvs]
      exact s.2.1
  let a' : L.vertices := ⟨a, L.down_closed habL (by simp) (Finset.singleton_nonempty a)⟩
  let b' : L.vertices := ⟨b, L.down_closed habL (by simp) (Finset.singleton_nonempty b)⟩
  have habG : (SimplicialComplex.edgeGraph L).Adj a' b' :=
    ⟨fun h => hab (congrArg Subtype.val h), habL⟩
  let G := (SimplicialComplex.edgeGraph L).deleteEdges {s(a', b')}
  have hG : G.Connected :=
    edgeGraph_connected_delete_edge_of_isCombinatorialManifoldWithBoundary L hL.1 hL.2 habG
  have hstep : ∀ p q : L.vertices, G.Adj p q → c (f p) = c (f q) := by
    intro p q hpq
    rw [SimpleGraph.deleteEdges_adj] at hpq
    have hpq' : (p : E3) ≠ (q : E3) := fun h => hpq.1.1 (Subtype.ext h)
    obtain ⟨-, hvpq, htri⟩ :=
      (SimplicialComplex.mem_geometricLink_singleton K v {(p : E3), (q : E3)}).mp hpq.1.2
    let t : Section34CompactSimplexIndex K 3 :=
      ⟨insert v {(p : E3), (q : E3)}, htri,
        by rw [Finset.card_insert_of_notMem hvpq, Finset.card_pair hpq']⟩
    have hts : t ≠ s := by
      intro hts
      have heq := congrArg (fun z : Finset E3 => z.erase v) (congrArg Subtype.val hts)
      change (insert v ({(p : E3), (q : E3)} : Finset E3)).erase v = s.1.erase v at heq
      rw [Finset.erase_insert hvpq, hsab] at heq
      have hset : ({(p : E3), (q : E3)} : Set E3) = {a, b} := by
        simpa only [Finset.coe_pair] using congrArg (fun z : Finset E3 => (z : Set E3)) heq
      apply hpq.2
      rw [mem_singleton_iff, Sym2.eq_iff]
      rcases Set.pair_eq_pair_iff.mp hset with ⟨hpa, hqb⟩ | ⟨hpb, hqa⟩
      · exact Or.inl ⟨Subtype.ext hpa, Subtype.ext hqb⟩
      · exact Or.inr ⟨Subtype.ext hpb, Subtype.ext hqa⟩
    apply hface t hts (f p) (f q) (hfw p) (hfw q)
    · refine (hfE p).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
    · refine (hfE q).trans (convexHull_mono ?_)
      rw [Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨by simp [t], singleton_subset_iff.mpr (by simp [t])⟩
  have hpath : ∀ p q : L.vertices, G.Reachable p q → c (f p) = c (f q) := by
    intro p q ⟨path⟩
    induction path with
    | nil => rfl
    | @cons p r q hpr path ih => exact (hstep p r hpr).trans ih
  intro e d hwe hwd
  obtain ⟨p, rfl⟩ := hsurj e hwe
  obtain ⟨q, rfl⟩ := hsurj d hwd
  exact hpath p q (hG.preconnected p q)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactLinkPropagation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMouthAvoidance.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactCutFrame.splitDiskImage_subset_vertexBallBoundary
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (w : Section34CompactVertexIndex K K') (e : Section34CompactEdgeIndex K K')
    (hwe : w.1 ⊆ e.1) :
    section34CompactSplitDiskImage src f₁ e ⊆ section34CompactVertexBallImage srcBd f₁ w := by
  obtain ⟨a, b, -, heab, heq⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  obtain ⟨q, hq, -⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  have hD : IsPLBall 2 (section34CompactVertexBallImage src f₁ a ∩
      section34CompactVertexBallImage src f₁ b) := ⟨q, heq ▸ hq⟩
  rw [(hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier, heq]
  rcases eq_or_eq_of_section34CompactVertexIndex_subset e heab hwe with rfl | rfl
  · exact (hcut.isPLCellOn_vertexBallImage hf₁ b).isPLBall_three
      |>.inter_subset_frontier_of_isPLBall hD (by decide)
  · rw [inter_comm]
    exact (hcut.isPLCellOn_vertexBallImage hf₁ a).isPLBall_three
      |>.inter_subset_frontier_of_isPLBall (inter_comm _ _ ▸ hD) (by decide)

theorem exists_vertex_disk_avoiding_all_split_disks
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (s : Section34CompactSimplexIndex K 3) (w : Section34CompactVertexIndex K K')
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v)) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = J ∧
        D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
        ∀ e : Section34CompactEdgeIndex K K',
          Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  classical
  have hf₁ := hgraph.2.1
  have hcell := hcut.isPLCellOn_vertexBallImage hf₁ w
  have hS : IsPLSphere 2 (section34CompactVertexBallImage srcBd f₁ w) := by
    rw [hcell.boundary_eq_frontier]
    exact hcell.isPLBall_three.isPLSphere_frontier
  have hJS : J ⊆ section34CompactVertexBallImage srcBd f₁ w := by
    rw [hcell.boundary_eq_frontier]
    intro x hx
    exact ⟨subset_closure (hJV hx), fun hi =>
      (hJN hx).2 (interior_mono (subset_iUnion _ w) hi)⟩
  have hJE : ∀ e : Section34CompactEdgeIndex K K',
      Disjoint J (section34CompactSplitDiskImage src f₁ e) :=
    hinv.disjoint_splitDiskImage_of_circle_subset_vertexBall hcut hf₁ s w hJ hJP hJV hJN
  have hws : Section34Incident w.1 s.1 := by
    by_contra hnot
    obtain ⟨x, hx⟩ := hJ.nonempty
    exact Set.notMem_empty x (hinv.2.2.1 s w hnot ▸ ⟨(hinv.1 s).boundary_subset (hJP hx), hJV hx⟩)
  choose p hp using fun e : Section34CompactEdgeIndex K K' =>
    (hcut.isPLCellOn_splitDiskImage hf₁ e).nonempty
  let S := section34CompactVertexBallImage srcBd f₁ w \ J
  let c := fun e : Section34CompactEdgeIndex K K' => connectedComponentIn S (p e)
  have hDE : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      section34CompactSplitDiskImage src f₁ e ⊆ S := by
    intro e hwe x hx
    exact ⟨hcut.splitDiskImage_subset_vertexBallBoundary hf₁ w e hwe hx,
      fun hxJ => Set.disjoint_left.mp (hJE e) hxJ hx⟩
  have hface : ∀ t : Section34CompactSimplexIndex K 3, t ≠ s →
      ∀ e d : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 → w.1 ⊆ d.1 →
        Section34Incident e.1 t.1 → Section34Incident d.1 t.1 → c e = c d := by
    intro t hts e d hwe hwd het hdt
    have hwt : Section34Incident w.1 t.1 := (Finset.coe_subset.mpr hwe).trans het
    obtain ⟨D, q, hq, hqJ, hDS, hDdis⟩ :=
      exists_vertex_disk_avoiding_other_face_split_disks hinv hcut hgraph hts.symm
        w hwt hJ hJP hJV hJN
    have hconn := hS.isConnected_sdiff_of_isPLBall_two (show IsPLBall 2 D from ⟨q, hq⟩) hDS
    have hJW : J ⊆ D := by
      rw [← hqJ, ← hq.image_eq]
      exact image_mono fun x hx => hx.1
    have hsub : section34CompactVertexBallImage srcBd f₁ w \ D ⊆ S :=
      fun x hx => ⟨hx.1, fun hxJ => hx.2 (hJW hxJ)⟩
    have hpe : p e ∈ section34CompactVertexBallImage srcBd f₁ w \ D :=
      ⟨(hDE e hwe (hp e)).1, fun hxD => Set.disjoint_left.mp (hDdis e het) hxD (hp e)⟩
    have hpd : p d ∈ section34CompactVertexBallImage srcBd f₁ w \ D :=
      ⟨(hDE d hwd (hp d)).1, fun hxD => Set.disjoint_left.mp (hDdis d hdt) hxD (hp d)⟩
    exact (connectedComponentIn_eq
      (hconn.isPreconnected.subset_connectedComponentIn hpe hsub hpd))
  have hconstant := hcut.eq_on_incident_edges_of_eq_on_other_faces s w hws c hface
  obtain ⟨e₀, _, -, -, -, hwe₀, -⟩ :=
    exists_section34CompactEdgeIndex_pair_of_incident hcut.2.2.2.2.1 hcut.2.2.1 s w hws
  let Y := c e₀
  have hYS : Y ⊆ S := connectedComponentIn_subset _ _
  have hEY : ∀ e : Section34CompactEdgeIndex K K', w.1 ⊆ e.1 →
      section34CompactSplitDiskImage src f₁ e ⊆ Y := by
    intro e hwe x hx
    obtain ⟨q, hq, -⟩ := (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
    have hD : IsPLBall 2 (section34CompactSplitDiskImage src f₁ e) := ⟨q, hq⟩
    have hmem := hD.isConnected.isPreconnected.subset_connectedComponentIn (hp e) (hDE e hwe) hx
    change x ∈ c e at hmem
    change x ∈ c e₀
    rwa [hconstant e e₀ hwe hwe₀] at hmem
  have hYJ : Disjoint Y J := Set.disjoint_left.mpr fun x hx hxJ => (hYS hx).2 hxJ
  obtain ⟨D, q, hq, hDS, hYD, hqJ⟩ :=
    hS.exists_isPLBall_with_boundary_disjoint_of_isPreconnected isPreconnected_connectedComponentIn
      (hYS.trans sdiff_subset) hJ hJS hYJ
  refine ⟨D, q, hq, hqJ, hDS, fun e => ?_⟩
  by_cases hwe : w.1 ⊆ e.1
  · exact (hYD.mono_left (hEY e hwe)).symm
  · refine Set.disjoint_left.mpr fun x hxD hxE => hwe ?_
    exact hcut.subset_of_mem_splitDiskImage hf₁ hxE (hcell.boundary_subset (hDS hxD))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactMouthAvoidance.lean ======
