-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34DistinguishedComponents.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorRegionTrapping.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingRimSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34RimAnchoredTrapping.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingSideConnectivity
import Submission.DG.Topology.PiecewiseLinear.Section34AnnulusCircleDichotomy
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialGenerator

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34DistinguishedComponents.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}


theorem exists_section34_distinguished_interior_anchors
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ a ∈ G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1),
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
      (∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
        z ∈ connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a) ∧
      ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
        z ∈ connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b := by
  have hlocal := section34_inside_local_sides hprep hpack e
  have hBclosed := (section34_second_annulus_isCompact hprep hpack e).isClosed
  obtain ⟨-, -, -, -, hCp, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hG, -, -, -, hin, hout, -⟩ := hpack
  obtain ⟨a, ha, hside⟩ := hin e
  obtain ⟨b, hb, hbside⟩ := hout e
  obtain ⟨V, -, -, hconn, hacl⟩ := hlocal a ha
  have hclsub : closure (G (ends e).2 '' Bb e ∩
      interior (G (ends e).1 '' Cp (ends e).1) ∩ V) ⊆
      G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1 :=
    closure_minimal (fun z hz => ⟨hz.1.1, interior_subset hz.1.2⟩)
      (hBclosed.inter ((hCp _).image (hG _)).isCompact.isClosed)
  have hcc := hconn.closure.subset_connectedComponentIn hacl hclsub
  obtain ⟨z, hz⟩ := closure_nonempty_iff.mp ⟨a, hacl⟩
  have hza := hcc (subset_closure hz)
  refine ⟨z, hz.1, b, hb, ?_, hbside⟩
  intro w hw hwT
  rw [← connectedComponentIn_eq hza]
  exact hside w hw hwT

theorem section34_trace_free_component_trapped_of_anchor_avoidance
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {a b y : M₂}
    (ha : a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1)
    (hb : b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1)
    (hinside : ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
      z ∈ connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a)
    (houtside : ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
      z ∈ connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b)
    (hy : y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1)
    (havoidA : a ∉ closure (connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y))
    (havoidB : b ∉ closure (connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y)) :
    closure (connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) y) ⊆ Tp e := by
  have hclosed := (section34_inner_tube_isCompact hprep hpack e).isClosed
  apply closure_minimal ?_ hclosed
  intro z hz
  by_contra hzT
  have hzB := (connectedComponentIn_subset _ _ hz).1
  rcases section34_trace_free_component_side hprep hpack e y with hin | hout
  · have hyi := hin (mem_connectedComponentIn hy)
    have hzclosed := hinside z ⟨hzB, interior_subset (hin hz)⟩ hzT
    have heq := section34_inside_component_closure_eq hprep hpack e y ⟨hy.1, hyi⟩
    have hzcomp := heq ▸ subset_closure hz
    have hacomp : a ∈ connectedComponentIn
        (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y := by
      rw [connectedComponentIn_eq hzcomp, ← connectedComponentIn_eq hzclosed]
      exact mem_connectedComponentIn ha
    exact havoidA (heq.symm ▸ hacomp)
  · have hyo := hout (mem_connectedComponentIn hy)
    have hzclosed := houtside z ⟨hzB, hout hz⟩ hzT
    have heq := section34_trace_free_component_eq_outside hprep hpack e y ⟨hy.1, hyo⟩
    have hzcomp := heq ▸ hz
    have hbcomp : b ∈ connectedComponentIn
        (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y := by
      rw [connectedComponentIn_eq hzcomp, ← connectedComponentIn_eq hzclosed]
      exact mem_connectedComponentIn hb
    exact havoidB (subset_closure (heq.symm ▸ hbcomp))


theorem section34_region_subset_inner_tube_of_anchor_avoidance
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {a b : M₂} {R : Set M₂}
    (ha : a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1)
    (hb : b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1)
    (hinside : ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
      z ∈ connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a)
    (houtside : ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
      z ∈ connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b)
    (hR : IsClosed R) (hconn : IsPreconnected R)
    (hRB : R ⊆ G (ends e).2 '' CpBd (ends e).2)
    (hmeet : (R ∩ G (ends e).2 '' Bb e).Nonempty)
    (hcomponent : ∀ z ∈ R \ G (ends e).1 '' CpBd (ends e).1,
      connectedComponentIn
        (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).1 '' CpBd (ends e).1) z ⊆ R)
    (haR : a ∉ R) (hbR : b ∉ R) : R ⊆ G (ends e).2 '' Bb e ∩ Tp e := by
  have hinsideEq := section34_inside_component_closure_eq hprep hpack e
  have houtsideEq := section34_trace_free_component_eq_outside hprep hpack e
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, htrace, -, hends, -, hG, -⟩ := hpack
  have hBbB : G (ends e).2 '' Bb e ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    image_mono (hBb e).1
  have hRT : R ∩ G (ends e).2 '' Bb e ⊆ Tp e := by
    intro z hz
    by_contra hzT
    have hzBd : z ∉ G (ends e).1 '' CpBd (ends e).1 :=
      fun hzBd => hzT (interior_subset (htrace e ⟨hzBd, hRB hz.1⟩).2)
    have hcc : connectedComponentIn
        (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) z ⊆ R :=
      (connectedComponentIn_mono z (sdiff_subset_sdiff_left hBbB)).trans
        (hcomponent z ⟨hz.1, hzBd⟩)
    by_cases hzA : z ∈ G (ends e).1 '' Cp (ends e).1
    · have hzi : z ∈ interior (G (ends e).1 '' Cp (ends e).1) := by
        by_contra hnot
        apply hzBd
        rw [((hCp _).image (hG _)).boundary_eq_frontier]
        exact ⟨subset_closure hzA, hnot⟩
      have hzcomp := hinside z ⟨hz.2, hzA⟩ hzT
      have hacomp : a ∈ connectedComponentIn
          (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) z := by
        rw [← connectedComponentIn_eq hzcomp]
        exact mem_connectedComponentIn ha
      rw [← hinsideEq z ⟨hz.2, hzi⟩] at hacomp
      exact haR (closure_minimal hcc hR hacomp)
    · have hzcomp := houtside z ⟨hz.2, hzA⟩ hzT
      have hbcomp : b ∈ connectedComponentIn
          (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) z := by
        rw [← connectedComponentIn_eq hzcomp]
        exact mem_connectedComponentIn hb
      rw [← houtsideEq z ⟨hz.2, hzA⟩] at hbcomp
      exact hbR (hcc hbcomp)
  have hRends : Disjoint R (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    refine disjoint_left.mpr fun z hzR hzends => ?_
    have hzBb := union_subset hann.first_subset hann.second_subset hzends
    rw [← image_union] at hzends
    exact disjoint_left.mp (hends e).2 hzends (hRT ⟨hzR, hzBb⟩)
  have hRBb := ((hCp _).image (hG _)).subset_annulus_of_isPreconnected_of_disjoint_boundary
    hann hBbB hRB hconn hmeet hRends
  exact fun z hz => ⟨hRBb hz, hRT ⟨hz, hRBb hz⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34DistinguishedComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorRegionTrapping.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_region_subset_inner_tube_interior_of_anchor_avoidance
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {a b : M₂} {R : Set M₂}
    (ha : a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1)
    (hb : b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1)
    (hin : ∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      y ∉ connectedComponentIn
        (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
      closure (connectedComponentIn
        (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    (hout : ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
      y ∉ connectedComponentIn
        (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
      closure (connectedComponentIn
        (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    (hR : IsClosed R) (hconn : IsPreconnected R)
    (hRB : R ⊆ G (ends e).2 '' CpBd (ends e).2)
    (hmeet : (R ∩ G (ends e).2 '' Bb e).Nonempty)
    (hcomponent : ∀ z ∈ R \ G (ends e).1 '' CpBd (ends e).1,
      connectedComponentIn
        (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).1 '' CpBd (ends e).1) z ⊆ R)
    (haR : a ∉ R) (hbR : b ∉ R) : R ⊆ G (ends e).2 '' Bb e ∩ interior (Tp e) := by
  have hinside : ∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
      z ∈ connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a := by
    intro z hz hzT
    by_contra hn
    exact hzT (interior_subset (hin z hz hn (subset_closure (mem_connectedComponentIn hz))))
  have houtside : ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
      z ∈ connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b := by
    intro z hz hzT
    by_contra hn
    exact hzT (interior_subset (hout z hz hn (subset_closure (mem_connectedComponentIn hz))))
  have hbase := section34_region_subset_inner_tube_of_anchor_avoidance hprep hpack e
    ha hb hinside houtside hR hconn hRB hmeet hcomponent haR hbR
  have hinsideEq := section34_inside_component_closure_eq hprep hpack e
  have houtsideEq := section34_trace_free_component_eq_outside hprep hpack e
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, htrace, -, -, -, hG, -⟩ := hpack
  have hBbB : G (ends e).2 '' Bb e ⊆ G (ends e).2 '' CpBd (ends e).2 :=
    image_mono (hBb e).1
  intro z hz
  have hzB := (hbase hz).1
  refine ⟨hzB, ?_⟩
  by_cases hzBd : z ∈ G (ends e).1 '' CpBd (ends e).1
  · exact (htrace e ⟨hzBd, hRB hz⟩).2
  have hcc : connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) z ⊆ R :=
    (connectedComponentIn_mono z (sdiff_subset_sdiff_left hBbB)).trans
      (hcomponent z ⟨hz, hzBd⟩)
  by_cases hzA : z ∈ G (ends e).1 '' Cp (ends e).1
  · have hzi : z ∈ interior (G (ends e).1 '' Cp (ends e).1) := by
      by_contra hnot
      apply hzBd
      rw [((hCp _).image (hG _)).boundary_eq_frontier]
      exact ⟨subset_closure hzA, hnot⟩
    have hnot : z ∉ connectedComponentIn
        (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a := by
      intro hzcomp
      have hacomp : a ∈ connectedComponentIn
          (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) z := by
        rw [← connectedComponentIn_eq hzcomp]
        exact mem_connectedComponentIn ha
      rw [← hinsideEq z ⟨hzB, hzi⟩] at hacomp
      exact haR (closure_minimal hcc hR hacomp)
    exact hin z ⟨hzB, hzA⟩ hnot (subset_closure (mem_connectedComponentIn ⟨hzB, hzA⟩))
  · have hnot : z ∉ connectedComponentIn
        (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b := by
      intro hzcomp
      have hbcomp : b ∈ connectedComponentIn
          (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) z := by
        rw [← connectedComponentIn_eq hzcomp]
        exact mem_connectedComponentIn hb
      rw [← houtsideEq z ⟨hzB, hzA⟩] at hbcomp
      exact hbR (hcc hbcomp)
    exact hout z ⟨hzB, hzA⟩ hnot (subset_closure (mem_connectedComponentIn ⟨hzB, hzA⟩))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34InteriorRegionTrapping.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingRimSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem closure_connectedComponentIn_subset_of_closed_partition
    {X : Type*} [TopologicalSpace X] {S T D₀ D₁ J : Set X}
    (h₀ : IsClosed D₀) (h₁ : IsClosed D₁) (hU : D₀ ∪ D₁ = S)
    (hI : D₀ ∩ D₁ = J) (hTS : T ⊆ S) (hTJ : Disjoint T J)
    {x : X} (hx : x ∈ T) (hx₀ : x ∈ D₀) :
    closure (connectedComponentIn T x) ⊆ D₀ := by
  have hsub := connectedComponentIn_subset T x
  have hcover : connectedComponentIn T x ⊆ D₀ ∪ D₁ := hU.symm ▸ hsub.trans hTS
  have hdis : connectedComponentIn T x ∩ (D₀ ∩ D₁) = ∅ := by
    rw [hI]
    exact (hTJ.mono_left hsub).inter_eq
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_connectedComponentIn
      D₀ D₁ h₀ h₁ hcover hdis with h | h
  · exact closure_minimal h h₀
  · exact False.elim (disjoint_left.mp hTJ hx (hI.subset ⟨hx₀, h (mem_connectedComponentIn hx)⟩))

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem section34_second_rims_disjoint_first_boundary
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    Disjoint (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e)
      (G (ends e).1 '' CpBd (ends e).1) := by
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := hprep
  obtain ⟨-, -, -, -, -, -, hmeet, -, hdis, -⟩ := hpack
  have hRdis : Disjoint (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) (Tp e) := by
    rw [← image_union]
    exact (hdis e).2
  refine disjoint_left.mpr fun x hxR hxA => ?_
  have hxB := (union_subset hann.first_subset hann.second_subset) hxR
  exact disjoint_left.mp hRdis hxR
    (interior_subset (hmeet e ⟨hxA, image_mono (hBb e).1 hxB⟩).2)

theorem section34_opposite_second_rim_sides_of_essential_circle
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    (hess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e) :
    (G (ends e).2 '' Bb₀ e ⊆ interior (G (ends e).1 '' Cp (ends e).1) ∧
      G (ends e).2 '' Bb₁ e ⊆ (G (ends e).1 '' Cp (ends e).1)ᶜ) ∨
    (G (ends e).2 '' Bb₀ e ⊆ (G (ends e).1 '' Cp (ends e).1)ᶜ ∧
      G (ends e).2 '' Bb₁ e ⊆ interior (G (ends e).1 '' Cp (ends e).1)) := by
  obtain ⟨D₀, D₁, hDU, hDI, hD₀, hD₁, hR₀, hR₁⟩ :=
    (section34_piercing_circle_disk_or_separating_ends hprep hpack e hi).resolve_left hess
  have hann := (section34_piercing_annuli hprep hpack e).2
  have hRdis := section34_second_rims_disjoint_first_boundary hprep hpack e
  obtain ⟨a, ha⟩ := hann.ends_nonempty.1
  obtain ⟨b, hb⟩ := hann.ends_nonempty.2
  have haT : a ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1 :=
    ⟨hann.first_subset ha, disjoint_left.mp hRdis (Or.inl ha)⟩
  have hbT : b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1 :=
    ⟨hann.second_subset hb, disjoint_left.mp hRdis (Or.inr hb)⟩
  have hR₀C : G (ends e).2 '' Bb₀ e ⊆ connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) a :=
    hann.isPreconnected_ends.1.subset_connectedComponentIn ha
      (fun _ hy => ⟨hann.first_subset hy, disjoint_left.mp hRdis (Or.inl hy)⟩)
  have hR₁C : G (ends e).2 '' Bb₁ e ⊆ connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) b :=
    hann.isPreconnected_ends.2.subset_connectedComponentIn hb
      (fun _ hy => ⟨hann.second_subset hy, disjoint_left.mp hRdis (Or.inr hy)⟩)
  have hside₀ := (section34_trace_free_component_side hprep hpack e a).imp
    (fun h => hR₀C.trans h) (fun h => hR₀C.trans h)
  have hside₁ := (section34_trace_free_component_side hprep hpack e b).imp
    (fun h => hR₁C.trans h) (fun h => hR₁C.trans h)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAa, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, -, -, hBdis, -, -, -, -, -, hinside, houtside, -, hPg, -⟩ :=
    id hpack
  have hRdisT : Disjoint (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) (Tp e) := by
    rw [← image_union]
    exact (hBdis e).2
  have haNotT : a ∉ Tp e := disjoint_left.mp hRdisT (Or.inl ha)
  have hbNotT : b ∉ Tp e := disjoint_left.mp hRdisT (Or.inr hb)
  have hAaBd : Aa e ⊆ CpBd (ends e).1 := by
    rw [(hAa e).1]
    exact inter_subset_left
  have hJBd : Pg e i ⊆ G (ends e).1 '' CpBd (ends e).1 :=
    fun _ hy => image_mono hAaBd (image_mono sdiff_subset ((hPg e i hi).2 hy).1)
  have hcap : closure (connectedComponentIn
      (G (ends e).2 '' Bb e \ G (ends e).1 '' CpBd (ends e).1) a) ⊆ D₀ := by
    apply closure_connectedComponentIn_subset_of_closed_partition hD₀.isCompact.isClosed
      hD₁.isCompact.isClosed hDU hDI (sdiff_subset.trans (image_mono (hBb e).1))
      (disjoint_left.mpr fun x hx hxJ => hx.2 (hJBd hxJ)) haT (hR₀ ha)
  have hbNotD₀ : b ∉ D₀ := fun hbD => hbT.2 (hJBd (hDI.subset ⟨hbD, hR₁ hb⟩))
  have hnotin : ¬ (a ∈ interior (G (ends e).1 '' Cp (ends e).1) ∧
      b ∈ interior (G (ends e).1 '' Cp (ends e).1)) := by
    rintro ⟨haA, hbA⟩
    obtain ⟨z, -, hcomp⟩ := hinside e
    have haC := hcomp a ⟨haT.1, interior_subset haA⟩ haNotT
    have hbC := hcomp b ⟨hbT.1, interior_subset hbA⟩ hbNotT
    have hba : b ∈ connectedComponentIn
        (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a :=
      (connectedComponentIn_eq haC) ▸ hbC
    exact hbNotD₀ (hcap ((section34_inside_component_closure_eq hprep hpack e a
      ⟨haT.1, haA⟩).symm ▸ hba))
  have hnotout : ¬ (a ∈ (G (ends e).1 '' Cp (ends e).1)ᶜ ∧
      b ∈ (G (ends e).1 '' Cp (ends e).1)ᶜ) := by
    rintro ⟨haA, hbA⟩
    obtain ⟨z, -, hcomp⟩ := houtside e
    have haC := hcomp a ⟨haT.1, haA⟩ haNotT
    have hbC := hcomp b ⟨hbT.1, hbA⟩ hbNotT
    have hba : b ∈ connectedComponentIn
        (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) a :=
      (connectedComponentIn_eq haC) ▸ hbC
    exact hbNotD₀ (hcap (subset_closure
      ((section34_trace_free_component_eq_outside hprep hpack e a ⟨haT.1, haA⟩).symm ▸ hba)))
  rcases hside₀ with h₀ | h₀ <;> rcases hside₁ with h₁ | h₁
  · exact False.elim (hnotin ⟨h₀ ha, h₁ hb⟩)
  · exact Or.inl ⟨h₀, h₁⟩
  · exact Or.inr ⟨h₀, h₁⟩
  · exact False.elim (hnotout ⟨h₀ ha, h₁ hb⟩)

theorem section34_opposite_second_rim_sides
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    (G (ends e).2 '' Bb₀ e ⊆ interior (G (ends e).1 '' Cp (ends e).1) ∧
      G (ends e).2 '' Bb₁ e ⊆ (G (ends e).1 '' Cp (ends e).1)ᶜ) ∨
    (G (ends e).2 '' Bb₀ e ⊆ (G (ends e).1 '' Cp (ends e).1)ᶜ ∧
      G (ends e).2 '' Bb₁ e ⊆ interior (G (ends e).1 '' Cp (ends e).1)) := by
  obtain ⟨i, hi, -, -, hess⟩ := exists_section34_piercing_circle_carrying_generators hprep hpack e
  exact section34_opposite_second_rim_sides_of_essential_circle hprep hpack e hi hess

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PiercingRimSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34RimAnchoredTrapping.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem component_closure_trapping_reanchor {X : Type*} [TopologicalSpace X]
    {D T : Set X} {a b : X}
    (htrap : ∀ y ∈ D, y ∉ connectedComponentIn D a →
      closure (connectedComponentIn D y) ⊆ T) (hb : b ∈ D) (hbT : b ∉ T) :
    ∀ y ∈ D, y ∉ connectedComponentIn D b → closure (connectedComponentIn D y) ⊆ T := by
  have hbC : b ∈ connectedComponentIn D a := by
    by_contra hnot
    exact hbT (htrap b hb hnot (subset_closure (mem_connectedComponentIn hb)))
  intro y hy hyn
  apply htrap y hy
  rwa [connectedComponentIn_eq hbC]

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_distinguished_rim_anchors
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') :
    ∃ a ∈ G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1),
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
      a ∈ G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e ∧
      b ∈ G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e ∧ a ∉ Tp e ∧ b ∉ Tp e ∧
      (∀ z ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
        z ∈ connectedComponentIn (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a) ∧
      ∀ z ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1, z ∉ Tp e →
        z ∈ connectedComponentIn (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b := by
  have hann := (section34_piercing_annuli hprep hpack e).2
  obtain ⟨x, hx⟩ := hann.ends_nonempty.1
  obtain ⟨y, hy⟩ := hann.ends_nonempty.2
  have hex : ∃ a ∈ G (ends e).2 '' Bb e ∩ interior (G (ends e).1 '' Cp (ends e).1),
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
      a ∈ G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e ∧
      b ∈ G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e := by
    rcases section34_opposite_second_rim_sides hprep hpack e with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · exact ⟨x, ⟨hann.first_subset hx, h₀ hx⟩, y, ⟨hann.second_subset hy, h₁ hy⟩,
        Or.inl hx, Or.inr hy⟩
    · exact ⟨y, ⟨hann.second_subset hy, h₁ hy⟩, x, ⟨hann.first_subset hx, h₀ hx⟩,
        Or.inr hy, Or.inl hx⟩
  obtain ⟨a, ha, b, hb, haR, hbR⟩ := hex
  obtain ⟨-, -, -, -, -, -, -, -, hends, -, -, -, -, -, hin, hout, -⟩ := hpack
  have hdis : Disjoint (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) (Tp e) := by
    rw [← image_union]
    exact (hends e).2
  have haT := disjoint_left.mp hdis haR
  have hbT := disjoint_left.mp hdis hbR
  obtain ⟨a₀, -, hinside⟩ := hin e
  obtain ⟨b₀, -, houtside⟩ := hout e
  have haa := hinside a ⟨ha.1, interior_subset ha.2⟩ haT
  have hbb := houtside b hb hbT
  refine ⟨a, ha, b, hb, haR, hbR, haT, hbT, ?_, ?_⟩
  · exact fun z hz hzT => (connectedComponentIn_eq haa) ▸ hinside z hz hzT
  · exact fun z hz hzT => (connectedComponentIn_eq hbb) ▸ houtside z hz hzT

theorem section34_region_subset_inner_tube_of_rim_avoidance
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {R : Set M₂}
    (hR : IsClosed R) (hconn : IsPreconnected R)
    (hRB : R ⊆ G (ends e).2 '' CpBd (ends e).2)
    (hmeet : (R ∩ G (ends e).2 '' Bb e).Nonempty)
    (hcomponent : ∀ z ∈ R \ G (ends e).1 '' CpBd (ends e).1,
      connectedComponentIn
        (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).1 '' CpBd (ends e).1) z ⊆ R)
    (hdis : Disjoint R (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e)) :
    R ⊆ G (ends e).2 '' Bb e ∩ Tp e := by
  obtain ⟨a, ha, b, hb, haR, hbR, -, -, hin, hout⟩ :=
    exists_section34_distinguished_rim_anchors hprep hpack e
  exact section34_region_subset_inner_tube_of_anchor_avoidance hprep hpack e
    ⟨ha.1, interior_subset ha.2⟩ hb hin hout hR hconn hRB hmeet hcomponent
    (fun hx => disjoint_left.mp hdis hx haR) (fun hx => disjoint_left.mp hdis hx hbR)

theorem section34_region_subset_inner_tube_interior_of_rim_avoidance
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    (hanchors : ∃ a ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
      ∃ b ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
        (∀ y ∈ G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) a →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e ∩ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e)) ∧
        ∀ y ∈ G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1,
          y ∉ connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) b →
          closure (connectedComponentIn
            (G (ends e).2 '' Bb e \ G (ends e).1 '' Cp (ends e).1) y) ⊆ interior (Tp e))
    {R : Set M₂} (hR : IsClosed R) (hconn : IsPreconnected R)
    (hRB : R ⊆ G (ends e).2 '' CpBd (ends e).2)
    (hmeet : (R ∩ G (ends e).2 '' Bb e).Nonempty)
    (hcomponent : ∀ z ∈ R \ G (ends e).1 '' CpBd (ends e).1,
      connectedComponentIn
        (G (ends e).2 '' CpBd (ends e).2 \ G (ends e).1 '' CpBd (ends e).1) z ⊆ R)
    (hdis : Disjoint R (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e)) :
    R ⊆ G (ends e).2 '' Bb e ∩ interior (Tp e) := by
  obtain ⟨a, ha, b, hb, haR, hbR, haT, hbT, -, -⟩ :=
    exists_section34_distinguished_rim_anchors hprep hpack e
  obtain ⟨a₀, -, b₀, -, hin, hout⟩ := hanchors
  have hin' := component_closure_trapping_reanchor hin
    ⟨ha.1, interior_subset ha.2⟩ (fun hx => haT (interior_subset hx))
  have hout' := component_closure_trapping_reanchor hout hb
    (fun hx => hbT (interior_subset hx))
  exact section34_region_subset_inner_tube_interior_of_anchor_avoidance hprep hpack e
    ⟨ha.1, interior_subset ha.2⟩ hb hin' hout' hR hconn hRB hmeet hcomponent
    (fun hx => disjoint_left.mp hdis hx haR) (fun hx => disjoint_left.mp hdis hx hbR)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34RimAnchoredTrapping.lean ======
