-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCircles.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCarrying.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingTrace.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CrossingTraceCircles
import Submission.DG.Topology.PiecewiseLinear.PLSphereLocallyPlanar
import Submission.DG.Topology.PiecewiseLinear.Section34CompactTargetCells
import Submission.DG.Topology.PiecewiseLinear.TorusTraceCircles

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCircles.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

private theorem mem_section34CompactFaceTorus_iff
    {tgtV : Section34CompactVertexIndex K K' → Set E3}
    {s : Section34CompactSimplexIndex K 3} {y : E3} :
    y ∈ section34CompactFaceTorus tgtV s ↔
      ∃ w, Section34Incident w.1 s.1 ∧ y ∈ tgtV w := by
  constructor
  · intro hy
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy
    refine ⟨a.1.2, ?_, hya⟩
    rw [← ha]
    exact a.2
  · rintro ⟨w, hw, hyw⟩
    exact mem_iUnion₂.mpr ⟨⟨(s, w), hw⟩, rfl, hyw⟩

theorem Section34CompactFaceBallInvariants.inter_frontier_faceTorus_eq
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src)) (s : Section34CompactSimplexIndex K 3) :
    fblBd s ∩ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) =
      fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) := by
  classical
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  let O := (⋃ w ∈ {w : Section34CompactVertexIndex K K' | ¬ Section34Incident w.1 s.1},
    section34CompactVertexBallImage src f₁ w)ᶜ
  have hO : IsOpen O :=
    ((Set.toFinite _).isClosed_biUnion fun w _ =>
      (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed).isOpen_compl
  have hPO : fblBd s ⊆ O := by
    intro y hy hbad
    obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hbad
    have hyP := (hinv.1 s).boundary_subset hy
    exact Set.notMem_empty y (hinv.2.2.1 s w hw ▸ ⟨hyP, hyw⟩)
  have hNO : (⋃ w, section34CompactVertexBallImage src f₁ w) ∩ O =
      section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s ∩ O := by
    ext y
    constructor
    · rintro ⟨hy, hyO⟩
      obtain ⟨w, hyw⟩ := mem_iUnion.mp hy
      by_cases hw : Section34Incident w.1 s.1
      · exact ⟨mem_section34CompactFaceTorus_iff.mpr ⟨w, hw, hyw⟩, hyO⟩
      · exact (hyO (mem_iUnion₂.mpr ⟨w, hw, hyw⟩)).elim
    · rintro ⟨hy, hyO⟩
      obtain ⟨w, -, hyw⟩ := mem_section34CompactFaceTorus_iff.mp hy
      exact ⟨mem_iUnion.mpr ⟨w, hyw⟩, hyO⟩
  have hfront : frontier (⋃ w, section34CompactVertexBallImage src f₁ w) ∩ O =
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∩ O := by
    rw [← frontier_inter_open_inter hO, hNO, frontier_inter_open_inter hO]
  ext y
  constructor
  · rintro ⟨hyP, hyT⟩
    exact ⟨hyP, (hfront.symm.subset ⟨hyT, hPO hyP⟩).1⟩
  · rintro ⟨hyP, hyN⟩
    exact ⟨hyP, (hfront.subset ⟨hyN, hPO hyP⟩).1⟩

theorem exists_finite_trace_circles_of_crossings
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3) :
    ∃ (ι : Type) (_ : Finite ι) (J : ι → Set E3), (∀ i, IsPLSphere 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) = ⋃ i, J i ∧
      fblBd s ∩ frontier
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) = ⋃ i, J i := by
  have := finite_section34CompactGraphIndex hcut.2.2.1 (section34CompactGraphSkeleton K) 1
  have hV : ∀ w, IsPLBall 3 (section34CompactVertexBallImage src f₁ w) :=
    fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three
  have hN : IsPolyhedron (⋃ w, section34CompactVertexBallImage src f₁ w) :=
    IsPolyhedron.iUnion fun w => (hV w).isPolyhedron
  have hP : IsPLSphere 2 (fblBd s) := by
    rw [(hinv.1 s).boundary_eq_frontier]
    exact (hinv.1 s).isPLBall_three.isPLSphere_frontier
  have hreg : ∀ x ∈ frontier (⋃ w, section34CompactVertexBallImage src f₁ w),
      x ∈ closure (interior (⋃ w, section34CompactVertexBallImage src f₁ w)) := by
    intro x hx
    obtain ⟨w, hxw⟩ := mem_iUnion.mp (hN.isClosed.frontier_subset hx)
    have hxcl : x ∈ closure (interior (section34CompactVertexBallImage src f₁ w)) := by
      rw [(hV w).closure_interior]
      exact hxw
    exact closure_mono (interior_mono (subset_iUnion _ w)) hxcl
  obtain ⟨-, -, -, -, hcross, -⟩ := id hinv
  obtain ⟨ι, hι, J, hJ, hdisj, heq⟩ := exists_iUnion_isPLSphere_one_of_forall_lineChart
    (hP.isPolyhedron.inter hN.frontier) (hcross s) fun x hx =>
      (hcross s x hx).exists_lineChart hx.1 (hP.exists_isOpen_inter_homeomorph_of_two hx.1)
        hN.isClosed (hreg x hx.2)
  exact ⟨ι, hι, J, hJ, hdisj, heq, (hinv.inter_frontier_faceTorus_eq hcut hf₁ s).trans heq⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCircles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCarrying.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem exists_positive_finite_compact_trace_circles
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hgraph : Section34CompactGraphFrame V h ε K K' src H f₁)
    (hinv : Section34CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd) (s : Section34CompactSimplexIndex K 3) :
    ∃ (n : ℕ) (J : Fin n → Set E3), 0 < n ∧ (∀ i, IsPLSphere 1 (J i)) ∧
      (Pairwise fun i j => Disjoint (J i) (J j)) ∧
      fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w) = ⋃ i, J i ∧
      fblBd s ∩ frontier
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) = ⋃ i, J i ∧
      CarriesFirstHomologyOnto (⋃ i, J i)
        (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) ∧
      ∃ i, IsPreconnected
          (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) \ J i) ∧
        CarriesFirstHomologyOnto (J i)
          (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
  classical
  obtain ⟨-, hf₁, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨ι, hι, J, hJ, hdisj, hJN, hJT⟩ :=
    exists_finite_trace_circles_of_crossings hcut hf₁ hinv s
  let T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s
  have hJΘ : ∀ i, J i ⊆ frontier T := by
    intro i x hx
    exact (hJT.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).2
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  obtain ⟨-, -, -, -, -, -, hcarry, -⟩ := id hinv
  have hcarryJ : CarriesFirstHomologyOnto (⋃ i, J i) T := by
    have hc := hcarry s
    change CarriesFirstHomologyOnto (fblBd s ∩ frontier T) T at hc
    rwa [hJT] at hc
  obtain ⟨k, hk, hkc⟩ := exists_surjective_trace_circle hT hJ hJΘ hdisj hcarryJ
  let _ := Fintype.ofFinite ι
  have : Nonempty ι := ⟨k⟩
  let e := Fintype.equivFin ι
  have hU : (⋃ i : Fin (Fintype.card ι), J (e.symm i)) = ⋃ i, J i :=
    e.symm.surjective.iUnion_comp J
  refine ⟨Fintype.card ι, fun i => J (e.symm i), Fintype.card_pos, fun i => hJ _,
    fun i j hij => hdisj (fun heq => hij (e.symm.injective heq)),
    hJN.trans hU.symm, hJT.trans hU.symm, ?_, e k, ?_, ?_⟩
  · rwa [hU]
  · simpa only [e.symm_apply_apply] using hk
  · simpa only [e.symm_apply_apply] using hkc

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTraceCarrying.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingTrace.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : Section34CompactSimplexIndex K 3 → Set E3}

theorem Section34CompactFaceBallInvariants.trace_circle_separates_other_face_torus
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
    ¬ IsPreconnected
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t) \ J) := by
  intro hnonsep
  let T := section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t
  have hVT : section34CompactVertexBallImage src f₁ w ⊆ T :=
    fun x hx => mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hx⟩
  have hTN : T ⊆ ⋃ v, section34CompactVertexBallImage src f₁ v := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  have hJT : J ⊆ T := hJV.trans hVT
  have hJΘ : J ⊆ frontier T := by
    intro x hx
    exact ⟨subset_closure (hJT hx), fun hxi => (hJN hx).2 (interior_mono hTN hxi)⟩
  obtain ⟨-, hf₁, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest t
  obtain ⟨n, L, -, hL, -, -, hLT, -, k, hk, hkc⟩ :=
    exists_positive_finite_compact_trace_circles hcut hgraph hinv t
  have hLP : L k ⊆ fbl t := by
    intro x hx
    exact (hinv.1 t).boundary_subset (hLT.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)).1
  have hLΘ : L k ⊆ frontier T := by
    intro x hx
    exact (hLT.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)).2
  have hJL : Disjoint J (L k) := by
    apply Set.disjoint_left.mpr
    intro x hxJ hxL
    exact (hJN hxJ).2
      (hinv.2.2.2.1 s t hst ⟨(hinv.1 s).boundary_subset (hJP hxJ), hLP hxL⟩)
  have hΘT : id '' frontier T ⊆ T := by
    simpa only [image_id] using hT.isPolyhedron.isClosed.frontier_subset
  have hkc' : CarriesFirstHomologyOnto (id '' L k) T := by
    simpa only [image_id] using hkc
  have hJcarry : CarriesFirstHomologyOnto J T := by
    have hc := hT.isPLTorus_frontier.carriesFirstHomologyOnto_image_of_disjoint
      (hL k) hLΘ hJ hJΘ hJL hk hnonsep continuous_id.continuousOn
      (fun _ _ _ _ heq => heq) hΘT hkc'
    simpa only [image_id] using hc
  have hnull := (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three.nullhomotopic_inclusion
    hJV hVT
  have hzero := integralSingularHomologyMap_nullhomotopic 1 one_ne_zero hnull
  let _ := hT.1.nontrivial_integralSingularHomology_one
  obtain ⟨z, hz⟩ := exists_ne (0 : integralSingularHomology 1 T)
  obtain ⟨x, hx⟩ := hJcarry.2 hJT z
  rw [hzero, LinearMap.zero_apply] at hx
  exact hz hx.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactSeparatingTrace.lean ======
