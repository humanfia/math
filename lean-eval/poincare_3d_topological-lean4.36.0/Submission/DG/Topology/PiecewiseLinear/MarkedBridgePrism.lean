-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskCollarExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskPairCollarExtension.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcPatternStripCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/ArcPatternBoundaryCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsComparison.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskBoundaryCollar.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphericalArcChartMatching.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskEquivalence.lean, DifferentialGeometry/Topology/PiecewiseLinear/StandardMarkedBridge.lean, DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskPrism.lean, DifferentialGeometry/Topology/PiecewiseLinear/PrismCapAdjustment.lean, DifferentialGeometry/Topology/PiecewiseLinear/StandardPrismCapAdjustment.lean, DifferentialGeometry/Topology/PiecewiseLinear/MarkedBridgePrism.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CollarNeighborhood
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Topology.PiecewiseLinear.ArcPatternEnds
import Submission.DG.Topology.PiecewiseLinear.Prism
import Submission.DG.Topology.PiecewiseLinear.BridgeDiskLocalChartsInterior
import Submission.DG.Topology.PiecewiseLinear.BridgeDiskLocalChartsOpen
import Submission.DG.Topology.PiecewiseLinear.ConicalHalfArcPair
import Submission.DG.Topology.PiecewiseLinear.ConicalCrosscutPair
import Submission.DG.Topology.PiecewiseLinear.StandardBoxBridge
import Submission.DG.Topology.PiecewiseLinear.LateralAnnulusLevels
import Submission.DG.Topology.PiecewiseLinear.ArcStraighteningJunction
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskExtension
import Submission.DG.Topology.PiecewiseLinear.BridgeCollarEquivalence
import Submission.DG.Topology.PiecewiseLinear.BallStarring
import Submission.DG.Topology.PiecewiseLinear.ConvexPrismBoundaryExtension
import Submission.DG.Topology.PiecewiseLinear.ConvexPolytope
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphTopology
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.ConeMarkedPrism
import Submission.DG.Topology.PiecewiseLinear.HeightTriangleStability
import Submission.DG.Topology.PiecewiseLinear.StandardTriangleCoordinates

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskCollarExtension.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_eqOn_boundary_disk
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : IsPLSphere 2 (boundaryComplex 3 K).space)
    {P W : Set E} (hP : IsPLBall 2 P) {a b : ℝ} (hab : a < b)
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc a b) W)
    (hWK : W ⊆ K.space) (hbottom : ∀ x ∈ P, ρ (x, a) = x)
    (hWB : W ∩ (boundaryComplex 3 K).space = P) :
    ∃ (W' : Set E) (σ : E × ℝ → E),
      IsPolyhedron W' ∧ W' ⊆ K.space ∧
      W' ∈ 𝓝ˢ[K.space] (boundaryComplex 3 K).space ∧
      IsPLHomeomorphOn σ ((boundaryComplex 3 K).space ×ˢ Icc a b) W' ∧
      EqOn σ ρ (P ×ˢ Icc a b) ∧
      (∀ x ∈ (boundaryComplex 3 K).space, σ (x, a) = x) ∧
      W' ∩ (boundaryComplex 3 K).space = (boundaryComplex 3 K).space ∧
      MapsTo σ ((boundaryComplex 3 K).space ×ˢ Ioc a b)
        (K.space \ (boundaryComplex 3 K).space) := by
  classical
  let B := (boundaryComplex 3 K).space
  have hPB : P ⊆ B := hWB.symm.subset.trans inter_subset_right
  have hW : IsPLBall 3 W :=
    (isPLBall_three_prod hP (isPLBall_Icc hab)).of_isPLHomeomorphOn hρ
  obtain ⟨D, hDfin, hDspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite D.faces := hDfin.to_subtype
  have hD : IsPLBall 2 D.space := hDspace.symm ▸ hP
  let Q := closure (B \ P)
  have hQ : IsPLBall 2 Q := hB.isPLBall_closure_sdiff hP hPB
  have hQB : Q ⊆ B := closure_minimal sdiff_subset hB.isPolyhedron.isClosed
  obtain ⟨J, hJfin, hJspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite J.faces := hJfin.to_subtype
  have hJ : IsPLBall 2 J.space := hJspace.symm ▸ hQ
  have hJB : J.space ⊆ B := hJspace.subset.trans hQB
  have hmeet : J.space ∩ P = (boundaryComplex 2 J).space := by
    obtain ⟨q, hq⟩ := hQ
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex J (hJspace.symm ▸ hq),
      simplexBoundary_stdVertices_space, hJspace]
    exact (hB.image_stdSimplexBoundary_complement hP hPB hq).symm
  have hsideD : J.space ∩ P ⊆ (boundaryComplex 2 D).space := by
    obtain ⟨p, hp⟩ := hP
    rw [boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D (hDspace.symm ▸ hp),
      simplexBoundary_stdVertices_space, hJspace, inter_comm]
    exact (hB.inter_closure_sdiff_eq_image_stdSimplexBoundary hp hPB).subset
  have hcover : P ∪ J.space = B := by
    apply Subset.antisymm (union_subset hPB hJB)
    intro x hx
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr (hJspace.symm.subset (subset_closure ⟨hx, hxP⟩))
  obtain ⟨L, hLfin, hLspace⟩ := hW.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 3 L.space := hLspace.symm ▸ hW
  have hLK : L.space ⊆ K.space := hLspace.subset.trans hWK
  have hρL : IsPLHomeomorphOn ρ (D.space ×ˢ Icc a b) L.space := by
    rw [hDspace, hLspace]
    exact hρ
  obtain ⟨R, hRfin, hR, hRspace⟩ :=
    hK.exists_isCombinatorialManifoldWithBoundary_closure_sdiff hW hWK (hWB.symm ▸ hP)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRspaceL : R.space = closure (K.space \ L.space) := by rwa [hLspace]
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hWR : W ∩ R.space ⊆ (boundaryComplex 3 R).space := by
    rw [← hLspace]
    exact inter_space_complement_subset_boundaryComplex K L R hK
      hL.isCombinatorialManifoldWithBoundary hLK hR hRspaceL
  have hBR : B ∩ R.space ⊆ (boundaryComplex 3 R).space := by
    rw [inter_comm]
    exact inter_boundaryComplex_space_subset_of_subset K R hK hR hRK
  have hboundaryR := boundaryComplex_space_of_closure_sdiff K L R hK
    hL.isCombinatorialManifoldWithBoundary hLK hR hRspaceL
  have hbase : J.space ⊆ (boundaryComplex 3 R).space := by
    rw [hboundaryR]
    apply Subset.trans _ subset_union_left
    rw [hJspace]
    apply closure_mono
    rintro x ⟨hxB, hxP⟩
    exact ⟨hxB, fun hxL => hxP (hWB.subset ⟨hLspace.subset hxL, hxB⟩)⟩
  have hside : ρ '' ((J.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 L).space :=
    image_prism_side_subset_boundaryComplex D L hD hab hρL hsideD
  have hpositive : ρ '' ((J.space ∩ P) ×ˢ Ioc a b) ⊆
      (boundaryComplex 3 L).space \ B := by
    rintro x ⟨z, hz, rfl⟩
    refine ⟨hside ⟨z, ⟨hz.1, Ioc_subset_Icc_self hz.2⟩, rfl⟩, ?_⟩
    intro hzB
    have hzρ := hρ.bijOn.mapsTo ⟨hz.1.2, Ioc_subset_Icc_self hz.2⟩
    have hzP := hWB.subset ⟨hzρ, hzB⟩
    have heq := hρ.bijOn.injOn ⟨hz.1.2, Ioc_subset_Icc_self hz.2⟩
      ⟨hzP, le_rfl, hab.le⟩ (hbottom (ρ z) hzP).symm
    exact hz.2.1.ne' (congrArg Prod.snd heq)
  have hclosure : closure (ρ '' ((J.space ∩ P) ×ˢ Ioc a b)) =
      ρ '' ((J.space ∩ P) ×ˢ Icc a b) := by
    rw [← hρ.image_closure (hP.isPolyhedron.isCompact.prod isCompact_Icc)
      (prod_mono inter_subset_right Ioc_subset_Icc_self), closure_prod_eq,
      ((isPolyhedron_space J).isClosed.inter hP.isPolyhedron.isClosed).closure_eq,
      closure_Ioc hab.ne]
  have hsideR : ρ '' ((J.space ∩ P) ×ˢ Icc a b) ⊆ (boundaryComplex 3 R).space := by
    rw [hboundaryR, ← hclosure]
    exact (closure_mono hpositive).trans subset_union_right
  obtain ⟨C, σ, -, hC, hCR, -, hσ, hσρ, hσbottom, hσB, hσpositive, -⟩ :=
    exists_collar_extension_of_boundary J R hJ hR hP.isPolyhedron hJB hab hρ
      hbottom hWB hmeet (union_subset hbase hsideR) hWR hBR (U := univ) Filter.univ_mem
  rw [hcover] at hσ hσbottom hσB hσpositive
  have hsub : W ∪ C ⊆ K.space := union_subset hWK (hCR.trans hRK)
  refine ⟨W ∪ C, σ, hW.isPolyhedron.union hC.isPolyhedron, hsub,
    hσ.mem_nhdsSetWithin_boundaryComplex K hK hab hsub hσbottom,
    hσ, hσρ, hσbottom, hσB, ?_⟩
  exact hσpositive.mono_right (sdiff_subset_sdiff_left hsub)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskCollarExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskPairCollarExtension.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_eqOn_boundary_disk_with_trace
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsPLSphere 2 (boundaryComplex 3 K).space)
    {B β P W : Set E} (hB : IsClosed B)
    (hBF : B ∩ (boundaryComplex 3 K).space = β) (hP : IsPLBall 2 P)
    (hPnhds : P ∈ 𝓝ˢ[(boundaryComplex 3 K).space] β)
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) W)
    (hWK : W ⊆ K.space) (hbottom : ∀ x ∈ P, ρ (x, 0) = x)
    (hWF : W ∩ (boundaryComplex 3 K).space = P)
    (hWB : W ∩ B = ρ '' (β ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (ε : ℝ) (W' : Set E) (σ : E × ℝ → E),
      0 < ε ∧ ε ≤ 1 ∧ IsPolyhedron W' ∧ W' ⊆ K.space ∧
      W' ∈ 𝓝ˢ[K.space] (boundaryComplex 3 K).space ∧
      IsPLHomeomorphOn σ ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) ε) W' ∧
      EqOn σ ρ (P ×ˢ Icc (0 : ℝ) ε) ∧
      (∀ x ∈ (boundaryComplex 3 K).space, σ (x, 0) = x) ∧
      W' ∩ (boundaryComplex 3 K).space = (boundaryComplex 3 K).space ∧
      W' ∩ B = σ '' (β ×ˢ Icc (0 : ℝ) ε) := by
  classical
  let F := (boundaryComplex 3 K).space
  obtain ⟨W₀, σ, -, hW₀K, -, hσ, hσρ, hbase, -, -⟩ :=
    hK.exists_collar_eqOn_boundary_disk K hF hP zero_lt_one hρ hWK hbottom hWF
  have hβF : β ⊆ F := hBF.symm.subset.trans inter_subset_right
  obtain ⟨U, hU, hβU, hUP⟩ := mem_nhdsSetWithin.mp hPnhds
  have hβP : β ⊆ P := fun x hx => hUP ⟨hβU hx, hβF hx⟩
  let Q := closure (F \ P)
  have hQF : Q ⊆ F := closure_minimal sdiff_subset hF.isPolyhedron.isClosed
  have hQ : IsCompact Q := hF.isPolyhedron.isCompact.of_isClosed_subset isClosed_closure hQF
  have hQβ : Disjoint Q β := by
    apply disjoint_left.mpr
    intro x hxQ hxβ
    obtain ⟨y, hy, hyU⟩ := ((mem_closure_iff_frequently.mp hxQ).and_eventually
      (hU.mem_nhds (hβU hxβ))).exists
    exact hy.2 (hUP ⟨hyU, hy.1⟩)
  have hQB : Disjoint Q B := by
    apply disjoint_left.mpr
    intro x hxQ hxB
    exact disjoint_left.mp hQβ hxQ (hBF.subset ⟨hxB, hQF hxQ⟩)
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.mp hσ.isPiecewiseAffineOn.continuousOn
    Bᶜ hB.isOpen_compl
  have hQO : Q ×ˢ {(0 : ℝ)} ⊆ O := by
    rintro q ⟨hqQ, hq0⟩
    have hq0' : q.2 = 0 := hq0
    have hqdom : q ∈ F ×ˢ Icc (0 : ℝ) 1 := by
      exact ⟨hQF hqQ, by rw [hq0']; exact ⟨le_rfl, zero_le_one⟩⟩
    have hqB : σ q ∉ B := by
      have heq : q = (q.1, 0) := Prod.ext rfl hq0'
      rw [heq, hbase q.1 (hQF hqQ)]
      exact fun hx => disjoint_left.mp hQB hqQ hx
    exact (hOeq.subset ⟨hqB, hqdom⟩).1
  obtain ⟨U₀, V₀, -, hV₀, hQU₀, h0V₀, hUV⟩ :=
    generalized_tube_lemma hQ isCompact_singleton hO hQO
  obtain ⟨r, hr, hrV₀⟩ := Metric.isOpen_iff.mp hV₀ 0 (h0V₀ (mem_singleton 0))
  let ε := min 1 (r / 2)
  have hε : 0 < ε := lt_min zero_lt_one (half_pos hr)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have havoid : ∀ x ∈ Q, ∀ t ∈ Icc (0 : ℝ) ε, σ (x, t) ∉ B := by
    intro x hx t ht
    have htV : t ∈ V₀ := hrV₀ (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (half_lt_self hr))
    have hmem : (x, t) ∈ O ∩ (F ×ˢ Icc (0 : ℝ) 1) :=
      ⟨hUV ⟨hQU₀ hx, htV⟩, hQF hx, ht.1, ht.2.trans hε1⟩
    exact (hOeq.symm.subset hmem).1
  have hdom : F ×ˢ Icc (0 : ℝ) ε ⊆ F ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono Subset.rfl (Icc_subset_Icc le_rfl hε1)
  have hdompoly := hF.isPolyhedron.prod (isPLBall_Icc hε).isPolyhedron
  let W' := σ '' (F ×ˢ Icc (0 : ℝ) ε)
  have hσ' : IsPLHomeomorphOn σ (F ×ˢ Icc (0 : ℝ) ε) W' := hσ.restrict hdompoly hdom
  have hW' : IsPolyhedron W' :=
    hdompoly.image_of_isPiecewiseAffineOn hσ'.isPiecewiseAffineOn hσ'.bijOn.injOn
  have hW'K : W' ⊆ K.space := ((image_mono hdom).trans hσ.image_eq.subset).trans hW₀K
  have hfix : EqOn σ ρ (P ×ˢ Icc (0 : ℝ) ε) :=
    hσρ.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hε1))
  have htrace : W' ∩ F = F := by
    apply Subset.antisymm inter_subset_right
    intro x hx
    exact ⟨⟨(x, 0), ⟨hx, le_rfl, hε.le⟩, hbase x hx⟩, hx⟩
  have hpair : W' ∩ B = σ '' (β ×ˢ Icc (0 : ℝ) ε) := by
    apply Subset.antisymm
    · rintro x ⟨⟨q, hq, rfl⟩, hxB⟩
      have hqP : q.1 ∈ P := by
        by_contra hnP
        exact havoid q.1 (subset_closure ⟨hq.1, hnP⟩) q.2 hq.2 hxB
      have hqρ : q ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hqP, hq.2.1, hq.2.2.trans hε1⟩
      have hρB : ρ q ∈ B := (hσρ hqρ) ▸ hxB
      obtain ⟨z, hz, hzq⟩ := hWB.subset ⟨hρ.bijOn.mapsTo hqρ, hρB⟩
      have heq : z = q := hρ.bijOn.injOn ⟨hβP hz.1, hz.2⟩ hqρ hzq
      exact ⟨q, ⟨heq ▸ hz.1, hq.2⟩, rfl⟩
    · rintro x ⟨q, hq, rfl⟩
      refine ⟨⟨q, ⟨hβF hq.1, hq.2⟩, rfl⟩, ?_⟩
      rw [hfix ⟨hβP hq.1, hq.2⟩]
      exact (hWB.symm.subset ⟨q, ⟨hq.1, hq.2.1, hq.2.2.trans hε1⟩, rfl⟩).2
  exact ⟨ε, W', σ, hε, hε1, hW', hW'K,
    hσ'.mem_nhdsSetWithin_boundaryComplex K hK hε hW'K hbase,
    hσ', hfix, hbase, htrace, hpair⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BoundaryDiskPairCollarExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcPatternStripCollar.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_pos_box_subset_of_coreSegment_subset
    {N : Set ((ℝ × ℝ) × ℝ)} (hN : IsOpen N) {τ : ℝ} (hτ : 0 < τ)
    (hcore : coreSegment τ ⊆ N) :
    ∃ δ > 0, (Icc (-δ) δ ×ˢ Icc (-δ) δ) ×ˢ Icc (-δ) (τ + δ) ⊆ N := by
  obtain ⟨δ, hδ, hδN⟩ := (isCompact_coreSegment τ).exists_cthickening_subset_open hN hcore
  refine ⟨δ, hδ, fun p hp => hδN ?_⟩
  let z := max 0 (min τ p.2)
  have hz0 : 0 ≤ z := le_max_left _ _
  have hzτ : z ≤ τ := max_le hτ.le (min_le_left _ _)
  have hdist : |p.2 - z| ≤ δ := by
    dsimp [z]
    rcases le_total p.2 0 with h | h
    · rw [min_eq_right (h.trans hτ.le), max_eq_left h]
      rw [sub_zero, abs_of_nonpos h]
      linarith [hp.2.1]
    · rw [max_eq_right (le_min hτ.le h)]
      rcases le_total p.2 τ with h' | h'
      · rw [min_eq_right h', sub_self, abs_zero]
        exact hδ.le
      · rw [min_eq_left h', abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [hp.2.2]
  apply mem_cthickening_of_dist_le p ((0, 0), z) δ (coreSegment τ) ⟨rfl, hz0, hzτ⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
  exact ⟨⟨abs_le.mpr hp.1.1, abs_le.mpr hp.1.2⟩, hdist⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_disk_collar_of_arcPatternChart
    {S C F B β A : Set E} (hFS : F ⊆ S)
    {Φ : (ℝ × ℝ) × ℝ → E} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E} {τ : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hcore : coreSegment τ ⊆ N) (hβ : Φ '' coreSegment τ = β)
    (hC : ∀ p ∈ N, Φ p ∈ C ↔ 0 ≤ p.1.2)
    (hF : ∀ p ∈ N, Φ p ∈ F ↔ p.1.2 = 0)
    (hB : ∀ p ∈ N, Φ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ)
    (hA : ∀ p ∈ N, p.1.1 = 0 → 0 ≤ p.1.2 → p.2 = 0 ∨ p.2 = τ → Φ p ∈ A) :
    ∃ (P W : Set E) (ρ : E × ℝ → E), IsPLBall 2 P ∧ P ⊆ F ∧
      P ∈ 𝓝ˢ[F] β ∧ W ⊆ C ∧ IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) W ∧
      (∀ x ∈ P, ρ (x, 0) = x) ∧ W ∩ F = P ∧
      W ∩ B = ρ '' (β ×ˢ Icc (0 : ℝ) 1) ∧
      ρ '' ({Φ 0, Φ ((0, 0), τ)} ×ˢ Icc (0 : ℝ) 1) ⊆ A := by
  classical
  obtain ⟨δ, hδ, hboxN⟩ := exists_pos_box_subset_of_coreSegment_subset hN hτ hcore
  let J := Icc (-δ) δ ×ˢ Icc (-δ) (τ + δ)
  have hJ : IsPLBall 2 J := isPLBall_two_prod (isPLBall_Icc (by linarith))
    (isPLBall_Icc (by linarith))
  let e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    { toFun := fun u => ((u.1, 0), u.2)
      map_add' := by intro u v; ext <;> simp
      map_smul' := by intro t u; ext <;> simp }
  have he : IsPLHomeomorphOn e J (e '' J) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine e.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hJ.isPolyhedron (subset_univ _))
    apply InjOn.bijOn_image
    intro u _ v _ huv
    exact Prod.ext (congrArg (fun p => p.1.1) huv)
      (congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) huv)
  have heN : e '' J ⊆ N := by
    rintro _ ⟨u, hu, rfl⟩
    exact hboxN ⟨⟨hu.1, by change -δ ≤ 0 ∧ 0 ≤ δ; constructor <;> linarith⟩, hu.2⟩
  have hepoly : IsPolyhedron (e '' J) := (hJ.of_isPLHomeomorphOn he).isPolyhedron
  let g := Φ ∘ e
  let P := g '' J
  have hg : IsPLHomeomorphOn g J P := by
    simpa only [g, P, image_comp] using he.trans (hΦ.restrict hepoly heN)
  have hP : IsPLBall 2 P := hJ.of_isPLHomeomorphOn hg
  have hPF : P ⊆ F := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hF (e u) (heN ⟨u, hu, rfl⟩)).mpr rfl
  let f : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    { toFun := fun q => ((q.1.1, δ * q.2), q.1.2)
      map_add' := by intro u v; ext <;> simp [mul_add]
      map_smul' := by intro t u; ext <;> simp [mul_left_comm] }
  let T := f '' (J ×ˢ Icc (0 : ℝ) 1)
  have hJI : IsPLBall 3 (J ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hJ (isPLBall_Icc zero_lt_one)
  have hf : IsPLHomeomorphOn f (J ×ˢ Icc (0 : ℝ) 1) T := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJI.isPolyhedron
      ((isPiecewiseAffineOn_of_affine f.toAffineMap isOpen_univ).mono_of_isPolyhedron
        hJI.isPolyhedron (subset_univ _))
    apply InjOn.bijOn_image
    intro u _ v _ huv
    apply Prod.ext
    · exact Prod.ext (congrArg (fun p => p.1.1) huv)
        (congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) huv)
    · exact mul_left_cancel₀ hδ.ne' (congrArg (fun p => p.1.2) huv)
  have hfN : T ⊆ N := by
    rintro _ ⟨q, hq, rfl⟩
    apply hboxN
    refine ⟨⟨hq.1.1, ?_⟩, hq.1.2⟩
    change -δ ≤ δ * q.2 ∧ δ * q.2 ≤ δ
    constructor
    · exact (by linarith : -δ ≤ 0).trans (mul_nonneg hδ.le hq.2.1)
    · nlinarith [hq.2.2]
  have hT : IsPLBall 3 T := hJI.of_isPLHomeomorphOn hf
  let W := Φ '' T
  have hΦT : IsPLHomeomorphOn Φ T W := hΦ.restrict hT.isPolyhedron hfN
  let ρ : E × ℝ → E := fun q => Φ (f (Function.invFunOn g J q.1, q.2))
  have hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) W :=
    ((hg.symm.prodMap (isPLBall_Icc zero_lt_one).isPolyhedron.isPLHomeomorphOn_id).trans hf)
      |>.trans hΦT
  have hformula (u : ℝ × ℝ) (hu : u ∈ J) (t : ℝ) :
      ρ (g u, t) = Φ ((u.1, δ * t), u.2) := by
    dsimp [ρ]
    rw [hg.bijOn.injOn.leftInvOn_invFunOn hu]
    rfl
  have hbottom : ∀ x ∈ P, ρ (x, 0) = x := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hformula u hu]
    simp only [mul_zero]
    rfl
  have hWC : W ⊆ C := by
    rintro _ ⟨p, ⟨q, hq, rfl⟩, rfl⟩
    apply (hC (f q) (hfN ⟨q, hq, rfl⟩)).mpr
    exact mul_nonneg hδ.le hq.2.1
  have hWF : W ∩ F = P := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, ⟨q, hq, rfl⟩, rfl⟩, hxF⟩
      have hz : δ * q.2 = 0 := (hF (f q) (hfN ⟨q, hq, rfl⟩)).mp hxF
      have hq2 : q.2 = 0 := (mul_eq_zero.mp hz).resolve_left hδ.ne'
      refine ⟨q.1, hq.1, ?_⟩
      change Φ (e q.1) = Φ (f q)
      congr 1
      ext <;> simp [e, f, hq2]
    · intro x hx
      exact ⟨hbottom x hx ▸ hρ.bijOn.mapsTo ⟨hx, le_rfl, zero_le_one⟩, hPF hx⟩
  have hcoreJ (z : ℝ) (hz : z ∈ Icc (0 : ℝ) τ) : (0, z) ∈ J :=
    ⟨⟨by linarith, hδ.le⟩, by constructor <;> linarith [hz.1, hz.2]⟩
  have hβP : β ⊆ P := by
    rw [← hβ]
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(0, p.2), hcoreJ p.2 hp.2, ?_⟩
    apply congrArg Φ
    exact Prod.ext (Prod.mk_zero_zero.trans hp.1.symm) rfl
  have hWB : W ∩ B = ρ '' (β ×ˢ Icc (0 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, ⟨q, hq, rfl⟩, rfl⟩, hxB⟩
      have hqB := (hB (f q) (hfN ⟨q, hq, rfl⟩)).mp hxB
      have hu : q.1.1 = 0 := hqB.1
      refine ⟨(g q.1, q.2), ⟨?_, hq.2⟩, ?_⟩
      · rw [← hβ]
        exact ⟨e q.1, ⟨by ext <;> simp [e, hu], hqB.2.2⟩, rfl⟩
      · exact hformula q.1 hq.1 q.2
    · rintro x ⟨q, hq, rfl⟩
      refine ⟨hρ.bijOn.mapsTo ⟨hβP hq.1, hq.2⟩, ?_⟩
      obtain ⟨p, hp, hpq⟩ := hβ.symm.subset hq.1
      have heq : g (0, p.2) = q.1 := by
        rw [← hpq]
        apply congrArg Φ
        exact Prod.ext (Prod.mk_zero_zero.trans hp.1.symm) rfl
      change ρ (q.1, q.2) ∈ B
      rw [← heq, hformula (0, p.2) (hcoreJ p.2 hp.2)]
      have hm := hfN ⟨((0, p.2), q.2), ⟨hcoreJ p.2 hp.2, hq.2⟩, rfl⟩
      exact (hB _ hm).mpr ⟨rfl, mul_nonneg hδ.le hq.2.1, hp.2⟩
  have hends : ρ '' ({Φ 0, Φ ((0, 0), τ)} ×ˢ Icc (0 : ℝ) 1) ⊆ A := by
    rintro x ⟨q, hq, rfl⟩
    have hline (z : ℝ) (hz : z = 0 ∨ z = τ) : ρ (Φ ((0, 0), z), q.2) ∈ A := by
      have hzI : z ∈ Icc (0 : ℝ) τ := by
        rcases hz with rfl | rfl <;> constructor <;> linarith
      change ρ (g (0, z), q.2) ∈ A
      rw [hformula (0, z) (hcoreJ z hzI)]
      exact hA _ (hfN ⟨((0, z), q.2), ⟨hcoreJ z hzI, hq.2⟩, rfl⟩)
        rfl (mul_nonneg hδ.le hq.2.1) hz
    rcases hq.1 with hq0 | hqτ
    · rw [show q = (Φ 0, q.2) from Prod.ext hq0 rfl]
      exact hline 0 (Or.inl rfl)
    · rw [show q = (Φ ((0, 0), τ), q.2) from Prod.ext hqτ rfl]
      exact hline τ (Or.inr rfl)
  let O := (Ioo (-δ) δ ×ˢ Ioo (-δ) δ) ×ˢ Ioo (-δ) (τ + δ)
  have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_Ioo
  obtain ⟨U, hU, hUeq⟩ := hΦ.exists_image_eq_inter hO
  have hβU : β ⊆ Ω ∩ U := by
    rw [← hβ]
    rintro _ ⟨p, hp, rfl⟩
    have hp0 : p.1 = (0, 0) := hp.1
    have hpO : p ∈ O := by
      refine ⟨?_, ?_⟩
      · rw [hp0]
        constructor <;> constructor <;> linarith
      · constructor <;> linarith [hp.2.1, hp.2.2]
    exact (hUeq.subset ⟨p, ⟨hcore hp, hpO⟩, rfl⟩).2
  have hUP : (Ω ∩ U) ∩ F ⊆ P := by
    rintro x ⟨hxU, hxF⟩
    obtain ⟨p, hp, rfl⟩ := hUeq.symm.subset ⟨hFS hxF, hxU⟩
    have hp0 := (hF p hp.1).mp hxF
    refine ⟨(p.1.1, p.2), ⟨Ioo_subset_Icc_self hp.2.1.1,
      Ioo_subset_Icc_self hp.2.2⟩, ?_⟩
    apply congrArg Φ
    exact Prod.ext (Prod.ext rfl hp0.symm) rfl
  exact ⟨P, W, ρ, hP, hPF, mem_nhdsSetWithin.mpr ⟨Ω ∩ U, hΩ.inter hU, hβU, hUP⟩,
    hWC, hρ, hbottom, hWF, hWB, hends⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcPatternStripCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ArcPatternBoundaryCollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_collar_with_trace_of_arcPatternChart
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsPLSphere 2 (boundaryComplex 3 K).space)
    {S B β A : Set E} (hFS : (boundaryComplex 3 K).space ⊆ S) (hB : IsClosed B)
    (hBF : B ∩ (boundaryComplex 3 K).space = β)
    {Φ : (ℝ × ℝ) × ℝ → E} {N : Set ((ℝ × ℝ) × ℝ)} {Ω : Set E} {τ : ℝ}
    (hN : IsOpen N) (hΩ : IsOpen Ω) (hΦ : IsPLHomeomorphOn Φ N (S ∩ Ω))
    (hτ : 0 < τ) (hcore : coreSegment τ ⊆ N) (hβ : Φ '' coreSegment τ = β)
    (hΦK : ∀ p ∈ N, Φ p ∈ K.space ↔ 0 ≤ p.1.2)
    (hΦF : ∀ p ∈ N, Φ p ∈ (boundaryComplex 3 K).space ↔ p.1.2 = 0)
    (hΦB : ∀ p ∈ N, Φ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ)
    (hΦA : ∀ p ∈ N, p.1.1 = 0 → 0 ≤ p.1.2 → p.2 = 0 ∨ p.2 = τ → Φ p ∈ A) :
    ∃ (ε : ℝ) (W : Set E) (ρ : E × ℝ → E),
      0 < ε ∧ IsPolyhedron W ∧ W ⊆ K.space ∧
      W ∈ 𝓝ˢ[K.space] (boundaryComplex 3 K).space ∧
      IsPLHomeomorphOn ρ ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) ε) W ∧
      (∀ x ∈ (boundaryComplex 3 K).space, ρ (x, 0) = x) ∧
      W ∩ (boundaryComplex 3 K).space = (boundaryComplex 3 K).space ∧
      W ∩ B = ρ '' (β ×ˢ Icc (0 : ℝ) ε) ∧
      ρ '' ({Φ 0, Φ ((0, 0), τ)} ×ˢ Icc (0 : ℝ) ε) ⊆ A := by
  obtain ⟨P, W₀, ρ₀, hP, -, hPnhds, hW₀K, hρ₀, hbase₀, hW₀F, hW₀B, hends₀⟩ :=
    exists_disk_collar_of_arcPatternChart hFS hN hΩ hΦ hτ hcore hβ hΦK hΦF hΦB hΦA
  obtain ⟨ε, W, ρ, hε, hε1, hW, hWK, hWnhds, hρ, hfix, hbase, hWF, hWB⟩ :=
    hK.exists_collar_eqOn_boundary_disk_with_trace K hF hB hBF hP hPnhds
      hρ₀ hW₀K hbase₀ hW₀F hW₀B
  have hβF : β ⊆ (boundaryComplex 3 K).space := hBF.symm.subset.trans inter_subset_right
  obtain ⟨U, -, hβU, hUP⟩ := mem_nhdsSetWithin.mp hPnhds
  have hβP : β ⊆ P := fun x hx => hUP ⟨hβU hx, hβF hx⟩
  have hendsβ : {Φ 0, Φ ((0, 0), τ)} ⊆ β := by
    rw [← hβ]
    intro x hx
    rcases hx with hx | hx
    · exact ⟨0, ⟨rfl, le_rfl, hτ.le⟩, hx.symm⟩
    · exact ⟨((0, 0), τ), ⟨rfl, hτ.le, le_rfl⟩, hx.symm⟩
  refine ⟨ε, W, ρ, hε, hW, hWK, hWnhds, hρ, hbase, hWF, hWB, ?_⟩
  rintro x ⟨q, hq, rfl⟩
  rw [hfix ⟨hβP (hendsβ hq.1), hq.2⟩]
  exact hends₀ ⟨q, ⟨hq.1, hq.2.1, hq.2.2.trans hε1⟩, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ArcPatternBoundaryCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsComparison.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
theorem segment_subset_coneSet_of_mem {S : Set E} {z : E} (p : E) (hz : z ∈ S) :
    segment ℝ p z ⊆ coneSet p S := by
  have h := coneSet_mono p (singleton_subset_iff.mpr hz)
  simpa only [coneSet_eq_iUnion_segment (singleton_nonempty z), biUnion_singleton] using h

theorem IsBridgeDisk.exists_local_equivalence_at_endpoints
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    {C' A' B' : Set F} {a' b' y : F} (h' : IsBridgeDisk C' A' B' a' b')
    (hdim : Module.finrank ℝ E = 3) (hdim' : Module.finrank ℝ F = 3)
    (hC : IsPLBall 3 C) (hC' : IsPLBall 3 C')
    (hx : x ∈ ({a, b} : Set E)) (hy : y ∈ ({a', b'} : Set F)) :
    ∃ (U : Set E) (V : Set F) (f : E → F),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ IsPLHomeomorphOn f U V ∧ f x = y ∧
      f '' (U ∩ C) = V ∩ C' ∧ f '' (U ∩ frontier C) = V ∩ frontier C' ∧
      f '' (U ∩ B) = V ∩ B' ∧ f '' (U ∩ (B ∩ frontier C)) = V ∩ (B' ∩ frontier C') ∧
      f '' (U ∩ A) = V ∩ A' := by
  obtain ⟨S, D, J, r, η, hSfin, hScone, hS, hSnhds, hDS, hr, hη, hJD, hmeet,
    hCgerm, hFgerm, hBgerm, hβgerm, hAgerm⟩ := h.exists_conical_endpoint_model hdim hC hx
  obtain ⟨S', D', J', r', η', hSfin', hScone', hS', hSnhds', hDS', hr', hη', hJD', hmeet',
    hCgerm', hFgerm', hBgerm', hβgerm', hAgerm'⟩ :=
      h'.exists_conical_endpoint_model hdim' hC' hy
  let _ : Finite S.faces := hSfin.to_subtype
  let _ : Finite S'.faces := hSfin'.to_subtype
  obtain ⟨f, hf, hfx, hfC, hfF, hfB, hfβ, hfA⟩ :=
    exists_isPLHomeomorphOn_cone_disk_arc_pair_of_boundary_singleton hScone hScone' hS hS'
      hDS hDS' hr hη hJD hmeet hr' hη' hJD' hmeet'
  let P : Fin 5 → Set E := ![coneSet x D, coneSet x (r '' stdSimplexBoundary 2),
    coneSet x J, segment ℝ x (η 0), segment ℝ x (η 1)]
  let Q : Fin 5 → Set F := ![coneSet y D', coneSet y (r' '' stdSimplexBoundary 2),
    coneSet y J', segment ℝ y (η' 0), segment ℝ y (η' 1)]
  let Z : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let Z' : Fin 5 → Set F := ![C', frontier C', B', B' ∩ frontier C', A']
  have hPsub : ∀ i, P i ⊆ coneSet x S.space := by
    intro i
    fin_cases i <;> dsimp [P]
    · exact coneSet_mono x hDS
    · exact coneSet_mono x (((image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hz => hz.1)).trans hr.image_eq.subset).trans hDS)
    · exact coneSet_mono x (hJD.trans hDS)
    · exact segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num))))
    · exact segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num))))
  have hmap : ∀ i, f '' P i = Q i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hsource : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ P i ↔ z ∈ Z i := by
    intro i
    fin_cases i
    · exact hCgerm
    · exact hFgerm
    · exact hBgerm
    · exact hβgerm
    · exact hAgerm
  have htarget : ∀ i, ∀ᶠ z in 𝓝 y, z ∈ Q i ↔ z ∈ Z' i := by
    intro i
    fin_cases i
    · exact hCgerm'
    · exact hFgerm'
    · exact hBgerm'
    · exact hβgerm'
    · exact hAgerm'
  obtain ⟨U, V, hU, hV, hxU, hyV, _, _, hfUV, hflags⟩ :=
    hf.exists_open_restriction_of_finite_germs (hdim.trans hdim'.symm) hSnhds hfx
      hPsub hmap hsource htarget
  exact ⟨U, V, f, hU, hV, hxU, hyV, hfUV, hfx,
    hflags 0, hflags 1, hflags 2, hflags 3, hflags 4⟩

theorem IsBridgeDisk.exists_local_equivalence_at_frontier
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    {C' A' B' : Set F} {a' b' y : F} (h' : IsBridgeDisk C' A' B' a' b')
    (hdim : Module.finrank ℝ E = 3) (hdim' : Module.finrank ℝ F = 3)
    (hC : IsPLBall 3 C) (hC' : IsPLBall 3 C')
    (hxβ : x ∈ B ∩ frontier C) (hyβ : y ∈ B' ∩ frontier C')
    (hx : x ∉ ({a, b} : Set E)) (hy : y ∉ ({a', b'} : Set F)) :
    ∃ (U : Set E) (V : Set F) (f : E → F),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ IsPLHomeomorphOn f U V ∧ f x = y ∧
      f '' (U ∩ C) = V ∩ C' ∧ f '' (U ∩ frontier C) = V ∩ frontier C' ∧
      f '' (U ∩ B) = V ∩ B' ∧ f '' (U ∩ (B ∩ frontier C)) = V ∩ (B' ∩ frontier C') ∧
      f '' (U ∩ A) = V ∩ A' := by
  obtain ⟨S, D, J, r, η, hSfin, hScone, hS, hSnhds, hDS, hr, hη, hJD, hmeet,
    hCgerm, hFgerm, hBgerm, hβgerm, hAgerm⟩ := h.exists_conical_frontier_model hdim hC hxβ hx
  obtain ⟨S', D', J', r', η', hSfin', hScone', hS', hSnhds', hDS', hr', hη', hJD', hmeet',
    hCgerm', hFgerm', hBgerm', hβgerm', hAgerm'⟩ :=
      h'.exists_conical_frontier_model hdim' hC' hyβ hy
  let _ : Finite S.faces := hSfin.to_subtype
  let _ : Finite S'.faces := hSfin'.to_subtype
  obtain ⟨f, hf, hfx, hfC, hfF, hfB, hfβ₀, hfβ₁⟩ :=
    exists_isPLHomeomorphOn_cone_disk_crosscut_pair hScone hScone' hS hS'
      hDS hDS' hr hη hJD hmeet hr' hη' hJD' hmeet'
  let P : Fin 5 → Set E := ![coneSet x D, coneSet x (r '' stdSimplexBoundary 2),
    coneSet x J, segment ℝ x (η 0) ∪ segment ℝ x (η 1), ∅]
  let Q : Fin 5 → Set F := ![coneSet y D', coneSet y (r' '' stdSimplexBoundary 2),
    coneSet y J', segment ℝ y (η' 0) ∪ segment ℝ y (η' 1), ∅]
  let Z : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let Z' : Fin 5 → Set F := ![C', frontier C', B', B' ∩ frontier C', A']
  have hPsub : ∀ i, P i ⊆ coneSet x S.space := by
    intro i
    fin_cases i <;> dsimp [P]
    · exact coneSet_mono x hDS
    · exact coneSet_mono x (((image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hz => hz.1)).trans hr.image_eq.subset).trans hDS)
    · exact coneSet_mono x (hJD.trans hDS)
    · exact union_subset
        (segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num)))))
        (segment_subset_coneSet_of_mem x (hDS (hJD (hη.bijOn.mapsTo (by norm_num)))))
    · exact empty_subset _
  have hmap : ∀ i, f '' P i = Q i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact (image_union _ _ _).trans (congrArg₂ (· ∪ ·) hfβ₀ hfβ₁)
    · exact image_empty f
  have hsource : ∀ i, ∀ᶠ z in 𝓝 x, z ∈ P i ↔ z ∈ Z i := by
    intro i
    fin_cases i
    · exact hCgerm
    · exact hFgerm
    · exact hBgerm
    · exact hβgerm
    · filter_upwards [hAgerm] with z hz
      exact ⟨fun hz => hz.elim, fun hA => (hz hA).elim⟩
  have htarget : ∀ i, ∀ᶠ z in 𝓝 y, z ∈ Q i ↔ z ∈ Z' i := by
    intro i
    fin_cases i
    · exact hCgerm'
    · exact hFgerm'
    · exact hBgerm'
    · exact hβgerm'
    · filter_upwards [hAgerm'] with z hz
      exact ⟨fun hz => hz.elim, fun hA => (hz hA).elim⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, _, _, hfUV, hflags⟩ :=
    hf.exists_open_restriction_of_finite_germs (hdim.trans hdim'.symm) hSnhds hfx
      hPsub hmap hsource htarget
  exact ⟨U, V, f, hU, hV, hxU, hyV, hfUV, hfx,
    hflags 0, hflags 1, hflags 2, hflags 3, hflags 4⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsCoordinates.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Q" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "C₀" => (J ×ˢ J) ×ˢ I
local notation "A₀" => ({((0 : ℝ), (0 : ℝ))} ×ˢ I)
local notation "B₀" => (I ×ˢ {(0 : ℝ)}) ×ˢ I
local notation "O₀" => (Set.prod (Set.prod (Ioo (-1 / 4 : ℝ) (1 / 4)) (Ioo (-1 / 4 : ℝ) (1 / 4)))
  (Ioo (-1 / 4 : ℝ) (1 / 4)))

theorem IsPLHomeomorphOn.exists_open_chart_of_model
    {ι : Type*} {U : Set E} {V : Set Q} {f : E → Q} {x : E}
    (hf : IsPLHomeomorphOn f U V) (hU : IsOpen U) (hV : IsOpen V) (hx : x ∈ U)
    (e : Q ≃ᵃ[ℝ] Q) {O : Set Q} (hO : IsOpen O) (h0 : (0 : Q) ∈ O)
    (hfx : f x = e 0) {S : ι → Set E} {T Z : ι → Set Q}
    (hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i)
    (hmodel : ∀ p ∈ O, ∀ i, e p ∈ T i ↔ p ∈ Z i) :
    ∃ (U' : Set E) (V' : Set Q) (g : E → Q), IsOpen U' ∧ IsOpen V' ∧ x ∈ U' ∧
      (0 : Q) ∈ V' ∧ IsPLHomeomorphOn g U' V' ∧ g x = 0 ∧
      ∀ z ∈ U', ∀ i, z ∈ S i ↔ g z ∈ Z i := by
  have he := isPLHomeomorphOn_univ_of_affineEquiv e
  have hei := isPLHomeomorphOn_univ_of_affineEquiv e.symm
  have heO : IsOpen (e '' O) := he.isOpen_image_of_isOpen isOpen_univ hO (subset_univ _)
  let U' := U ∩ f ⁻¹' (e '' O)
  have hU' : IsOpen U' := hf.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage hU heO
  have hx' : x ∈ U' := ⟨hx, ⟨0, h0, hfx.symm⟩⟩
  have himage : IsOpen (f '' U') := hf.isOpen_image_of_isOpen hV hU' inter_subset_left
  have hV' : IsOpen (e.symm '' (f '' U')) :=
    hei.isOpen_image_of_isOpen isOpen_univ himage (subset_univ _)
  have hg := (hf.restrict_isOpen hU' inter_subset_left himage).trans
    (hei.restrict_isOpen himage (subset_univ _) hV')
  have hgx : (e.symm ∘ f) x = 0 := by simp only [Function.comp_apply, hfx, e.symm_apply_apply]
  refine ⟨U', e.symm '' (f '' U'), e.symm ∘ f, hU', hV', hx',
    hgx ▸ hg.bijOn.mapsTo hx', hg, hgx, ?_⟩
  intro z hz i
  have hzO : e.symm (f z) ∈ O := by
    obtain ⟨p, hp, heq⟩ := hz.2
    rw [← heq, e.symm_apply_apply]
    exact hp
  have hmem : z ∈ S i ↔ f z ∈ T i := by
    constructor
    · intro hzS
      exact ((hmap i).subset ⟨z, ⟨hz.1, hzS⟩, rfl⟩).2
    · intro hzT
      obtain ⟨w, hw, heq⟩ := (hmap i).symm.subset ⟨hf.bijOn.mapsTo hz.1, hzT⟩
      exact hf.bijOn.injOn hw.1 hz.1 heq ▸ hw.2
  exact hmem.trans (by
    simpa only [e.apply_symm_apply, Function.comp_apply] using hmodel (e.symm (f z)) hzO i)

theorem IsBridgeDisk.exists_left_endpoint_chart
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (U : Set E) (V : Set Q) (f : E → Q), IsOpen U ∧ IsOpen V ∧ a ∈ U ∧
      (0 : Q) ∈ V ∧ IsPLHomeomorphOn f U V ∧ f a = 0 ∧
      ∀ z ∈ U,
        (z ∈ C ↔ 0 ≤ (f z).1.2) ∧ (z ∈ frontier C ↔ (f z).1.2 = 0) ∧
        (z ∈ B ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ 0 ≤ (f z).2) ∧
        (z ∈ B ∩ frontier C ↔ (f z).1.1 = 0 ∧ (f z).1.2 = 0 ∧ 0 ≤ (f z).2) ∧
        (z ∈ A ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ (f z).2 = 0) := by
  obtain ⟨U, V, f, hU, hV, haU, h0V, hf, hfa, hfC, hfF, hfB, hfβ, hfA⟩ :=
    h.exists_local_equivalence_at_endpoints isBridgeDisk_standardBox_axis hdim
      (by simp [Module.finrank_prod]) hC isPLBall_standardBox (Or.inl rfl) (Or.inl rfl)
  obtain ⟨hO, h0O, _, _, he0, hemodel⟩ := standardBoxBridgeLeftChart_on_openBox
  let S : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let T : Fin 5 → Set Q := ![C₀, frontier C₀, B₀, B₀ ∩ frontier C₀, A₀]
  let Z : Fin 5 → Set Q := ![{p | 0 ≤ p.1.2}, {p | p.1.2 = 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2}, {p | p.1.1 = 0 ∧ p.1.2 = 0 ∧ 0 ≤ p.2},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0}]
  have hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hmodel : ∀ p ∈ O₀, ∀ i, standardBoxBridgeLeftChart p ∈ T i ↔ p ∈ Z i := by
    intro p hp i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hemodel p hp
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  obtain ⟨U', V', g, hU', hV', haU', h0V', hg, hga, hflags⟩ :=
    hf.exists_open_chart_of_model hU hV haU standardBoxBridgeLeftChart hO h0O
      (hfa.trans he0.symm) hmap hmodel
  exact ⟨U', V', g, hU', hV', haU', h0V', hg, hga, fun z hz =>
    ⟨hflags z hz 0, hflags z hz 1, hflags z hz 2, hflags z hz 3, hflags z hz 4⟩⟩

theorem IsBridgeDisk.exists_right_endpoint_chart
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (U : Set E) (V : Set Q) (f : E → Q), IsOpen U ∧ IsOpen V ∧ b ∈ U ∧
      (0 : Q) ∈ V ∧ IsPLHomeomorphOn f U V ∧ f b = 0 ∧
      ∀ z ∈ U,
        (z ∈ C ↔ 0 ≤ (f z).1.2) ∧ (z ∈ frontier C ↔ (f z).1.2 = 0) ∧
        (z ∈ B ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ (f z).2 ≤ 0) ∧
        (z ∈ B ∩ frontier C ↔ (f z).1.1 = 0 ∧ (f z).1.2 = 0 ∧ (f z).2 ≤ 0) ∧
        (z ∈ A ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2 ∧ (f z).2 = 0) := by
  obtain ⟨U, V, f, hU, hV, hbU, h1V, hf, hfb, hfC, hfF, hfB, hfβ, hfA⟩ :=
    h.exists_local_equivalence_at_endpoints isBridgeDisk_standardBox_axis hdim
      (by simp [Module.finrank_prod]) hC isPLBall_standardBox (Or.inr rfl) (Or.inr rfl)
  obtain ⟨hO, h0O, _, _, he0, hemodel⟩ := standardBoxBridgeRightChart_on_openBox
  let S : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let T : Fin 5 → Set Q := ![C₀, frontier C₀, B₀, B₀ ∩ frontier C₀, A₀]
  let Z : Fin 5 → Set Q := ![{p | 0 ≤ p.1.2}, {p | p.1.2 = 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ 0}, {p | p.1.1 = 0 ∧ p.1.2 = 0 ∧ p.2 ≤ 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0}]
  have hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hmodel : ∀ p ∈ O₀, ∀ i, standardBoxBridgeRightChart p ∈ T i ↔ p ∈ Z i := by
    intro p hp i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hemodel p hp
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  obtain ⟨U', V', g, hU', hV', hbU', h0V', hg, hgb, hflags⟩ :=
    hf.exists_open_chart_of_model hU hV hbU standardBoxBridgeRightChart hO h0O
      (hfb.trans he0.symm) hmap hmodel
  exact ⟨U', V', g, hU', hV', hbU', h0V', hg, hgb, fun z hz =>
    ⟨hflags z hz 0, hflags z hz 1, hflags z hz 2, hflags z hz 3, hflags z hz 4⟩⟩

theorem IsBridgeDisk.exists_frontier_chart
    {C A B : Set E} {a b x : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C)
    (hxβ : x ∈ B ∩ frontier C) (hxends : x ∉ ({a, b} : Set E)) :
    ∃ (U : Set E) (V : Set Q) (f : E → Q), IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
      (0 : Q) ∈ V ∧ IsPLHomeomorphOn f U V ∧ f x = 0 ∧
      ∀ z ∈ U,
        (z ∈ C ↔ 0 ≤ (f z).1.2) ∧ (z ∈ frontier C ↔ (f z).1.2 = 0) ∧
        (z ∈ B ↔ (f z).1.1 = 0 ∧ 0 ≤ (f z).1.2) ∧
        (z ∈ B ∩ frontier C ↔ (f z).1.1 = 0 ∧ (f z).1.2 = 0) ∧ z ∉ A := by
  have hmβ : (((1 / 2 : ℝ), (0 : ℝ)), (0 : ℝ)) ∈ B₀ ∩ frontier C₀ := by
    have hm := standardBoxBridgeMiddleChart_on_openBox
    have hz := (hm.2.2.2.2.2 0 hm.2.1).2.2.2.1.mpr (by simp)
    simpa only [hm.2.2.2.2.1] using hz
  have hmends : (((1 / 2 : ℝ), (0 : ℝ)), (0 : ℝ)) ∉
      ({(((0 : ℝ), (0 : ℝ)), (0 : ℝ)), (((0 : ℝ), (0 : ℝ)), (1 : ℝ))} : Set Q) := by
    norm_num
  obtain ⟨U, V, f, hU, hV, hxU, hmV, hf, hfx, hfC, hfF, hfB, hfβ, hfA⟩ :=
    h.exists_local_equivalence_at_frontier isBridgeDisk_standardBox_axis hdim
      (by simp [Module.finrank_prod]) hC isPLBall_standardBox hxβ hmβ hxends hmends
  obtain ⟨hO, h0O, _, _, he0, hemodel⟩ := standardBoxBridgeMiddleChart_on_openBox
  let S : Fin 5 → Set E := ![C, frontier C, B, B ∩ frontier C, A]
  let T : Fin 5 → Set Q := ![C₀, frontier C₀, B₀, B₀ ∩ frontier C₀, A₀]
  let Z : Fin 5 → Set Q := ![{p | 0 ≤ p.1.2}, {p | p.1.2 = 0},
    {p | p.1.1 = 0 ∧ 0 ≤ p.1.2}, {p | p.1.1 = 0 ∧ p.1.2 = 0}, ∅]
  have hmap : ∀ i, f '' (U ∩ S i) = V ∩ T i := by
    intro i
    fin_cases i
    · exact hfC
    · exact hfF
    · exact hfB
    · exact hfβ
    · exact hfA
  have hmodel : ∀ p ∈ O₀, ∀ i, standardBoxBridgeMiddleChart p ∈ T i ↔ p ∈ Z i := by
    intro p hp i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hemodel p hp
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact iff_false_intro h5
  obtain ⟨U', V', g, hU', hV', hxU', h0V', hg, hgx, hflags⟩ :=
    hf.exists_open_chart_of_model hU hV hxU standardBoxBridgeMiddleChart hO h0O
      (hfx.trans he0.symm) hmap hmodel
  refine ⟨U', V', g, hU', hV', hxU', h0V', hg, hgx, fun z hz =>
    ⟨hflags z hz 0, hflags z hz 1, hflags z hz 2, hflags z hz 3, ?_⟩⟩
  exact fun hA => (hflags z hz 4).mp hA

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskLocalChartsCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskBoundaryCollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsBridgeDisk.exists_arcPatternChart
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (Φ : (ℝ × ℝ) × ℝ → E) (N : Set ((ℝ × ℝ) × ℝ)) (Ω : Set E) (τ : ℝ),
      IsOpen N ∧ IsOpen Ω ∧ IsPLHomeomorphOn Φ N Ω ∧ 0 < τ ∧
      coreSegment τ ⊆ N ∧ Φ '' coreSegment τ = B ∩ frontier C ∧
      Φ 0 = a ∧ Φ ((0, 0), τ) = b ∧
      (∀ p ∈ N, Φ p ∈ C ↔ 0 ≤ p.1.2) ∧
      (∀ p ∈ N, Φ p ∈ frontier C ↔ p.1.2 = 0) ∧
      (∀ p ∈ N, Φ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      (∀ p ∈ N, Φ p ∈ B ∩ frontier C ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ τ) ∧
      ∀ p ∈ N, Φ p ∈ A ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ (p.2 = 0 ∨ p.2 = τ) := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := h.exists_frontier_parametrization
  obtain ⟨U₀, V₀, f₀, hU₀, hV₀, haU₀, h0V₀, hf₀, hf₀a, hflags₀⟩ :=
    h.exists_left_endpoint_chart hdim hC
  obtain ⟨U₁, V₁, f₁, hU₁, hV₁, hbU₁, h0V₁, hf₁, hf₁b, hflags₁⟩ :=
    h.exists_right_endpoint_chart hdim hC
  let ψ₀ := Function.invFunOn f₀ U₀
  let ψ₁ := Function.invFunOn f₁ U₁
  have hψ₀ : IsPLHomeomorphOn ψ₀ V₀ (univ ∩ U₀) := by
    simpa only [univ_inter] using hf₀.symm
  have hψ₁ : IsPLHomeomorphOn ψ₁ V₁ (univ ∩ U₁) := by
    simpa only [univ_inter] using hf₁.symm
  have hleft : ∀ p ∈ V₀,
      (ψ₀ p ∈ C ↔ 0 ≤ p.1.2) ∧ (ψ₀ p ∈ frontier C ↔ p.1.2 = 0) ∧
      (ψ₀ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ 0 ≤ p.2) ∧
      (ψ₀ p ∈ B ∩ frontier C ↔ p.1.1 = 0 ∧ p.1.2 = 0 ∧ 0 ≤ p.2) ∧
      (ψ₀ p ∈ A ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0) := by
    intro p hp
    have hflags := hflags₀ (ψ₀ p) (hf₀.bijOn.surjOn.mapsTo_invFunOn hp)
    have heq : f₀ (ψ₀ p) = p := hf₀.bijOn.invOn_invFunOn.2 hp
    simpa only [heq] using hflags
  have hright : ∀ p ∈ V₁,
      (ψ₁ p ∈ C ↔ 0 ≤ p.1.2) ∧ (ψ₁ p ∈ frontier C ↔ p.1.2 = 0) ∧
      (ψ₁ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 ≤ 0) ∧
      (ψ₁ p ∈ B ∩ frontier C ↔ p.1.1 = 0 ∧ p.1.2 = 0 ∧ p.2 ≤ 0) ∧
      (ψ₁ p ∈ A ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2 ∧ p.2 = 0) := by
    intro p hp
    have hflags := hflags₁ (ψ₁ p) (hf₁.bijOn.surjOn.mapsTo_invFunOn hp)
    have heq : f₁ (ψ₁ p) = p := hf₁.bijOn.invOn_invFunOn.2 hp
    simpa only [heq] using hflags
  have hψ₀0 : ψ₀ 0 = γ 0 := by
    rw [hγ0, ← hf₀a]
    exact hf₀.bijOn.invOn_invFunOn.1 haU₀
  let P : Bool → Set (ℝ × ℝ) := fun i => if i then {p | p.2 = 0} else {p | 0 ≤ p.2}
  let Z : Bool → Set E := fun i => if i then frontier C else C
  let H : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ 0 ≤ p.2}
  have hP : ∀ i v (t : ℝ), 0 < t → (t • v ∈ P i ↔ v ∈ P i) := by
    intro i v t ht
    cases i
    · exact mul_nonneg_iff_of_pos_left ht
    · change t * v.2 = 0 ↔ v.2 = 0
      simp only [mul_eq_zero, ht.ne', false_or]
  have hH : ∀ v (t : ℝ), 0 < t → (t • v ∈ H ↔ v ∈ H) := by
    intro v t ht
    change t * v.1 = 0 ∧ 0 ≤ t * v.2 ↔ v.1 = 0 ∧ 0 ≤ v.2
    rw [mul_eq_zero, or_iff_right ht.ne', mul_nonneg_iff_of_pos_left ht]
  have hγA : γ 1 ∈ A := by
    rw [hγ1]
    exact (h.inter_frontier.symm.subset (mem_insert_of_mem a (mem_singleton b))).1
  have hleftD (p : (ℝ × ℝ) × ℝ) (hp : p ∈ V₀) :
      ψ₀ p ∈ B ∩ frontier C ↔ p.1 = 0 ∧ 0 ≤ p.2 := by
    simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_assoc] using
      (hleft p hp).2.2.2.1
  have hrightD (p : (ℝ × ℝ) × ℝ) (hp : p ∈ V₁) :
      ψ₁ p ∈ B ∩ frontier C ↔ p.1 = 0 ∧ p.2 ≤ 0 := by
    simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, and_assoc] using
      (hright p hp).2.2.2.1
  have hint : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ (ψ : (ℝ × ℝ) × ℝ → E)
      (V : Set ((ℝ × ℝ) × ℝ)) (U : Set E),
      IsOpen V ∧ IsOpen U ∧ IsPLHomeomorphOn ψ V (univ ∩ U) ∧ γ r ∈ U ∧
      (∀ p ∈ V, ψ p ∈ B ↔ p.1 ∈ H) ∧
      (∀ p ∈ V, ψ p ∈ B ∩ frontier C ↔ p.1 = 0) ∧
      (∀ i p, p ∈ V → (ψ p ∈ Z i ↔ p.1 ∈ P i)) ∧ ∀ p ∈ V, ψ p ∉ A := by
    intro r hr
    have hrI := Ioo_subset_Icc_self hr
    have hnot : γ r ∉ ({a, b} : Set E) := by
      intro hx
      rcases hx with hx | hx
      · exact hr.1.ne' (hγ.bijOn.injOn hrI ⟨le_rfl, zero_le_one⟩ (hx.trans hγ0.symm))
      · exact hr.2.ne (hγ.bijOn.injOn hrI ⟨zero_le_one, le_rfl⟩ (hx.trans hγ1.symm))
    obtain ⟨U, V, f, hU, hV, hxU, h0V, hf, hfx, hflags⟩ :=
      h.exists_frontier_chart hdim hC (hγ.bijOn.mapsTo hrI) hnot
    let ψ := Function.invFunOn f U
    have hlocal (p : (ℝ × ℝ) × ℝ) (hp : p ∈ V) :
        (ψ p ∈ C ↔ 0 ≤ p.1.2) ∧ (ψ p ∈ frontier C ↔ p.1.2 = 0) ∧
        (ψ p ∈ B ↔ p.1.1 = 0 ∧ 0 ≤ p.1.2) ∧
        (ψ p ∈ B ∩ frontier C ↔ p.1.1 = 0 ∧ p.1.2 = 0) ∧ ψ p ∉ A := by
      have hg := hflags (ψ p) (hf.bijOn.surjOn.mapsTo_invFunOn hp)
      have heq : f (ψ p) = p := hf.bijOn.invOn_invFunOn.2 hp
      simpa only [heq] using hg
    refine ⟨ψ, V, U, hV, hU, by simpa only [univ_inter] using hf.symm, hxU,
      fun p hp => (hlocal p hp).2.2.1, ?_, ?_, fun p hp => (hlocal p hp).2.2.2.2⟩
    · intro p hp
      simpa only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] using
        (hlocal p hp).2.2.2.1
    · intro i p hp
      cases i
      · exact (hlocal p hp).1
      · exact (hlocal p hp).2.1
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hcoreimg, hB, hD, hZ, hA, hstart, hend⟩ :=
    exists_arcPatternStraightening_with_ends P hP H hH hγ.isPiecewiseAffineOn.continuousOn
      hγ.bijOn.injOn (fun _ _ => mem_univ _) (fun _ hr => hγ.bijOn.mapsTo hr) hγA
      hV₀ hU₀ hψ₀ h0V₀ hψ₀0 (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc]
        using (hleft p hp).2.2.1) hleftD
      (fun i p hp => by
        cases i with
        | false => exact (hleft p hp).1
        | true => exact (hleft p hp).2.1)
      (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc] using (hleft p hp).2.2.2.2)
      hV₁ hU₁ hψ₁ (hγ1.symm ▸ hbU₁)
      (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc] using (hright p hp).2.2.1)
      hrightD
      (fun i p hp => by
        cases i with
        | false => exact (hright p hp).1
        | true => exact (hright p hp).2.1)
      (fun p hp => by simpa only [H, mem_ofPred_eq, and_assoc] using (hright p hp).2.2.2.2) hint
  refine ⟨Φ, N, Ω, τ, hN, hΩ, by simpa only [univ_inter] using hΦ, hτ, hcore,
    hcoreimg.trans hγ.image_eq, hstart.trans hγ0, hend.trans hγ1,
    hZ false, hZ true, ?_, hD, ?_⟩
  · simpa only [H, mem_ofPred_eq, and_assoc] using hB
  · simpa only [H, mem_ofPred_eq, and_assoc] using hA

theorem IsBridgeDisk.exists_boundary_collar
    {C A B : Set E} {a b : E} (h : IsBridgeDisk C A B a b)
    (hdim : Module.finrank ℝ E = 3) (hC : IsPLBall 3 C) :
    ∃ (W : Set E) (c : E × ℝ → E), IsPolyhedron W ∧ W ⊆ C ∧
      W ∈ 𝓝ˢ[C] (frontier C) ∧
      IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W ∧
      (∀ x ∈ frontier C, c (x, 0) = x) ∧ W ∩ frontier C = frontier C ∧
      B ∩ W = c '' ((B ∩ frontier C) ×ˢ Icc (0 : ℝ) 2) ∧
      c '' ({a, b} ×ˢ Icc (0 : ℝ) 2) ⊆ A := by
  classical
  obtain ⟨Φ, N, Ω, τ, hN, hΩ, hΦ, hτ, hcore, hβ, hstart, hend,
    hΦC, hΦF, hΦB, -, hΦA⟩ := h.exists_arcPatternChart hdim hC
  obtain ⟨K, hKfin, hKspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 3 K.space := hKspace.symm ▸ hC
  have hfront : (boundaryComplex 3 K).space = frontier C := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank hdim K
      hK.isCombinatorialManifoldWithBoundary, hKspace]
  obtain ⟨q, hq, -, -, -, -, -⟩ := h
  have hB : IsPLBall 2 B := ⟨q, hq⟩
  obtain ⟨ε, W, ρ, hε, hW, hWK, hWnhds, hρ, hbase, hWF, hWB, hends⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_collar_with_trace_of_arcPatternChart K
      (isPLSphere_boundaryComplex_space_of_isPLBall K hK) (subset_univ _)
      hB.isPolyhedron.isClosed (by rw [hfront]) hN hΩ
      (by simpa only [univ_inter] using hΦ) hτ hcore hβ
      (by simpa only [hKspace] using hΦC) (by simpa only [hfront] using hΦF) hΦB
      (fun p hp hu hv hz => (hΦA p hp).mpr ⟨hu, hv, hz⟩)
  simp only [hfront, hKspace] at hWK hWnhds hρ hbase hWF hWB
  rw [hstart, hend] at hends
  let u : ℝ → ℝ := fun t => (ε / 2) * t
  have hu : IsPLHomeomorphOn u (Icc (0 : ℝ) 2) (Icc (0 : ℝ) ε) := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc (half_pos hε)
      (a := 0) (b := 2) (c := 0) (a' := 0) (b' := ε) (by ring) (by ring)
  have hFpoly : IsPolyhedron (frontier C) := by
    rw [← hfront]
    exact isPolyhedron_space _
  let c : E × ℝ → E := ρ ∘ Prod.map id u
  have hc : IsPLHomeomorphOn c (frontier C ×ˢ Icc (0 : ℝ) 2) W :=
    (hFpoly.isPLHomeomorphOn_id.prodMap hu).trans hρ
  have himage (P : Set E) : c '' (P ×ˢ Icc (0 : ℝ) 2) = ρ '' (P ×ˢ Icc (0 : ℝ) ε) := by
    change (ρ ∘ Prod.map id u) '' (P ×ˢ Icc (0 : ℝ) 2) = _
    rw [image_comp, prodMap_image_prod, image_id, hu.image_eq]
  refine ⟨W, c, hW, hWK, hWnhds, hc, ?_, hWF, ?_, ?_⟩
  · intro x hx
    simpa only [c, Function.comp_apply, Prod.map_apply, id_eq, u, mul_zero] using hbase x hx
  · rw [inter_comm, himage]
    exact hWB
  · rw [himage]
    exact hends

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskBoundaryCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphericalArcChartMatching.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Q" => (ℝ × ℝ) × ℝ

private def arcPlaneEmbedding (τ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] Q where
  toFun z := ((z.1, 0), τ * z.2)
  map_add' := by intro x y; ext <;> simp [mul_add]
  map_smul' := by intro t x; ext <;> simp [mul_left_comm]

private theorem exists_rectangle_subset_of_axis_subset
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (haxis : {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ⊆ U) :
    ∃ δ > 0, Icc (-δ) δ ×ˢ Icc (-δ) (1 + δ) ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_singleton.prod isCompact_Icc).exists_cthickening_subset_open hU haxis
  refine ⟨δ, hδ, fun z hz => hδU ?_⟩
  let t := max 0 (min 1 z.2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hdist : |z.2 - t| ≤ δ := by
    dsimp [t]
    rcases le_total z.2 0 with h | h
    · rw [min_eq_right (h.trans zero_le_one), max_eq_left h,
        sub_zero, abs_of_nonpos h]
      linarith [hz.2.1]
    · rw [max_eq_right (le_min zero_le_one h)]
      rcases le_total z.2 1 with h' | h'
      · rw [min_eq_right h', sub_self, abs_zero]
        exact hδ.le
      · rw [min_eq_left h', abs_of_nonneg (sub_nonneg.mpr h')]
        linarith [hz.2.2]
  apply mem_cthickening_of_dist_le z (0, t) δ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)
    ⟨rfl, ht0, ht1⟩
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff]
  exact ⟨abs_le.mpr hz.1, hdist⟩

private theorem isPLHomeomorphOn_arcPlaneEmbedding {τ : ℝ} (hτ : τ ≠ 0)
    {R : Set (ℝ × ℝ)} (hR : IsPolyhedron R) :
    IsPLHomeomorphOn (arcPlaneEmbedding τ) R (arcPlaneEmbedding τ '' R) := by
  have hpl := isPiecewiseAffineOn_of_affine (arcPlaneEmbedding τ).toAffineMap isOpen_univ
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hR
    (hpl.mono_of_isPolyhedron hR (subset_univ _))
  apply InjOn.bijOn_image
  intro x _ y _ hxy
  exact Prod.ext (congrArg (fun p : Q => p.1.1) hxy)
    (mul_left_cancel₀ hτ (congrArg Prod.snd hxy))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_spheres_eq_on_charted_arc
    {S : Set E} {S' : Set F} (hS : IsPLSphere 2 S) (hS' : IsPLSphere 2 S')
    {Φ : Q → E} {Φ' : Q → F} {N N' : Set Q} {Ω : Set E} {Ω' : Set F}
    (hN : IsOpen N) (hN' : IsOpen N')
    (hΦ : IsPLHomeomorphOn Φ N Ω) (hΦ' : IsPLHomeomorphOn Φ' N' Ω')
    {τ τ' : ℝ} (hτ : 0 < τ) (hτ' : 0 < τ')
    (hcore : coreSegment τ ⊆ N) (hcore' : coreSegment τ' ⊆ N')
    (hplane : ∀ p ∈ N, p.1.2 = 0 → Φ p ∈ S)
    (hplane' : ∀ p ∈ N', p.1.2 = 0 → Φ' p ∈ S') :
    ∃ b : E → F, IsPLHomeomorphOn b S S' ∧
      b '' (Φ '' coreSegment τ) = Φ' '' coreSegment τ' ∧
      b (Φ 0) = Φ' 0 ∧ b (Φ ((0, 0), τ)) = Φ' ((0, 0), τ') ∧
      ∀ t ∈ Icc (0 : ℝ) 1, b (Φ ((0, 0), τ * t)) = Φ' ((0, 0), τ' * t) := by
  classical
  let e := arcPlaneEmbedding τ
  let e' := arcPlaneEmbedding τ'
  have hec : Continuous e := (arcPlaneEmbedding τ).continuous_of_finiteDimensional
  have hec' : Continuous e' := (arcPlaneEmbedding τ').continuous_of_finiteDimensional
  have hNaxis : {(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1 ⊆ e ⁻¹' N ∩ e' ⁻¹' N' := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx0 : x = 0 := hx
    subst x
    constructor
    · exact hcore ⟨rfl, mul_nonneg hτ.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hτ.le).trans_eq (mul_one τ)⟩
    · exact hcore' ⟨rfl, mul_nonneg hτ'.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 hτ'.le).trans_eq (mul_one τ')⟩
  obtain ⟨δ, hδ, hRN⟩ := exists_rectangle_subset_of_axis_subset
    ((hN.preimage hec).inter (hN'.preimage hec')) hNaxis
  let R := Icc (-δ) δ ×ˢ Icc (-δ) (1 + δ)
  have hR : IsPLBall 2 R := isPLBall_two_prod (isPLBall_Icc (by linarith))
    (isPLBall_Icc (by linarith))
  have he : IsPLHomeomorphOn e R (e '' R) :=
    isPLHomeomorphOn_arcPlaneEmbedding hτ.ne' hR.isPolyhedron
  have he' : IsPLHomeomorphOn e' R (e' '' R) :=
    isPLHomeomorphOn_arcPlaneEmbedding hτ'.ne' hR.isPolyhedron
  have heN : e '' R ⊆ N := fun _ ⟨z, hz, hzy⟩ => hzy ▸ (hRN hz).1
  have heN' : e' '' R ⊆ N' := fun _ ⟨z, hz, hzy⟩ => hzy ▸ (hRN hz).2
  let g := Φ ∘ e
  let g' := Φ' ∘ e'
  let D := g '' R
  let D' := g' '' R
  have hg : IsPLHomeomorphOn g R D := by
    simpa only [g, D, image_comp] using he.trans
      (hΦ.restrict (hR.of_isPLHomeomorphOn he).isPolyhedron heN)
  have hg' : IsPLHomeomorphOn g' R D' := by
    simpa only [g', D', image_comp] using he'.trans
      (hΦ'.restrict (hR.of_isPLHomeomorphOn he').isPolyhedron heN')
  have hDS : D ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hplane (e z) (heN ⟨z, hz, rfl⟩) rfl
  have hDS' : D' ⊆ S' := by
    rintro _ ⟨z, hz, rfl⟩
    exact hplane' (e' z) (heN' ⟨z, hz, rfl⟩) rfl
  let f := g' ∘ Function.invFunOn g R
  have hf : IsPLHomeomorphOn f D D' := hg.symm.trans hg'
  obtain ⟨b, hb, hbf⟩ := exists_isPLHomeomorphOn_eqOn_disk_of_isPLSphere_two
    hS hS' (hR.of_isPLHomeomorphOn hg) hDS hf hDS'
  have haxisR : ∀ t ∈ Icc (0 : ℝ) 1, (0, t) ∈ R := by
    intro t ht
    exact ⟨⟨by linarith, hδ.le⟩, by constructor <;> linarith [ht.1, ht.2]⟩
  have haxis : ∀ t ∈ Icc (0 : ℝ) 1,
      b (Φ ((0, 0), τ * t)) = Φ' ((0, 0), τ' * t) := by
    intro t ht
    change b (g (0, t)) = g' (0, t)
    rw [hbf (hg.bijOn.mapsTo (haxisR t ht))]
    change g' (Function.invFunOn g R (g (0, t))) = g' (0, t)
    rw [hg.bijOn.invOn_invFunOn.1 (haxisR t ht)]
  have hcoreimg (a : ℝ) (ha : 0 < a) :
      coreSegment a = (fun t : ℝ => ((0, 0), a * t)) '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · intro p hp
      refine ⟨p.2 / a, ⟨div_nonneg hp.2.1 ha.le, (div_le_one ha).mpr hp.2.2⟩, ?_⟩
      apply Prod.ext
      · exact hp.1.symm
      · exact mul_div_cancel₀ _ ha.ne'
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨rfl, mul_nonneg ha.le ht.1,
        (mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq (mul_one a)⟩
  refine ⟨b, hb, ?_, ?_, ?_, haxis⟩
  · rw [hcoreimg τ hτ, hcoreimg τ' hτ', image_image, image_image, image_image]
    exact image_congr haxis
  · simpa only [mul_zero, Prod.mk_zero_zero] using haxis 0 (by norm_num)
  · simpa only [mul_one] using haxis 1 (by norm_num)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphericalArcChartMatching.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskEquivalence.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsBridgeDisk.exists_isPLHomeomorphOn_map_arc
    {C A B D A' B' : Set E3} {a b a' b' : E3}
    (h : IsBridgeDisk C A B a b) (h' : IsBridgeDisk D A' B' a' b')
    (hC : IsPLBall 3 C) (hD : IsPLBall 3 D) :
    ∃ G : E3 → E3, IsPLHomeomorphOn G C D ∧ G '' A = A' ∧ G a = a' ∧ G b = b' := by
  obtain ⟨Φ, N, Ω, τ, hN, -, hΦ, hτ, hcore, hβ, ha, hb, -, hΦF, -, -, -⟩ :=
    h.exists_arcPatternChart (by simp) hC
  obtain ⟨Φ', N', Ω', τ', hN', -, hΦ', hτ', hcore', hβ', ha', hb', -, hΦF', -, -, -⟩ :=
    h'.exists_arcPatternChart (by simp) hD
  obtain ⟨f, hf, hfβ, hfa, hfb, -⟩ := exists_isPLHomeomorphOn_spheres_eq_on_charted_arc
    hC.isPLSphere_frontier hD.isPLSphere_frontier hN hN' hΦ hΦ' hτ hτ' hcore hcore'
    (fun p hp hz => (hΦF p hp).mpr hz) (fun p hp hz => (hΦF' p hp).mpr hz)
  rw [hβ, hβ'] at hfβ
  rw [ha, ha'] at hfa
  rw [hb, hb'] at hfb
  obtain ⟨W, c, -, hWC, -, hc, hc0, -, hcB, -⟩ := h.exists_boundary_collar (by simp) hC
  obtain ⟨Z, d, -, hZD, -, hd, hd0, -, hdB, -⟩ := h'.exists_boundary_collar (by simp) hD
  obtain ⟨G, hG, hGf, hGA⟩ := exists_isPLHomeomorphOn_eqOn_boundary_map_bridge_arc_of_collars
    hC hD h h' hc hd hWC hZD hc0 hd0 hcB hdB hf hfβ
  exact ⟨G, hG, hGA, (hGf (h.inter_frontier.symm.subset (Or.inl rfl)).2).trans hfa,
    (hGf (h.inter_frontier.symm.subset (Or.inr rfl)).2).trans hfb⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskEquivalence.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StandardMarkedBridge.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Q" => (ℝ × ℝ) × ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => stdCenter 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1

private theorem exists_centered_square_parametrization :
    ∃ f : (Fin 3 → ℝ) → ℝ × ℝ, IsPLHomeomorphOn f Δ (J ×ˢ J) ∧ f p = 0 := by
  classical
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  have hP : IsPLBall 2 (J ×ˢ J) :=
    isPLBall_two_prod (isPLBall_Icc (by norm_num)) (isPLBall_Icc (by norm_num))
  obtain ⟨K, hKfin, hKspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKspace.symm ▸ hP
  have hfront : (boundaryComplex 2 K).space = frontier (J ×ˢ J) := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [Module.finrank_prod]) K hK.isCombinatorialManifoldWithBoundary, hKspace]
  have h0int : (0 : ℝ × ℝ) ∈ interior (J ×ˢ J) := by
    rw [interior_prod_eq, interior_Icc]
    exact ⟨by norm_num, by norm_num⟩
  apply hP.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq_of_notMem_boundaryComplex K hKspace
  exact ⟨interior_subset h0int, by rw [hfront]; exact fun h => h.2 h0int⟩

theorem exists_isBridgeDisk_prism_axis :
    ∃ (C B : Set E3) (ρ : (Fin 3 → ℝ) × ℝ → E3),
      IsPLBall 3 C ∧ IsPLHomeomorphOn ρ (Δ ×ˢ I) C ∧
      IsBridgeDisk C (ρ '' ({p} ×ˢ I)) B (ρ (p, 0)) (ρ (p, 1)) := by
  classical
  obtain ⟨f, hf, hfp⟩ := exists_centered_square_parametrization
  let C₀ : Set Q := (J ×ˢ J) ×ˢ I
  let B₀ : Set Q := (I ×ˢ {(0 : ℝ)}) ×ˢ I
  let A₀ : Set Q := {((0 : ℝ), (0 : ℝ))} ×ˢ I
  have hC₀ : IsPLBall 3 C₀ := isPLBall_standardBox
  have hbridge : IsBridgeDisk C₀ A₀ B₀ (((0 : ℝ), (0 : ℝ)), (0 : ℝ)) ((0, 0), 1) :=
    isBridgeDisk_standardBox_axis
  let e : Q ≃ₗ[ℝ] E3 := LinearEquiv.ofFinrankEq Q E3 (by simp [Module.finrank_prod])
  let C := e '' C₀
  let B := e '' B₀
  have he : IsPLHomeomorphOn e C₀ C :=
    (isPLHomeomorphOn_univ_of_affineEquiv e.toAffineEquiv).restrict hC₀.isPolyhedron
      (subset_univ _)
  have hC : IsPLBall 3 C := hC₀.of_isPLHomeomorphOn he
  let ρ : (Fin 3 → ℝ) × ℝ → E3 := e ∘ Prod.map f id
  have hρ : IsPLHomeomorphOn ρ (Δ ×ˢ I) C :=
    (hf.prodMap (isPLBall_Icc zero_lt_one).isPolyhedron.isPLHomeomorphOn_id).trans he
  have haxis : ρ '' ({p} ×ˢ I) = e '' A₀ := by
    change (e ∘ Prod.map f id) '' ({p} ×ˢ I) = e '' A₀
    rw [image_comp, prodMap_image_prod, image_singleton, hfp, image_id]
    rfl
  have h0 : ρ (p, 0) = e ((0, 0), 0) := by
    change e (f p, (0 : ℝ)) = e ((0, 0), 0)
    rw [hfp]
    rfl
  have h1 : ρ (p, 1) = e ((0, 0), 1) := by
    change e (f p, (1 : ℝ)) = e ((0, 0), 1)
    rw [hfp]
    rfl
  refine ⟨C, B, ρ, hC, hρ, ?_⟩
  rw [haxis, h0, h1]
  exact hbridge.image he (by simp [Module.finrank_prod])
    hC₀.isPolyhedron.isClosed hC.isPolyhedron.isClosed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StandardMarkedBridge.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskPrism.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => Fin 3 → ℝ

theorem IsBridgeDisk.exists_prism_axis
    {C A B : Set E3} {a b : E3} (h : IsBridgeDisk C A B a b) (hC : IsPLBall 3 C) :
    ∃ ρ : V2 × ℝ → E3,
      IsPLHomeomorphOn ρ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) C ∧
      ρ '' ({stdCenter 1} ×ˢ Icc (0 : ℝ) 1) = A ∧
      ρ (stdCenter 1, 0) = a ∧ ρ (stdCenter 1, 1) = b := by
  obtain ⟨C₀, B₀, ρ₀, hC₀, hρ₀, hb₀⟩ := exists_isBridgeDisk_prism_axis
  obtain ⟨G, hG, hGA, hGa, hGb⟩ := hb₀.exists_isPLHomeomorphOn_map_arc h hC₀ hC
  refine ⟨G ∘ ρ₀, hρ₀.trans hG, ?_, hGa, hGb⟩
  rw [image_comp]
  exact hGA

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BridgeDiskPrism.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PrismCapAdjustment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_prism_cap_images_preserving_axis
    (hdim : Module.finrank ℝ E = 2) {P : Set E} (hP : IsHPolytope P)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    (hp : r (stdCenter 1) ∈ interior P)
    {C D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (P ×ˢ Icc (0 : ℝ) 1) C)
    (hD₀ : D₀ ⊆ frontier C) (hD₁ : D₁ ⊆ frontier C) (hdis : Disjoint D₀ D₁)
    {r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hρ0 : ρ (r (stdCenter 1), 0) = r₀ (stdCenter 1))
    (hρ1 : ρ (r (stdCenter 1), 1) = r₁ (stdCenter 1)) :
    ∃ σ : E × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn σ (P ×ˢ Icc (0 : ℝ) 1) C ∧
      σ '' (P ×ˢ {(0 : ℝ)}) = D₀ ∧ σ '' (P ×ˢ {(1 : ℝ)}) = D₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ (r (stdCenter 1), t) = ρ (r (stdCenter 1), t) := by
  classical
  let Q := P ×ˢ Icc (0 : ℝ) 1
  let v := Function.invFunOn ρ Q
  have hQ : IsHPolytope Q := hP.prod isHPolytope_Icc
  have hPball : IsPLBall 2 P := ⟨r, hr⟩
  have hQball : IsPLBall 3 Q := isPLBall_three_prod hPball (isPLBall_Icc zero_lt_one)
  have hC : IsPLBall 3 C := hQball.of_isPLHomeomorphOn hρ
  have hv : IsPLHomeomorphOn v C Q := hρ.symm
  have hdimQ : Module.finrank ℝ (E × ℝ) = 3 := by
    rw [Module.finrank_prod, hdim]
    simp
  have hQint : (interior Q).Nonempty := by
    refine ⟨(r (stdCenter 1), (1 / 2 : ℝ)), ?_⟩
    rw [interior_prod_eq, interior_Icc]
    exact ⟨hp, by norm_num⟩
  have hS : IsPLSphere 2 (frontier Q) := hQ.isPLSphere_frontier hdimQ hQint
  have hdimF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (E × ℝ) := by rw [hdimQ]; simp
  have hvfront : v '' frontier C = frontier Q :=
    hv.image_frontier hdimF hC.isPolyhedron.isClosed hQ.isClosed
  have hvD (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : D ⊆ frontier C) :
      v '' D ⊆ frontier Q := (image_mono hD).trans hvfront.subset
  have hv₀ : IsPLHomeomorphOn v D₀ (v '' D₀) :=
    hv.restrict (IsPLBall.isPolyhedron ⟨r₀, hr₀⟩)
      (hD₀.trans hC.isPolyhedron.isClosed.frontier_subset)
  have hv₁ : IsPLHomeomorphOn v D₁ (v '' D₁) :=
    hv.restrict (IsPLBall.isPolyhedron ⟨r₁, hr₁⟩)
      (hD₁.trans hC.isPolyhedron.isClosed.frontier_subset)
  have hvdis : Disjoint (v '' D₀) (v '' D₁) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq := hv.bijOn.injOn (hC.isPolyhedron.isClosed.frontier_subset (hD₁ hy))
      (hC.isPolyhedron.isClosed.frontier_subset (hD₀ hx)) hyx
    exact disjoint_left.mp hdis hx (heq ▸ hy)
  have hcap (a : ℝ) : IsPLHomeomorphOn (fun x => (r x, a))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (P ×ˢ {a}) := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hcapfront : ∀ a ∈ ({0, 1} : Set ℝ), P ×ˢ {a} ⊆ frontier Q := by
    intro a ha z hz
    rw [frontier_prod_eq, hP.isClosed.closure_eq, frontier_Icc zero_le_one]
    exact Or.inl ⟨hz.1, hz.2 ▸ ha⟩
  have hcapdis : Disjoint (P ×ˢ {(0 : ℝ)}) (P ×ˢ {(1 : ℝ)}) := by
    apply disjoint_left.mpr
    rintro z ⟨-, hz0⟩ ⟨-, hz1⟩
    have h01 : (0 : ℝ) = 1 := hz0.symm.trans hz1
    norm_num at h01
  let g₀ := (v ∘ r₀) ∘ Function.invFunOn (fun x => (r x, (0 : ℝ)))
    (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))
  have hg₀ : IsPLHomeomorphOn g₀ (P ×ˢ {(0 : ℝ)}) (v '' D₀) :=
    (hcap 0).symm.trans (hr₀.trans hv₀)
  obtain ⟨f, hf, hfg, hfD₁, hfc⟩ :=
    exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk_marked hS hS
      (hPball.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0))
      (hcapfront 0 (Or.inl rfl)) (hcap 1) (hr₁.trans hv₁)
      (hcapfront 1 (Or.inr rfl)) (hvD D₁ hD₁) hcapdis hvdis hg₀ (hvD D₀ hD₀)
  have hpΔ : stdCenter 1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  have hpP := interior_subset hp
  have hv0 : v (r₀ (stdCenter 1)) = (r (stdCenter 1), 0) := by
    rw [← hρ0]
    exact hρ.bijOn.invOn_invFunOn.1 ⟨hpP, by norm_num⟩
  have hv1 : v (r₁ (stdCenter 1)) = (r (stdCenter 1), 1) := by
    rw [← hρ1]
    exact hρ.bijOn.invOn_invFunOn.1 ⟨hpP, by norm_num⟩
  have hf0 : f (r (stdCenter 1), 0) = (r (stdCenter 1), 0) := by
    rw [hfg (show (r (stdCenter 1), (0 : ℝ)) ∈ P ×ˢ {0} from ⟨hpP, rfl⟩)]
    change v (r₀ (Function.invFunOn (fun x => (r x, (0 : ℝ)))
      (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (r (stdCenter 1), 0))) = _
    rw [(hcap 0).bijOn.invOn_invFunOn.1 hpΔ]
    exact hv0
  have hf1 : f (r (stdCenter 1), 1) = (r (stdCenter 1), 1) := hfc.trans hv1
  obtain ⟨g, hg, hgf, hgp⟩ := exists_isPLHomeomorphOn_prism_fixed_axis hP hp hf hf0 hf1
  have hg₀im : g '' (P ×ˢ {(0 : ℝ)}) = v '' D₀ :=
    (hgf.mono (hcapfront 0 (Or.inl rfl))).image_eq.trans (hfg.image_eq.trans hg₀.image_eq)
  have hg₁im : g '' (P ×ˢ {(1 : ℝ)}) = v '' D₁ :=
    (hgf.mono (hcapfront 1 (Or.inr rfl))).image_eq.trans hfD₁
  have hρv (D : Set (EuclideanSpace ℝ (Fin 3))) (hD : D ⊆ frontier C) :
      ρ '' (v '' D) = D := by
    rw [image_image]
    exact (image_congr fun x hx =>
      hρ.bijOn.invOn_invFunOn.2 (hC.isPolyhedron.isClosed.frontier_subset (hD hx))).trans
        (image_id _)
  refine ⟨ρ ∘ g, hg.trans hρ, ?_, ?_, fun t ht => ?_⟩
  · rw [image_comp, hg₀im, hρv D₀ hD₀]
  · rw [image_comp, hg₁im, hρv D₁ hD₁]
  · change ρ (g (r (stdCenter 1), t)) = ρ (r (stdCenter 1), t)
    rw [hgp t ht]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PrismCapAdjustment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StandardPrismCapAdjustment.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_prism_cap_images_preserving_stdCenter
    {C D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hρ : IsPLHomeomorphOn ρ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) C)
    (hD₀ : D₀ ⊆ frontier C) (hD₁ : D₁ ⊆ frontier C) (hdis : Disjoint D₀ D₁)
    {r₀ r₁ : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : IsPLHomeomorphOn r₀ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₀)
    (hr₁ : IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁)
    (hρ0 : ρ (stdCenter 1, 0) = r₀ (stdCenter 1))
    (hρ1 : ρ (stdCenter 1, 1) = r₁ (stdCenter 1)) :
    ∃ σ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn σ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ Icc (0 : ℝ) 1) C ∧
      σ '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(0 : ℝ)}) = D₀ ∧
      σ '' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3) ×ˢ {(1 : ℝ)}) = D₁ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ (stdCenter 1, t) = ρ (stdCenter 1, t) := by
  let π : (Fin 3 → ℝ) → ℝ × ℝ := fun x => (x 1, x 2)
  let P : Set (ℝ × ℝ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
  have hP : IsHPolytope P := isHPolytope_coordinate_triangle
  have hπ : IsPLHomeomorphOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P :=
    isPLHomeomorphOn_triangle_coordinate_projection
  have hp : stdCenter 1 ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
    openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)
  have hc : π (stdCenter 1) ∈ interior P := stdCenter_mem_interior_coordinate_triangle
  let φ := ρ ∘ Prod.map (Function.invFunOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3))) (id : ℝ → ℝ)
  have hI : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have hφ : IsPLHomeomorphOn φ (P ×ˢ Icc (0 : ℝ) 1) C :=
    (hπ.symm.prodMap hI).trans hρ
  have hφp (t : ℝ) : φ (π (stdCenter 1), t) = ρ (stdCenter 1, t) := by
    change ρ (Function.invFunOn π (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (π (stdCenter 1)), t) = _
    rw [hπ.bijOn.invOn_invFunOn.1 hp]
  obtain ⟨τ, hτ, hτ0, hτ1, hτp⟩ :=
    IsPLHomeomorphOn.exists_prism_cap_images_preserving_axis
      (by simp [Module.finrank_prod]) hP hπ hc hφ hD₀ hD₁ hdis hr₀ hr₁
      ((hφp 0).trans hρ0) ((hφp 1).trans hρ1)
  refine ⟨τ ∘ Prod.map π id, (hπ.prodMap hI).trans hτ, ?_, ?_, fun t ht => ?_⟩
  · rw [image_comp, prodMap_image_prod, hπ.image_eq, image_id]
    exact hτ0
  · rw [image_comp, prodMap_image_prod, hπ.image_eq, image_id]
    exact hτ1
  · change τ (π (stdCenter 1), t) = ρ (stdCenter 1, t)
    exact (hτp t ht).trans (hφp t)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StandardPrismCapAdjustment.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MarkedBridgePrism.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V2" => Fin 3 → ℝ
local notation "Δ" => Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
local notation "p" => stdCenter 1

theorem exists_marked_prism_of_isBridgeDisk
    {C A B D0 D1 : Set E3}
    (hC : IsPLBall 3 C)
    (hD0 : D0 ⊆ frontier C) (hD1 : D1 ⊆ frontier C)
    (hdis : Disjoint D0 D1)
    {r0 r1 : V2 → E3}
    (hr0 : IsPLHomeomorphOn r0 Δ D0)
    (hr1 : IsPLHomeomorphOn r1 Δ D1)
    (hb : IsBridgeDisk C A B (r0 p) (r1 p)) :
    ∃ ρ : V2 × ℝ → E3,
      IsPLHomeomorphOn ρ (Δ ×ˢ Icc (0 : ℝ) 1) C ∧
      ρ '' (Δ ×ˢ {(0 : ℝ)}) = D0 ∧
      ρ '' (Δ ×ˢ {(1 : ℝ)}) = D1 ∧
      ρ (p, 0) = r0 p ∧ ρ (p, 1) = r1 p ∧
      ρ '' ({p} ×ˢ Icc (0 : ℝ) 1) = A := by
  obtain ⟨τ, hτ, hτA, hτ0, hτ1⟩ := hb.exists_prism_axis hC
  obtain ⟨ρ, hρ, hρ0, hρ1, hρaxis⟩ :=
    hτ.exists_prism_cap_images_preserving_stdCenter hD0 hD1 hdis hr0 hr1 hτ0 hτ1
  refine ⟨ρ, hρ, hρ0, hρ1, (hρaxis 0 (by norm_num)).trans hτ0,
    (hρaxis 1 (by norm_num)).trans hτ1, ?_⟩
  have heq : EqOn ρ τ ({p} ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hxp : x = p := hx
    subst x
    exact hρaxis t ht
  exact heq.image_eq.trans hτA

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MarkedBridgePrism.lean ======
