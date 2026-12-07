-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Embedding/OpensChartRegion.lean, DifferentialGeometry/Topology/GraphBandChart.lean, DifferentialGeometry/Geometry/Curvature/ProductGraphPerturbation.lean, DifferentialGeometry/Geometry/Neck/SectionCurvature.lean, DifferentialGeometry/Geometry/Neck/ProductCapExclusion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Basic
import Submission.DG.Topology.Embedding.CompactFrontier
import Submission.DG.Topology.GraphBand
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.SmoothEmbeddingOpenTarget
import Submission.DG.Geometry.Curvature.Naturality.Pullback.Cross
import Submission.DG.Geometry.Curvature.Naturality.OpenRestriction
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Geometry.Metric.Construction.OpenExtension
import Submission.DG.Geometry.Metric.Convergence.DerivativeNorm.Locality
import Submission.DG.Geometry.Comparison.CheegerGromovTaylor.Pullback.CompleteMetricExtension
import Submission.DG.Topology.Manifold.SmoothEmbeddingFromOpen
import Submission.DG.Topology.SigmaCompactOpen
import Submission.DG.Geometry.Curvature.SectionalPerturbation
import Submission.DG.Geometry.Curvature.Product
import Submission.DG.Geometry.Metric.Construction.Immersion
import Submission.DG.Topology.Manifold.TransverseGraph
import Submission.DG.Topology.Manifold.LocallyPathConnected
import Submission.DG.Geometry.Neck.SpatialChart
import Submission.DG.Geometry.Curvature.RestrictedRoundCylinderSectional
import Submission.DG.Topology.Manifold.ContMDiff.OpenSubtype
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalCross
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.EqualDimensionImmersion
import Submission.DG.Geometry.Neck.SpatialLevelEmbedding
import Submission.DG.Geometry.Metric.Convergence.Defs
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Embedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Embedding/OpensChartRegion.lean ======
section


namespace DifferentialGeometry.Topology.Embedding

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (O : TopologicalSpace.Opens X) (V : TopologicalSpace.Opens Y) (e : O ≃ₜ V)

theorem interior_opens_chart_image (A : Set X) :
    interior ((fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' A)) =
      (fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' interior A) := by
  have hf : _root_.Topology.IsOpenEmbedding (fun p : O ↦ (e p : Y)) :=
    V.isOpenEmbedding'.comp e.isOpenEmbedding
  rw [← image_interior_of_isOpenEmbedding hf,
    ← O.isOpenEmbedding'.isOpenMap.preimage_interior_eq_interior_preimage
      continuous_subtype_val]

theorem frontier_opens_chart_image [T2Space Y] {A : Set X}
    (hA : IsCompact A) (hAO : A ⊆ O) :
    frontier ((fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' A)) =
      (fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' frontier A) := by
  have hcompact : IsCompact ((Subtype.val : O → X) ⁻¹' A) :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hA
      (fun x hx ↦ ⟨⟨x, hAO hx⟩, rfl⟩)
  have hf : _root_.Topology.IsOpenEmbedding (fun p : O ↦ (e p : Y)) :=
    V.isOpenEmbedding'.comp e.isOpenEmbedding
  rw [← image_frontier_of_isOpenEmbedding_of_isCompact hf hcompact,
    ← O.isOpenEmbedding'.isOpenMap.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val]

theorem closure_interior_opens_chart_image [T2Space Y] {A : Set X}
    (hA : IsCompact A) (hAO : A ⊆ O) (hreg : closure (interior A) = A) :
    closure (interior
      ((fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' A))) =
      (fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' A) := by
  let f : O → Y := fun p ↦ (e p : Y)
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hcompact : IsCompact ((Subtype.val : O → X) ⁻¹' A) :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hA
      (fun x hx ↦ ⟨⟨x, hAO hx⟩, rfl⟩)
  apply subset_antisymm
  · exact closure_minimal interior_subset (hcompact.image hf).isClosed
  · rw [interior_opens_chart_image]
    have hpre : (Subtype.val : O → X) ⁻¹' A =
        closure ((Subtype.val : O → X) ⁻¹' interior A) := by
      rw [← O.isOpenEmbedding'.isOpenMap.preimage_closure_eq_closure_preimage
        continuous_subtype_val, hreg]
    calc
      f '' ((Subtype.val : O → X) ⁻¹' A) =
          f '' closure ((Subtype.val : O → X) ⁻¹' interior A) := congrArg (f '' ·) hpre
      _ ⊆ closure (f '' ((Subtype.val : O → X) ⁻¹' interior A)) :=
        image_closure_subset_closure_image hf

theorem isPreconnected_interior_opens_chart_image {A : Set X}
    (hA : IsPreconnected (interior A)) (hAO : interior A ⊆ O) :
    IsPreconnected (interior
      ((fun p : O ↦ (e p : Y)) '' ((Subtype.val : O → X) ⁻¹' A))) := by
  rw [interior_opens_chart_image]
  exact (hA.preimage_of_isOpenMap Subtype.val_injective O.isOpenEmbedding'.isOpenMap
    (fun x hx ↦ ⟨⟨x, hAO hx⟩, rfl⟩)).image _
      (continuous_subtype_val.comp e.continuous).continuousOn

end DifferentialGeometry.Topology.Embedding
end
-- ====== end DifferentialGeometry/Topology/Embedding/OpensChartRegion.lean ======

-- ====== begin DifferentialGeometry/Topology/GraphBandChart.lean ======
section


namespace DifferentialGeometry.Topology

open Set

theorem frontier_graphBand_of_opens_product_chart
    {N M : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M]
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (e : O ≃ₜ V) (a b : N → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ p, a p < b p)
    (hband : {x : N × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1} ⊆ O) :
    frontier ((fun p : O ↦ (e p : M)) ''
      ((Subtype.val : O → N × ℝ) ⁻¹' {x | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1})) =
      range (fun p ↦ (e ⟨(p, a p), hband ⟨le_rfl, (hab p).le⟩⟩ : M)) ∪
      range (fun p ↦ (e ⟨(p, b p), hband ⟨(hab p).le, le_rfl⟩⟩ : M)) := by
  rw [Embedding.frontier_opens_chart_image O V e (isCompact_graphBand a b ha hb hab) hband,
    frontier_graphBand a b ha hb hab]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with ⟨p, hp⟩ | ⟨p, hp⟩
    · left
      refine ⟨p, ?_⟩
      have heq : (⟨(p, a p), hband ⟨le_rfl, (hab p).le⟩⟩ : O) = x :=
        Subtype.ext hp
      exact congrArg (fun q : O ↦ (e q : M)) heq
    · right
      refine ⟨p, ?_⟩
      have heq : (⟨(p, b p), hband ⟨(hab p).le, le_rfl⟩⟩ : O) = x :=
        Subtype.ext hp
      exact congrArg (fun q : O ↦ (e q : M)) heq
  · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨⟨(p, a p), hband ⟨le_rfl, (hab p).le⟩⟩, Or.inl ⟨p, rfl⟩, rfl⟩
    · exact ⟨⟨(p, b p), hband ⟨(hab p).le, le_rfl⟩⟩, Or.inr ⟨p, rfl⟩, rfl⟩

end DifferentialGeometry.Topology

set_option autoImplicit false
open Set

namespace DifferentialGeometry.Topology

theorem interior_eq_empty_of_frontier_graph_in_opens_product_chart
    {X M : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    (O : TopologicalSpace.Opens (X × ℝ)) (V : TopologicalSpace.Opens M)
    (e : O ≃ₜ V) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V)
    (f : X → ℝ)
    (hfront : ∀ p : V, p.val ∈ frontier K →
      (e.symm p).val ∈ range (fun x => (x, f x))) : interior K = ∅ := by
  let A : Set (X × ℝ) := (fun p : V => (e.symm p).val) '' ((Subtype.val : V → M) ⁻¹' K)
  have hpre : IsCompact ((Subtype.val : V → M) ⁻¹' K) :=
    _root_.Topology.IsInducing.subtypeVal.isCompact_preimage' hK
      (fun x hx => ⟨⟨x, hKV hx⟩, rfl⟩)
  have hA : IsCompact A := hpre.image (continuous_subtype_val.comp e.symm.continuous)
  have hAg : frontier A ⊆ range (fun x => (x, f x)) := by
    rw [show frontier A = (fun p : V => (e.symm p).val) ''
      ((Subtype.val : V → M) ⁻¹' frontier K) from
        Embedding.frontier_opens_chart_image V O e.symm hK hKV]
    rintro _ ⟨p, hp, rfl⟩
    exact hfront p hp
  have hAi := interior_eq_empty_of_frontier_subset_graph hA f hAg
  rw [show interior A = (fun p : V => (e.symm p).val) ''
      ((Subtype.val : V → M) ⁻¹' interior K) from
        Embedding.interior_opens_chart_image V O e.symm K] at hAi
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxV : x ∈ V := hKV (interior_subset hx)
  have hm : (e.symm ⟨x, hxV⟩).val ∈
      (fun p : V => (e.symm p).val) '' ((Subtype.val : V → M) ⁻¹' interior K) :=
    ⟨⟨x, hxV⟩, hx, rfl⟩
  rw [hAi] at hm
  exact hm

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/GraphBandChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/ProductGraphPerturbation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle _root_.Manifold
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem vertical_not_mem_range_of_tangent_sectional_lower_bound_of_small_metric_derivatives
    (h : SmoothRiemannianMetric J N)
    (g : SmoothRiemannianMetric (J.prod 𝓘(ℝ)) (N × ℝ))
    (e : M → N × ℝ) (p : M)
    (hinj : Function.Injective (mfderiv I (J.prod 𝓘(ℝ)) e p))
    (hdim : 1 < Module.finrank ℝ E)
    {ε c : ℝ} (hε : ε ≤ 1 / 4) (hc : 720 * ε < c)
    (hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      (h.prod (euclideanMetric (E := ℝ)))
      (h.prod (euclideanMetric (E := ℝ))) (e p) ≤ ε)
    (hsec : ∀ v w : TangentSpace I p,
      c * (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p v) *
        g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w) -
        (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p w)) ^ 2) ≤
        metricRm04StandardAt g (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v)
          (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w)
          (mfderiv I (J.prod 𝓘(ℝ)) e p v)) :
    (0, 1) ∉ range (mfderiv I (J.prod 𝓘(ℝ)) e p) := by
  let A : E →L[ℝ] F × ℝ := mfderiv I (J.prod 𝓘(ℝ)) e p
  rintro ⟨w, hw⟩
  have hw0 : w ≠ 0 := by
    intro hz
    have hh := congrArg Prod.snd hw
    simp only [hz, map_zero] at hh
    exact zero_ne_one hh
  obtain ⟨v, hv⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (M := E)
    hdim (show (w : E) ≠ 0 from hw0)
  let wE : E := w
  have hwA : A wE = (0, 1) := hw
  let z : E := v - (A v).2 • wE
  have hzA : A z = ((A v).1, 0) := by
    dsimp only [z]
    rw [map_sub, map_smul, hwA]
    ext <;> simp
  have hu : (A v).1 ≠ 0 := by
    intro hzero
    have hAv : A v = A ((A v).2 • wE) := by
      rw [map_smul, hwA]
      exact Prod.ext (by simpa using hzero) (by simp)
    have hvw : v = (A v).2 • wE := hinj hAv
    have heq : -(A v).2 • wE + (1 : ℝ) • v = 0 := by
      calc
        _ = -(A v).2 • wE + (A v).2 • wE := by rw [one_smul]; exact congrArg _ hvw
        _ = 0 := by rw [neg_smul, neg_add_cancel]
    have hv' : LinearIndependent ℝ ![wE, v] := hv
    have hcoeff := LinearIndependent.pair_iff.mp hv' (-(A v).2) 1 heq
    exact one_ne_zero hcoeff.2
  have hlow := hsec (show TangentSpace I p from z) w
  change c * (g.inner (e p) (A z) (A z) * g.inner (e p) (A wE) (A wE) -
    (g.inner (e p) (A z) (A wE)) ^ 2) ≤
    metricRm04StandardAt g (e p) (A z) (A wE) (A wE) (A z) at hlow
  rw [hzA, hwA] at hlow
  exact (not_lt_of_ge hlow)
    (metricRm04_lt_mul_gram_product_vertical_of_small_metric_derivatives
      h g (e p) hε hc hsmall ((A v).1) hu)

theorem exists_diffeomorph_graph_of_tangent_sectional_lower_bound_of_small_metric_derivatives
    [CompactSpace M] [ConnectedSpace M] [ConnectedSpace N]
    (h : SmoothRiemannianMetric J N)
    (g : SmoothRiemannianMetric (J.prod 𝓘(ℝ)) (N × ℝ))
    (e : M → N × ℝ) (he : IsSmoothEmbedding I (J.prod 𝓘(ℝ)) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hdim2 : 1 < Module.finrank ℝ E)
    {ε c : ℝ} (hε : ε ≤ 1 / 4) (hc : 720 * ε < c)
    (hsmall : ∀ p : M, ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      (h.prod (euclideanMetric (E := ℝ)))
      (h.prod (euclideanMetric (E := ℝ))) (e p) ≤ ε)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      c * (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p v) *
        g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w) -
        (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p w)) ^ 2) ≤
        metricRm04StandardAt g (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v)
          (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w)
          (mfderiv I (J.prod 𝓘(ℝ)) e p v)) :
    ∃ (η : N ≃ₘ⟮J, I⟯ M) (f : N → ℝ), ContMDiff J 𝓘(ℝ) ∞ f ∧
      ∀ p, e (η p) = (p, f p) := by
  let _ : LocallyPathConnectedSpace M :=
    DifferentialGeometry.Topology.Manifold.locallyPathConnectedSpace_of_modelWithCorners I
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  exact DifferentialGeometry.Topology.Manifold.exists_diffeomorph_graph_of_transverse_embedding
    e he.contMDiff he.isEmbedding.injective (fun p => DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.immersionAt_mfderiv_injective (he.isImmersion.isImmersionAt p)) hdim
    (fun p => vertical_not_mem_range_of_tangent_sectional_lower_bound_of_small_metric_derivatives
      h g e p ((fun p => DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.immersionAt_mfderiv_injective (he.isImmersion.isImmersionAt p)) p) hdim2 hε hc (hsmall p) (hsec p))

theorem interior_eq_empty_of_frontier_sectional_lower_bound_of_small_metric_derivatives
    [CompactSpace M] [ConnectedSpace M] [ConnectedSpace N]
    (h : SmoothRiemannianMetric J N)
    (g : SmoothRiemannianMetric (J.prod 𝓘(ℝ)) (N × ℝ))
    (e : M → N × ℝ) (he : IsSmoothEmbedding I (J.prod 𝓘(ℝ)) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hdim2 : 1 < Module.finrank ℝ E)
    {ε c : ℝ} (hε : ε ≤ 1 / 4) (hc : 720 * ε < c)
    (hsmall : ∀ p : M, ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      (h.prod (euclideanMetric (E := ℝ)))
      (h.prod (euclideanMetric (E := ℝ))) (e p) ≤ ε)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      c * (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p v) *
        g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w) -
        (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p w)) ^ 2) ≤
        metricRm04StandardAt g (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v)
          (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w)
          (mfderiv I (J.prod 𝓘(ℝ)) e p v))
    {K : Set (N × ℝ)} (hK : IsCompact K) (hfront : frontier K = range e) :
    interior K = ∅ := by
  obtain ⟨η, f, _, hgraph⟩ := exists_diffeomorph_graph_of_tangent_sectional_lower_bound_of_small_metric_derivatives
    h g e he hdim hdim2 hε hc hsmall hsec
  apply DifferentialGeometry.Topology.interior_eq_empty_of_frontier_subset_graph hK f
  rw [hfront]
  rintro _ ⟨x, rfl⟩
  exact ⟨η.symm x, by simpa only [η.apply_symm_apply] using (hgraph (η.symm x)).symm⟩

end DifferentialGeometry.Geometry.Curvature

end

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.CheegerGromovCompactness

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

theorem exists_diffeomorph_graph_of_tangent_sectional_lower_bound_in_open_product
    [CompactSpace M] [ConnectedSpace M] [ConnectedSpace N] [SigmaCompactSpace N]
    (h : SmoothRiemannianMetric J N) (O : TopologicalSpace.Opens (N × ℝ))
    (g : SmoothRiemannianMetric (J.prod 𝓘(ℝ)) O)
    (e : M → O) (he : Manifold.IsSmoothEmbedding I (J.prod 𝓘(ℝ)) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hdim2 : 1 < Module.finrank ℝ E)
    {ε c : ℝ} (hε : ε ≤ 1 / 4) (hc : 720 * ε < c)
    (hsmall : ∀ p : M, ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
      ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (e p) ≤ ε)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      c * (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p v) *
        g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w) -
        (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p w)) ^ 2) ≤
        metricRm04StandardAt g (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v)
          (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w)
          (mfderiv I (J.prod 𝓘(ℝ)) e p v)) :
    ∃ (η : N ≃ₘ⟮J, I⟯ M) (f : N → ℝ), ContMDiff J 𝓘(ℝ) ∞ f ∧
      ∀ p, (e (η p)).val = (p, f p) := by
  let _ : CompleteSpace F := FiniteDimensional.complete ℝ F
  let _ : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen (J.prod 𝓘(ℝ)) O.isOpen)
  let R := h.prod (euclideanMetric (E := ℝ))
  let e' : M → N × ℝ := Subtype.val ∘ e
  have he' : Manifold.IsSmoothEmbedding I (J.prod 𝓘(ℝ)) ∞ e' :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen I (J.prod 𝓘(ℝ)) O e he
  have hK : IsCompact (range e') := isCompact_range he'.contMDiff.continuous
  have hKO : range e' ⊆ O := by
    rintro _ ⟨p, rfl⟩
    exact (e p).property
  obtain ⟨G, V, hKV, hVO, hG, _⟩ :=
    exists_smooth_metric_agrees_on_neighborhood_of_is_compact R O g hK hKO
  have hmem (p : M) : (e p).val ∈ V := hKV (mem_range_self p)
  have hgerm (p : M) : ∀ᶠ y in 𝓝 (e p), ∀ v w : TangentSpace (J.prod 𝓘(ℝ)) y,
      (G.restrictOpen O).inner y v w = g.inner y v w := by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (V.isOpen.mem_nhds (hmem p))] with y hy
    exact hG y.val hy
  have hinner (p : M) (v w : TangentSpace (J.prod 𝓘(ℝ)) (e p)) :
      G.inner (e' p) v w = g.inner (e p) v w := hG _ (hmem p) v w
  have hderiv (p : M) : mfderiv I (J.prod 𝓘(ℝ)) e' p = mfderiv I (J.prod 𝓘(ℝ)) e p :=
    DifferentialGeometry.mfderiv_subtypeVal_comp e p
  have hnorm (p : M) (m : ℕ) : metricDerivNorm m G R R (e' p) =
      metricDerivNorm m g (R.restrictOpen O) (R.restrictOpen O) (e p) := by
    erw [← metricDerivNorm_restrictOpen G R R O m (e p)]
    exact metricDerivNorm_eq_of_metric_eventuallyEq m (G.restrictOpen O) g
      (R.restrictOpen O) (R.restrictOpen O) (e p) (hgerm p)
  have hRm (p : M) (u v w z : TangentSpace (J.prod 𝓘(ℝ)) (e p)) :
      metricRm04StandardAt G (e' p) u v w z = metricRm04StandardAt g (e p) u v w z := by
    have hr := metricRm04StandardAt_restrictOpen G O (e p) u v w z
    simp only [mfderiv_subtype_val_apply] at hr
    refine hr.symm.trans ?_
    change metricRm04At (G.restrictOpen O) (e p) (vec4 u v w z) =
      metricRm04At g (e p) (vec4 u v w z)
    rw [metricRm04At_eq_of_metric_eventuallyEq _ _ _ (hgerm p)]
  exact exists_diffeomorph_graph_of_tangent_sectional_lower_bound_of_small_metric_derivatives
    h G e' he' hdim hdim2 hε hc
    (fun p m hm => (hnorm p m).trans_le (hsmall p m hm)) (by
      intro p v w
      erw [hderiv, hinner, hinner, hinner, hRm]
      exact hsec p v w)

theorem interior_eq_empty_of_frontier_sectional_lower_bound_in_open_product
    [CompactSpace M] [ConnectedSpace M] [ConnectedSpace N] [SigmaCompactSpace N]
    (h : SmoothRiemannianMetric J N) (O : TopologicalSpace.Opens (N × ℝ))
    (g : SmoothRiemannianMetric (J.prod 𝓘(ℝ)) O)
    (e : M → O) (he : Manifold.IsSmoothEmbedding I (J.prod 𝓘(ℝ)) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) (hdim2 : 1 < Module.finrank ℝ E)
    {ε c : ℝ} (hε : ε ≤ 1 / 4) (hc : 720 * ε < c)
    (hsmall : ∀ p : M, ∀ m : ℕ, m ≤ 2 → metricDerivNorm m g
      ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
      ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (e p) ≤ ε)
    (hsec : ∀ (p : M) (v w : TangentSpace I p),
      c * (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p v) *
        g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w) -
        (g.inner (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v) (mfderiv I (J.prod 𝓘(ℝ)) e p w)) ^ 2) ≤
        metricRm04StandardAt g (e p) (mfderiv I (J.prod 𝓘(ℝ)) e p v)
          (mfderiv I (J.prod 𝓘(ℝ)) e p w) (mfderiv I (J.prod 𝓘(ℝ)) e p w)
          (mfderiv I (J.prod 𝓘(ℝ)) e p v))
    {K : Set (N × ℝ)} (hK : IsCompact K)
    (hfront : frontier K = range (Subtype.val ∘ e)) : interior K = ∅ := by
  obtain ⟨η, f, _, hgraph⟩ := exists_diffeomorph_graph_of_tangent_sectional_lower_bound_in_open_product
    h O g e he hdim hdim2 hε hc hsmall hsec
  apply DifferentialGeometry.Topology.interior_eq_empty_of_frontier_subset_graph hK f
  rw [hfront]
  rintro _ ⟨x, rfl⟩
  exact ⟨η.symm x, by simpa only [η.apply_symm_apply, Function.comp_apply] using (hgraph (η.symm x)).symm⟩

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature
open _root_.Manifold (IsSmoothEmbedding)
open CheegerGromovCompactness
variable {E₀ H₀ M : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace M] [ChartedSpace H₀ M]
  [IsManifold I₀ ∞ M] [T2Space M] {g : SmoothRiemannianMetric I₀ M}
  {E F H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [I.Boundaryless] [J.Boundaryless]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I ∞ A]
  [CompactSpace A] [ConnectedSpace A]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

theorem exists_diffeomorph_graph_of_tangent_sectional_lower_bound_in_product_chart
    (f : A → M) (hf : IsSmoothEmbedding I I₀ ∞ f)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hdim2 : 1 < Module.finrank ℝ E)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I₀⟯ V) (himage : ∀ q : A, f q ∈ V)
    {η c : ℝ} (hη : η ≤ 1 / 4) (hsmallη : 720 * η < c)
    (hsmall : ∀ y : V, y.val ∈ range f → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ η)
    (hsec : ∀ (q : A) (u v : TangentSpace I q),
      c * (g.inner (f q) (mfderiv I I₀ f q u) (mfderiv I I₀ f q u) *
        g.inner (f q) (mfderiv I I₀ f q v) (mfderiv I I₀ f q v) -
        (g.inner (f q) (mfderiv I I₀ f q u) (mfderiv I I₀ f q v)) ^ 2) ≤
      metricRm04StandardAt g (f q) (mfderiv I I₀ f q u) (mfderiv I I₀ f q v)
        (mfderiv I I₀ f q v) (mfderiv I I₀ f q u)) :
    ∃ (ψ : N ≃ₘ⟮J, I⟯ A) (a : N → ℝ), ContMDiff J 𝓘(ℝ) ∞ a ∧
      ∀ z : N, (Φ.symm ⟨f (ψ z), himage (ψ z)⟩).val = (z, a z) := by
  have hfm (q : A) : f q ∈ V := himage q
  let fV : A → V := fun q => ⟨f q, hfm q⟩
  have hfV : IsSmoothEmbedding I I₀ ∞ fV :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen I I₀ V fV hf
  let e : A → O := Φ.symm ∘ fV
  have he : IsSmoothEmbedding I (J.prod 𝓘(ℝ)) ∞ e := by
    have hec : ContMDiff I (J.prod 𝓘(ℝ)) ∞ e := Φ.symm.contMDiff.comp hfV.contMDiff
    refine ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv
      (by decide) hec ?_,
      (hec.continuous.isClosedEmbedding (Φ.symm.injective.comp hfV.isEmbedding.injective)).isEmbedding⟩
    intro q
    rw [mfderiv_comp q (Φ.symm.contMDiff.mdifferentiableAt (by decide))
      (hfV.contMDiff.mdifferentiableAt (by decide))]
    exact (Φ.symm.mfderivToContinuousLinearEquiv (by decide) (fV q)).injective.comp
      ((hfV.isImmersion.isImmersionAt q).mfderiv_injective (by simp))
  let G := Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ
  have hpoint (q : A) : Φ (e q) = fV q := Φ.apply_symm_apply (fV q)
  have hdf (q : A) : mfderiv I I₀ fV q = mfderiv I I₀ f q := by
    exact (DifferentialGeometry.mfderiv_subtypeVal_comp fV q).symm
  have hcomp (q : A) (v : TangentSpace I q) :
      mfderiv (J.prod 𝓘(ℝ)) I₀ Φ (e q) (mfderiv I (J.prod 𝓘(ℝ)) e q v) =
        mfderiv I I₀ f q v := by
    have hc := mfderiv_comp_apply q
      (Φ.contMDiff.mdifferentiableAt (by decide))
      (he.contMDiff.mdifferentiableAt (by decide)) v
    have heq : (Φ : O → V) ∘ e = fV := funext hpoint
    rw [heq, hdf] at hc
    exact hc.symm
  have hinner (q : A) (v w : TangentSpace I q) :
      G.inner (e q) (mfderiv I (J.prod 𝓘(ℝ)) e q v)
        (mfderiv I (J.prod 𝓘(ℝ)) e q w) =
      g.inner (f q) (mfderiv I I₀ f q v) (mfderiv I I₀ f q w) := by
    rw [Diffeomorph.pullbackMetricCross_inner, hcomp, hcomp]
    change g.inner ((Φ (e q)).val) _ _ = _
    rw [hpoint]
  have hRm (q : A) (u v : TangentSpace I q) :
      metricRm04StandardAt G (e q)
        (mfderiv I (J.prod 𝓘(ℝ)) e q u) (mfderiv I (J.prod 𝓘(ℝ)) e q v)
        (mfderiv I (J.prod 𝓘(ℝ)) e q v) (mfderiv I (J.prod 𝓘(ℝ)) e q u) =
      metricRm04StandardAt g (f q)
        (mfderiv I I₀ f q u) (mfderiv I I₀ f q v)
        (mfderiv I I₀ f q v) (mfderiv I I₀ f q u) := by
    have hp := metricRm04Standard_pullbackCross (g.restrictOpen V) Φ (e q)
      (mfderiv I (J.prod 𝓘(ℝ)) e q u) (mfderiv I (J.prod 𝓘(ℝ)) e q v)
      (mfderiv I (J.prod 𝓘(ℝ)) e q v) (mfderiv I (J.prod 𝓘(ℝ)) e q u)
    have hr := metricRm04StandardAt_restrictOpen g V (Φ (e q))
      (mfderiv (J.prod 𝓘(ℝ)) I₀ Φ (e q) (mfderiv I (J.prod 𝓘(ℝ)) e q u))
      (mfderiv (J.prod 𝓘(ℝ)) I₀ Φ (e q) (mfderiv I (J.prod 𝓘(ℝ)) e q v))
      (mfderiv (J.prod 𝓘(ℝ)) I₀ Φ (e q) (mfderiv I (J.prod 𝓘(ℝ)) e q v))
      (mfderiv (J.prod 𝓘(ℝ)) I₀ Φ (e q) (mfderiv I (J.prod 𝓘(ℝ)) e q u))
    simp only [mfderiv_subtype_val_apply] at hr
    have hh := hp.trans hr
    erw [hcomp, hcomp, hpoint] at hh
    exact hh
  obtain ⟨ψ, a, ha, hgraph⟩ :=
    exists_diffeomorph_graph_of_tangent_sectional_lower_bound_in_open_product
      h O G e he hdim hdim2 hη hsmallη
      (fun q m hm => hsmall (fV q) (mem_range_self q) m hm) (by
        intro q u v
        rw [hinner, hinner, hinner, hRm]
        exact hsec q u v)
  exact ⟨ψ, a, ha, hgraph⟩

theorem interior_eq_empty_of_frontier_sectional_lower_bound_in_product_chart
    (f : A → M) (hf : IsSmoothEmbedding I I₀ ∞ f)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hdim2 : 1 < Module.finrank ℝ E)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I₀⟯ V)
    {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) (hfront : frontier K = range f)
    {η c : ℝ} (hη : η ≤ 1 / 4) (hsmallη : 720 * η < c)
    (hsmall : ∀ y : V, y.val ∈ frontier K → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ η)
    (hsec : ∀ (q : A) (u v : TangentSpace I q),
      c * (g.inner (f q) (mfderiv I I₀ f q u) (mfderiv I I₀ f q u) *
        g.inner (f q) (mfderiv I I₀ f q v) (mfderiv I I₀ f q v) -
        (g.inner (f q) (mfderiv I I₀ f q u) (mfderiv I I₀ f q v)) ^ 2) ≤
      metricRm04StandardAt g (f q) (mfderiv I I₀ f q u) (mfderiv I I₀ f q v)
        (mfderiv I I₀ f q v) (mfderiv I I₀ f q u)) : interior K = ∅ := by
  have himage (q : A) : f q ∈ V :=
    hKV (hK.isClosed.frontier_subset (hfront.symm ▸ mem_range_self q))
  obtain ⟨ψ, a, _, hgraph⟩ := exists_diffeomorph_graph_of_tangent_sectional_lower_bound_in_product_chart
    f hf h hdim hdim2 O V Φ himage hη hsmallη
    (fun y hy => hsmall y (hfront.symm ▸ hy)) hsec
  apply DifferentialGeometry.Topology.interior_eq_empty_of_frontier_graph_in_opens_product_chart
    O V Φ.toHomeomorph hK hKV a
  intro y hy
  obtain ⟨q, hq⟩ := hfront ▸ hy
  have hyq : y = ⟨f q, himage q⟩ := Subtype.ext hq.symm
  rw [hyq]
  refine ⟨ψ.symm q, ?_⟩
  change (ψ.symm q, a (ψ.symm q)) = (Φ.symm ⟨f q, himage q⟩).val
  simpa only [ψ.apply_symm_apply] using (hgraph (ψ.symm q)).symm

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/ProductGraphPerturbation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/SectionCurvature.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

theorem NormalizedNeck.metricRm04_chart_horizontal_pos
    (N : NormalizedNeck g δ k) (hδ : δ < 1 / 1000) (hk : 2 ≤ k)
    (x : neckBuffer δ) (hx : x ∈ neckClosedTest δ)
    (u v : TangentSpace (𝓡 2) x.val.1)
    (hu : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.val.1 u u = 1)
    (hv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.val.1 v v = 1)
    (huv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner x.val.1 u v = 0) :
    0 < metricRm04StandardAt g (N.chart x)
      (mfderiv NeckCylinderModel ThreeModel N.chart x (u, 0))
      (mfderiv NeckCylinderModel ThreeModel N.chart x (v, 0))
      (mfderiv NeckCylinderModel ThreeModel N.chart x (v, 0))
      (mfderiv NeckCylinderModel ThreeModel N.chart x (u, 0)) := by
  have hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m N.normalizedMetric
      ((Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)).restrictOpen (neckBuffer δ))
      ((Geometry.Metric.roundCylinderMetric (E := ThreeSpace) (n := 2)).restrictOpen (neckBuffer δ)) x ≤ δ := by
    intro m hm
    rw [← roundCylinderMetric_eq_geometry]
    exact (derivNorm_le_sup (isCompact_neckClosedTest δ) (hm.trans hk) _ _ _ hx).trans N.closeness.le
  have hpos := metricRm04_restricted_roundCylinder_horizontal_pos_of_small_metric_derivatives
    (neckBuffer δ) N.normalizedMetric x hδ hsmall u v hu hv huv
  have hlocal : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ N.chart := fun y =>
    Perelman.KappaSolutions.immersionAt_isLocalDiffeomorphAt_of_finrank_eq
      (by simp [ThreeSpace, Module.finrank_prod]) (N.chart_smooth.isImmersion.isImmersionAt y)
  have heq : N.normalizedMetric = localPullMetric (scaleMetric N.scale N.scale_pos g) N.chart hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, scaleMetric_inner, N.normalized_inner]
  rw [heq] at hpos
  erw [metricRm04StandardAt_localPullMetric, metricRmStandard_scale] at hpos
  exact (mul_pos_iff_of_pos_left N.scale_pos).mp hpos


private def neckCentralSection (hδ : 0 < δ) (y : Sphere 2) : neckBuffer δ :=
  ⟨(y, 0), by have := inv_pos.mpr hδ; constructor <;> linarith⟩

private theorem mfderiv_neckCentralSection (hδ : 0 < δ) (y : Sphere 2)
    (u : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡 2) NeckCylinderModel (neckCentralSection hδ) y u = (u, 0) := by
  have hs : (Subtype.val : neckBuffer δ → NeckCylinder) ∘ neckCentralSection hδ =
      fun z : Sphere 2 => (z, (0 : ℝ)) := rfl
  have hder := DifferentialGeometry.mfderiv_subtypeVal_comp (I := 𝓡 2) (J := NeckCylinderModel)
    (neckCentralSection hδ) y
  change mfderiv (𝓡 2) NeckCylinderModel (Subtype.val ∘ neckCentralSection hδ) y = _ at hder
  rw [hs, mfderiv_prod_left] at hder
  exact congrArg (fun L => L u) hder.symm

theorem NormalizedNeck.exists_metricRm04_centralSphere_pos
    (N : NormalizedNeck g δ k) (hδ : δ < 1 / 1000) (hk : 2 ≤ k)
    (y : Sphere 2) :
    let f : Sphere 2 → M := fun z => N.chart ⟨(z, 0), by
      have := inv_pos.mpr N.delta_pos; constructor <;> linarith⟩
    ∃ u v : TangentSpace (𝓡 2) y,
      0 < metricRm04StandardAt g (f y)
        (mfderiv (𝓡 2) ThreeModel f y u) (mfderiv (𝓡 2) ThreeModel f y v)
        (mfderiv (𝓡 2) ThreeModel f y v) (mfderiv (𝓡 2) ThreeModel f y u) := by
  dsimp only
  let F : Sphere 2 → neckBuffer δ := neckCentralSection N.delta_pos
  let x : neckBuffer δ := F y
  have hx : x ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
    have hp := (inv_pos.mpr N.delta_pos).le
    exact ⟨neg_nonpos.mpr hp, hp⟩
  obtain ⟨basis, hB⟩ := Tensor0SBundle.exists_orthonormal_basis
    (Geometry.roundMetric (E := ThreeSpace) (n := 2)) y
  let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) y)) := ⟨0, by change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)); simp⟩
  let j : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) y)) := ⟨1, by change 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)); simp⟩
  have hu : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner y (basis i) (basis i) = 1 := by
    simpa using hB i i
  have hv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner y (basis j) (basis j) = 1 := by
    simpa using hB j j
  have huv : (Geometry.roundMetric (E := ThreeSpace) (n := 2)).inner y (basis i) (basis j) = 0 := by
    have hij : i ≠ j := by intro hij; have := congrArg Fin.val hij; norm_num [i, j] at this
    simpa only [hij, ite_false] using hB i j
  have hpos := N.metricRm04_chart_horizontal_pos hδ hk x hx (basis i) (basis j) hu hv huv
  have hF : ContMDiff (𝓡 2) NeckCylinderModel ∞ F := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff (neckBuffer δ) F).mp
    exact contMDiff_id.prodMk contMDiff_const
  have hd (u : TangentSpace (𝓡 2) y) :
      mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u =
        mfderiv NeckCylinderModel ThreeModel N.chart x (u, 0) := by
    rw [mfderiv_comp_apply y (N.chart_smooth.contMDiff.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)), mfderiv_neckCentralSection]
    rfl
  refine ⟨basis i, basis j, ?_⟩
  change 0 < metricRm04StandardAt g ((N.chart ∘ F) y)
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis i))
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis j))
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis j))
    (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y (basis i))
  rw [hd, hd]
  exact hpos


theorem NormalizedNeck.metricRm04_chart_lower_bound_of_normalized
    (N : NormalizedNeck g δ k) (x : neckBuffer δ) (c : ℝ)
    (u v : TangentSpace NeckCylinderModel x)
    (hbound : c * (N.normalizedMetric.inner x u u * N.normalizedMetric.inner x v v -
        (N.normalizedMetric.inner x u v) ^ 2) ≤
      metricRm04StandardAt N.normalizedMetric x u v v u) :
    c * N.scale *
      (g.inner (N.chart x) (mfderiv NeckCylinderModel ThreeModel N.chart x u)
          (mfderiv NeckCylinderModel ThreeModel N.chart x u) *
        g.inner (N.chart x) (mfderiv NeckCylinderModel ThreeModel N.chart x v)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v) -
        (g.inner (N.chart x) (mfderiv NeckCylinderModel ThreeModel N.chart x u)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v)) ^ 2) ≤
      metricRm04StandardAt g (N.chart x)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u) := by
  have hlocal : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ N.chart := fun y =>
    Perelman.KappaSolutions.immersionAt_isLocalDiffeomorphAt_of_finrank_eq
      (by simp [ThreeSpace, Module.finrank_prod]) (N.chart_smooth.isImmersion.isImmersionAt y)
  have heq : N.normalizedMetric =
      localPullMetric (scaleMetric N.scale N.scale_pos g) N.chart hlocal := by
    apply SmoothRiemannianMetric.ext_inner
    intro y V W
    rw [localPullMetric_inner, scaleMetric_inner, N.normalized_inner]
  have hRm : metricRm04StandardAt N.normalizedMetric x u v v u =
      N.scale * metricRm04StandardAt g (N.chart x)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x v)
        (mfderiv NeckCylinderModel ThreeModel N.chart x u) := by
    exact (congrArg (fun h => metricRm04StandardAt h x u v v u) heq).trans
      ((metricRm04StandardAt_localPullMetric
        (scaleMetric N.scale N.scale_pos g) N.chart hlocal x u v v u).trans
        (metricRmStandard_scale N.scale N.scale_pos g (N.chart x)
          (mfderiv NeckCylinderModel ThreeModel N.chart x u)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v)
          (mfderiv NeckCylinderModel ThreeModel N.chart x v)
          (mfderiv NeckCylinderModel ThreeModel N.chart x u)))
  rw [hRm, N.normalized_inner, N.normalized_inner, N.normalized_inner] at hbound
  apply (mul_le_mul_iff_right₀ N.scale_pos).mp
  convert hbound using 1
  first | rfl | ring

theorem NormalizedNeck.metricRm04_centralSphere_lower_bound_of_normalized
    (N : NormalizedNeck g δ k) (c : ℝ) (y : Sphere 2)
    (u v : TangentSpace (𝓡 2) y)
    (hbound : ∀ (x : neckBuffer δ), x ∈ neckClosedTest δ →
      ∀ (a b : TangentSpace (𝓡 2) x.val.1),
      c * (N.normalizedMetric.inner x (a, 0) (a, 0) *
          N.normalizedMetric.inner x (b, 0) (b, 0) -
          (N.normalizedMetric.inner x (a, 0) (b, 0)) ^ 2) ≤
        metricRm04StandardAt N.normalizedMetric x (a, 0) (b, 0) (b, 0) (a, 0)) :
    let f : Sphere 2 → M := fun z => N.chart ⟨(z, 0), by
      have := inv_pos.mpr N.delta_pos; constructor <;> linarith⟩
    c * N.scale *
      (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y u) *
        g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y v)
          (mfderiv (𝓡 2) ThreeModel f y v) -
        (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y v)) ^ 2) ≤
      metricRm04StandardAt g (f y)
        (mfderiv (𝓡 2) ThreeModel f y u) (mfderiv (𝓡 2) ThreeModel f y v)
        (mfderiv (𝓡 2) ThreeModel f y v) (mfderiv (𝓡 2) ThreeModel f y u) := by
  dsimp only
  let F : Sphere 2 → neckBuffer δ := neckCentralSection N.delta_pos
  let x : neckBuffer δ := F y
  have hx : x ∈ neckClosedTest δ := by
    change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
    have hp := (inv_pos.mpr N.delta_pos).le
    exact ⟨neg_nonpos.mpr hp, hp⟩
  have hF : ContMDiff (𝓡 2) NeckCylinderModel ∞ F := by
    apply (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff (neckBuffer δ) F).mp
    exact contMDiff_id.prodMk contMDiff_const
  have hd (a : TangentSpace (𝓡 2) y) :
      mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y a =
        mfderiv NeckCylinderModel ThreeModel N.chart x (a, 0) := by
    rw [mfderiv_comp_apply y (N.chart_smooth.contMDiff.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)), mfderiv_neckCentralSection]
    rfl
  change c * N.scale *
      (g.inner ((N.chart ∘ F) y) (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
          (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u) *
        g.inner ((N.chart ∘ F) y) (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)
          (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v) -
        (g.inner ((N.chart ∘ F) y) (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
          (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)) ^ 2) ≤
      metricRm04StandardAt g ((N.chart ∘ F) y)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y v)
        (mfderiv (𝓡 2) ThreeModel (N.chart ∘ F) y u)
  rw [hd, hd]
  exact N.metricRm04_chart_lower_bound_of_normalized x c (u, 0) (v, 0) (hbound x hx u v)

theorem NormalizedNeck.metricRm04_centralSphere_lower_bound
    (N : NormalizedNeck g δ k) (hδ : δ ≤ 1 / 1000) (hk : 2 ≤ k)
    (y : Sphere 2) (u v : TangentSpace (𝓡 2) y) :
    let f : Sphere 2 → M := fun z => N.chart ⟨(z, 0), by
      have := inv_pos.mpr N.delta_pos; constructor <;> linarith⟩
    (N.scale / 16) *
      (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y u) *
        g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y v)
          (mfderiv (𝓡 2) ThreeModel f y v) -
        (g.inner (f y) (mfderiv (𝓡 2) ThreeModel f y u)
          (mfderiv (𝓡 2) ThreeModel f y v)) ^ 2) ≤
      metricRm04StandardAt g (f y)
        (mfderiv (𝓡 2) ThreeModel f y u) (mfderiv (𝓡 2) ThreeModel f y v)
        (mfderiv (𝓡 2) ThreeModel f y v) (mfderiv (𝓡 2) ThreeModel f y u) := by
  have hbound : ∀ (x : neckBuffer δ), x ∈ neckClosedTest δ →
      ∀ (a b : TangentSpace (𝓡 2) x.val.1),
      (1 / 16 : ℝ) * (N.normalizedMetric.inner x (a, 0) (a, 0) *
          N.normalizedMetric.inner x (b, 0) (b, 0) -
          (N.normalizedMetric.inner x (a, 0) (b, 0)) ^ 2) ≤
        metricRm04StandardAt N.normalizedMetric x (a, 0) (b, 0) (b, 0) (a, 0) := by
    intro x hx a b
    apply metricRm04_restricted_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
      (neckBuffer δ) N.normalizedMetric x hδ _ a b
    intro m hm
    rw [← roundCylinderMetric_eq_geometry]
    exact (derivNorm_le_sup (isCompact_neckClosedTest δ) (hm.trans hk) _ _ _ hx).trans N.closeness.le
  have h := N.metricRm04_centralSphere_lower_bound_of_normalized (1 / 16) y u v hbound
  have heq : (1 / 16 : ℝ) * N.scale = N.scale / 16 := by ring
  simpa only [heq] using h

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}

private theorem metricRm04_cylindricalChart_eq
    (nk : SpatialNeck g eps p) (x : nk.cylindricalChart.domain)
    (u v w z : TangentSpace IC x) :
    metricRm04StandardAt
        (Diffeomorph.pullbackMetricCross
          (scaleMetric nk.cylindricalChart.scale nk.cylindricalChart.scale_pos
            (g.restrictOpen nk.cylindricalChart.target)) nk.cylindricalChart.chart) x u v w z =
      metricScalarAt g p * metricRm04StandardAt g (nk.map x.val)
        (mfderiv IC I3 nk.map x.val u) (mfderiv IC I3 nk.map x.val v)
        (mfderiv IC I3 nk.map x.val w) (mfderiv IC I3 nk.map x.val z) := by
  let C := nk.cylindricalChart
  have h₁ := metricRm04Standard_pullbackCross
    (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart x u v w z
  have h₂ := metricRmStandard_scale C.scale C.scale_pos (g.restrictOpen C.target) (C.chart x)
    (mfderiv IC I3 C.chart x u) (mfderiv IC I3 C.chart x v)
    (mfderiv IC I3 C.chart x w) (mfderiv IC I3 C.chart x z)
  have h₃ := metricRm04StandardAt_restrictOpen g C.target (C.chart x)
    (mfderiv IC I3 C.chart x u) (mfderiv IC I3 C.chart x v)
    (mfderiv IC I3 C.chart x w) (mfderiv IC I3 C.chart x z)
  simp only [mfderiv_subtype_val_apply] at h₃
  have hd (a : TangentSpace IC x) :
      mfderiv IC I3 C.chart x a = mfderiv IC I3 nk.map x.val a :=
    PartialDiffeomorph.mfderiv_toOpensDiffeo nk.map nk.domain x a
  have h := h₁.trans (h₂.trans (congrArg (C.scale * ·) h₃))
  rw [hd, hd, hd, hd] at h
  exact h

private theorem metricRm04_map_horizontal_lower_bound
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000)
    (x : nk.cylindricalChart.domain) (u v : TangentSpace I2 x.val.1) :
    metricScalarAt g p / 16 *
      (g.inner (nk.map x.val) (mfderiv IC I3 nk.map x.val (u, 0))
          (mfderiv IC I3 nk.map x.val (u, 0)) *
        g.inner (nk.map x.val) (mfderiv IC I3 nk.map x.val (v, 0))
          (mfderiv IC I3 nk.map x.val (v, 0)) -
        (g.inner (nk.map x.val) (mfderiv IC I3 nk.map x.val (u, 0))
          (mfderiv IC I3 nk.map x.val (v, 0))) ^ 2) ≤
      metricRm04StandardAt g (nk.map x.val)
        (mfderiv IC I3 nk.map x.val (u, 0)) (mfderiv IC I3 nk.map x.val (v, 0))
        (mfderiv IC I3 nk.map x.val (v, 0)) (mfderiv IC I3 nk.map x.val (u, 0)) := by
  change EuclideanSpace ℝ (Fin 2) at u v
  let C := nk.cylindricalChart
  let G := Diffeomorph.pullbackMetricCross
    (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  have hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m G
      ((Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain)
      ((Geometry.Metric.roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain) x ≤ eps :=
    nk.cylindricalChart_metricCloseOn x (Set.mem_univ x)
  have hbound := metricRm04_restricted_roundCylinder_horizontal_lower_bound_of_small_metric_derivatives
    C.domain G x heps hsmall u v
  have hd (a : TangentSpace IC x) :
      mfderiv IC I3 C.chart x a = mfderiv IC I3 nk.map x.val a :=
    PartialDiffeomorph.mfderiv_toOpensDiffeo nk.map nk.domain x a
  have hinner (a b : TangentSpace IC x) :
      G.inner x a b = metricScalarAt g p * g.inner (nk.map x.val)
        (mfderiv IC I3 nk.map x.val a) (mfderiv IC I3 nk.map x.val b) := by
    rw [Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner, hd, hd]
    rfl
  have hRm : metricRm04StandardAt G x (u, 0) (v, 0) (v, 0) (u, 0) =
      metricScalarAt g p * metricRm04StandardAt g (nk.map x.val)
        (mfderiv IC I3 nk.map x.val (u, 0)) (mfderiv IC I3 nk.map x.val (v, 0))
        (mfderiv IC I3 nk.map x.val (v, 0)) (mfderiv IC I3 nk.map x.val (u, 0)) := by
    exact metricRm04_cylindricalChart_eq nk x (u, 0) (v, 0) (v, 0) (u, 0)
  erw [hRm, hinner, hinner, hinner] at hbound
  apply (mul_le_mul_iff_right₀ nk.Q_pos).mp
  convert hbound using 1
  first | rfl | ring

theorem SpatialNeck.metricRm04_section_lower_bound
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Set.Ioo (-eps⁻¹) eps⁻¹)
    (q : Sphere 2) (u v : TangentSpace I2 q) :
    let f : Sphere 2 → M := fun z => nk.map (z, s)
    metricScalarAt g p / 16 *
      (g.inner (f q) (mfderiv I2 I3 f q u) (mfderiv I2 I3 f q u) *
        g.inner (f q) (mfderiv I2 I3 f q v) (mfderiv I2 I3 f q v) -
        (g.inner (f q) (mfderiv I2 I3 f q u) (mfderiv I2 I3 f q v)) ^ 2) ≤
      metricRm04StandardAt g (f q)
        (mfderiv I2 I3 f q u) (mfderiv I2 I3 f q v)
        (mfderiv I2 I3 f q v) (mfderiv I2 I3 f q u) := by
  dsimp only
  change EuclideanSpace ℝ (Fin 2) at u v
  let x : nk.cylindricalChart.domain := ⟨(q, s), Set.mem_univ q, hs⟩
  have hsource : (q, s) ∈ nk.map.source := nk.domain ⟨Set.mem_univ q, hs⟩
  have hd (a : TangentSpace I2 q) :
      mfderiv I2 I3 (fun z : Sphere 2 => nk.map (z, s)) q a =
        mfderiv IC I3 nk.map (q, s) (a, 0) := by
    change EuclideanSpace ℝ (Fin 2) at a
    have hinc : ContMDiff I2 IC ∞ (fun z : Sphere 2 => (z, s)) :=
      contMDiff_id.prodMk contMDiff_const
    change mfderiv I2 I3 (nk.map ∘ fun z : Sphere 2 => (z, s)) q a = _
    erw [mfderiv_comp_apply q (nk.map.mdifferentiableAt (by decide) hsource)
      (hinc.mdifferentiableAt (by decide)), mfderiv_prod_left]
    rfl
  erw [hd, hd]
  exact metricRm04_map_horizontal_lower_bound nk heps x u v

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/SectionCurvature.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/ProductCapExclusion.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance : ConnectedSpace (Sphere 2) :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I3 M} {eps : ℝ} {p : M}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

theorem SpatialNeck.exists_diffeomorph_graph_in_product_chart
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I3⟯ V)
    (himage : ∀ q : Sphere 2, nk.map (q, s) ∈ V)
    {η : ℝ} (hη : η ≤ 1 / 4) (hsmallη : 720 * η < metricScalarAt g p / 16)
    (hsmall : ∀ y : V, y.val ∈ range (fun q : Sphere 2 => nk.map (q, s)) → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ η) :
    ∃ (ψ : N ≃ₘ⟮J, I2⟯ Sphere 2) (a : N → ℝ), ContMDiff J 𝓘(ℝ) ∞ a ∧
      ∀ z : N, (Φ.symm ⟨nk.map (ψ z, s), himage (ψ z)⟩).val = (z, a z) := by
  exact exists_diffeomorph_graph_of_tangent_sectional_lower_bound_in_product_chart
    (fun q : Sphere 2 => nk.map (q, s)) (nk.isSmoothEmbedding_level (abs_lt.mpr hs))
    h (by simpa using hdim.symm) (by simp) O V Φ himage hη hsmallη hsmall
    (fun q u v => nk.metricRm04_section_lower_bound heps hs q u v)

theorem SpatialNeck.interior_eq_empty_of_frontier_in_product_chart
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I3⟯ V)
    {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V)
    (hfront : frontier K = range (fun q : Sphere 2 => nk.map (q, s)))
    {η : ℝ} (hη : η ≤ 1 / 4) (hsmallη : 720 * η < metricScalarAt g p / 16)
    (hsmall : ∀ y : V, y.val ∈ frontier K → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross (g.restrictOpen V) Φ)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ η) :
    interior K = ∅ := by
  exact interior_eq_empty_of_frontier_sectional_lower_bound_in_product_chart
    (fun q : Sphere 2 => nk.map (q, s)) (nk.isSmoothEmbedding_level (abs_lt.mpr hs))
    h (by simpa using hdim.symm) (by simp) O V Φ hK hKV hfront hη hsmallη hsmall
    (fun q u v => nk.metricRm04_section_lower_bound heps hs q u v)

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open Filter
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold I3 ∞ (M i)] [∀ i, T2Space (M i)]
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

theorem eventually_interior_eq_empty_of_frontier_necks_of_product_convergence
    (g : ∀ i, SmoothRiemannianMetric I3 (M i)) (eps : ℕ → ℝ) (p : ∀ i, M i)
    (nk : ∀ i, SpatialNeck (g i) (eps i) (p i))
    (heps : ∀ᶠ i in atTop, eps i ≤ 1 / 1000)
    (s : ℕ → ℝ) (hs : ∀ i, s i ∈ Ioo (-(eps i)⁻¹) (eps i)⁻¹)
    (h : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : ∀ i, TopologicalSpace.Opens (M i))
    (Φ : ∀ i, O ≃ₘ⟮J.prod 𝓘(ℝ), I3⟯ V i)
    (K : ∀ i, Set (M i)) (hK : ∀ i, IsCompact (K i)) (hKV : ∀ i, K i ⊆ V i)
    (hfront : ∀ i, frontier (K i) = range (fun q : Sphere 2 => (nk i).map (q, s i)))
    (A : Set O) (hA : IsCompact A)
    (hfrontA : ∀ᶠ i in atTop, ∀ y : V i, y.val ∈ frontier (K i) → (Φ i).symm y ∈ A)
    (hconv : MetricCPConvergenceOn A 2
      (fun i => Diffeomorph.pullbackMetricCross ((g i).restrictOpen (V i)) (Φ i))
      ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O)
      ((h.prod (euclideanMetric (E := ℝ))).restrictOpen O))
    {q : ℝ} (hq : 0 < q)
    (hscalar : ∀ᶠ i in atTop, q ≤ metricScalarAt (g i) (p i)) :
    ∀ᶠ i in atTop, interior (K i) = ∅ := by
  let η : ℝ := min (1 / 8) (q / 23040)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηquarter : η ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  have hηq : 720 * η < q / 16 := by
    have hm : η ≤ q / 23040 := min_le_right _ _
    linarith
  obtain ⟨j, hj⟩ := hconv η hη
  filter_upwards [heps, hfrontA, hscalar, eventually_ge_atTop j] with i hei hAi hqi hji
  apply (nk i).interior_eq_empty_of_frontier_in_product_chart hei (hs i) h hdim O (V i) (Φ i)
    (hK i) (hKV i) (hfront i) hηquarter
    (hηq.trans_le (div_le_div_of_nonneg_right hqi (by norm_num)))
  intro y hy m hm
  exact ((derivNorm_le_sup hA hm _ _ _ (hAi y hy)).trans_lt (hj i hji)).le

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn


open DifferentialGeometry
open scoped ENNReal
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold I3 ∞ M] [T2Space M]

omit [T2Space M] in
private theorem scale_metric_ratio (g : SmoothRiemannianMetric I3 M)
    {q Q : ℝ} (hq : 0 < q) (hQ : 0 < Q) :
    scaleMetric (Q / q) (div_pos hQ hq) (DifferentialGeometry.scaleMetric q hq g) = scaleMetric Q hQ g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner]
  field_simp

omit [T2Space M] in
private theorem cap_subset_ball_at_mem_of_scale_ratio
    (g : SmoothRiemannianMetric I3 M) {q Q A R : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hA : 0 < A) (hR : 0 < R)
    (hratio : Q / q ≤ A) {K : Set M} {x z : M} (hx : x ∈ K)
    (hball : K ⊆ riemannianBallOf (DifferentialGeometry.scaleMetric q hq g) z R) :
    K ⊆ riemannianBallOf (DifferentialGeometry.scaleMetric Q hQ g) x (2 * Real.sqrt A * R) := by
  have hqratio : 0 < Q / q := div_pos hQ hq
  intro y hy
  have hd : riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) x y < ENNReal.ofReal (2*R) := by
    have hxR := hball hx
    have hyR := hball hy
    change riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) z x < ENNReal.ofReal R at hxR
    change riemannianEDistOf (DifferentialGeometry.scaleMetric q hq g) z y < ENNReal.ofReal R at hyR
    have ht := (riemannianEDistOf_triangle (DifferentialGeometry.scaleMetric q hq g) x z y).trans_lt
      (ENNReal.add_lt_add (by rwa [riemannianEDistOf_comm] at hxR) hyR)
    rw [← ENNReal.ofReal_add hR.le hR.le] at ht
    convert ht using 1; congr 1; ring
  change riemannianEDistOf (DifferentialGeometry.scaleMetric Q hQ g) x y < ENNReal.ofReal (2 * Real.sqrt A * R)
  rw [← scale_metric_ratio g hq hQ,edistOf_scale]
  have hs : ENNReal.ofReal (Real.sqrt (Q / q)) ≤ ENNReal.ofReal (Real.sqrt A) :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hratio)
  have hprod := ENNReal.mul_lt_mul_right
    (ENNReal.ofReal_ne_zero_iff.mpr (Real.sqrt_pos.mpr hA)) ENNReal.ofReal_ne_top hd
  have hb := (mul_le_mul' hs le_rfl).trans_lt hprod
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg A)] at hb
  convert hb using 1; congr 1; ring

theorem SpatialNeck.not_mem_interior_of_frontier_in_scaled_product_chart
    (g : SmoothRiemannianMetric I3 M) {q Q A b R eps : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hb : 0 ≤ b)
    (hratio : Q / q ≤ A) {p x z : M}
    (nk : SpatialNeck (DifferentialGeometry.scaleMetric q hq g) eps p) (heps : eps ≤ 1 / 1000)
    {s : ℝ} (hs : s ∈ Ioo (-eps⁻¹) eps⁻¹)
    {K : Set M} (hK : IsCompact K)
    (hfront : frontier K = range (fun u : Sphere 2 => nk.map (u,s)))
    (hscalar : b ≤ metricScalarAt (DifferentialGeometry.scaleMetric q hq g) p)
    (hball : K ⊆ riemannianBallOf (DifferentialGeometry.scaleMetric q hq g) z R)
    {F H' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]
    (hprod : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens M)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), I3⟯ V)
    (hcapture : riemannianBallOf (DifferentialGeometry.scaleMetric Q hQ g) x (2 * Real.sqrt A * R) ⊆ V)
    {δ : ℝ} (hδ : δ ≤ 1/4) (hδsmall : 720*δ < (b/A)/16)
    (hproduct : ∀ y : V, y.val ∈ frontier K → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross ((DifferentialGeometry.scaleMetric Q hQ g).restrictOpen V) Φ)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ δ) :
    x ∉ interior K := by
  intro hx
  have hc : 0 < Q / q := div_pos hQ hq
  have hA : 0 < A := hc.trans_le hratio
  have hR : 0 < R := by
    have hd := hball (interior_subset hx)
    exact ENNReal.ofReal_pos.mp (bot_le.trans_lt hd)
  let nk' := nk.scaleMetric (Q / q) hc
  have heq := scale_metric_ratio g hq hQ
  have hscaled : b/A ≤ metricScalarAt (DifferentialGeometry.scaleMetric Q hQ g) p := by
    rw [← heq,metricScalarAt_scaleMetric]
    rw [← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left hb hc hratio).trans
      (div_le_div_of_nonneg_right hscalar hc.le)
  have hKV := (cap_subset_ball_at_mem_of_scale_ratio g hq hQ hA hR hratio
    (interior_subset hx) hball).trans hcapture
  have hfront' : frontier K = range (fun u : Sphere 2 => nk'.map (u,s)) := hfront
  have hmetricClose : ∀ y : V, y.val ∈ frontier K → ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (Diffeomorph.pullbackMetricCross
        ((DifferentialGeometry.scaleMetric (Q / q) hc (DifferentialGeometry.scaleMetric q hq g)).restrictOpen V) Φ)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm y) ≤ δ := by
    rw [heq]
    exact hproduct
  have hsmall : 720*δ < metricScalarAt (DifferentialGeometry.scaleMetric (Q / q) hc (DifferentialGeometry.scaleMetric q hq g)) p / 16 := by
    rw [heq]
    exact hδsmall.trans_le (div_le_div_of_nonneg_right hscaled (by norm_num))
  have hempty := nk'.interior_eq_empty_of_frontier_in_product_chart heps hs hprod hdim
    O V Φ hK hKV hfront' hδ hsmall hmetricClose
  simp only [hempty,mem_empty_iff_false] at hx

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/ProductCapExclusion.lean ======
