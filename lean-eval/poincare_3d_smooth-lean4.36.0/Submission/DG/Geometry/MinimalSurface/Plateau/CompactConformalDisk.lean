-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/MinimalSurface/Plateau/TraceAnnulus.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/ExactAttainment.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/PositiveTrace.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/SelectedConformalDisk.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/MetricCompleteness.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/CompactHomogeneousRegularity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/OpenTargetExtension.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/ComponentDisk.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundarySmoothness.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/CompactConformalDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.MinimalSurface.Plateau.WeakJordanDensity
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalDisk
import Submission.DG.Geometry.Measure.Area.LeastArea
import Submission.DG.Topology.LoopSpace.RegularDerivativeBounds
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothDensity
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDiskExtension
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothTraceLift
import Submission.DG.Geometry.Measure.Area.Reparametrization
import Submission.DG.Geometry.MinimalSurface.Plateau.BoundaryRegularity
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.ChartFilling
import Submission.DG.Topology.Connected.FiniteEDistance
import Submission.DG.Geometry.Metric.UniformCharts
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Topology.Manifold.OpenTarget
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.NoncompactLimit
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality
import Submission.DG.Topology.LoopSpace.ManifoldComponent
import Submission.DG.Geometry.HarmonicMap.DiskBoundaryRegularity
import Submission.DG.Geometry.MinimalSurface.Plateau.Conformality
import Submission.DG.Topology.LoopSpace.WeaklyMonotone
import Submission.DG.Analysis.Calculus.Periodic.Derivative
import Submission.DG.Geometry.MinimalSurface.Plateau.Existence.Compact
import Submission.DG.Geometry.Measure.Area.SpanningComponent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/TraceAnnulus.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M]

theorem exists_spanning_disk_competitor_area_eq_of_smooth_positive_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    {σ : C(loopCircle, loopCircle)} (hσ : IsSmoothPositiveCircleMap σ)
    {u : C(closedDisk, M)} (htrace : diskTrace u = γ.comp σ)
    (hLip : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  obtain ⟨ψ, hψ, _, _, hl, δ, hδ, Lδ, hδlip⟩ := hσ.exists_lipschitz_displacement
  let : Nonempty M := ⟨γ 0⟩
  obtain ⟨Lγ, hLγ⟩ := regularLoop_riemannian_lipschitz g
    (⟨γ, hγ.of_le (by simp)⟩ : regularLoop E M)
  obtain ⟨K, hK⟩ := tracePhaseAnnulus_lipschitzOn_strip g hLγ hδlip
  exact exists_spanningDiskCompetitor_of_tracePhase_lipschitz g hψ hl hδ hγ htrace hLip ⟨K, hK⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/TraceAnnulus.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/ExactAttainment.lean ======
section








noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [CompactSpace M]



theorem IsConformalMinimizingDisk.area_eq_leastSpanningArea
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : lipschitzContractibleLoop g}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ.val.val (t : loopCircle)))
    {u : C(closedDisk, M)} {σ : C(loopCircle, loopCircle)} {U : ℂ → M}
    (h : IsConformalMinimizingDisk g γ.val.val u σ U) :
    riemannianDiskArea g u = leastSpanningArea g γ := by
  obtain ⟨v, hv, harea⟩ :=
    exists_spanning_disk_competitor_area_eq_of_smooth_positive_trace
      g hγ h.positiveTrace h.trace
    (h.extension.lipschitz g)
  apply le_antisymm
  · apply le_csInf (show (spanningDiskAreas g γ).Nonempty from ⟨_, v, hv, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨wj, hwj, ht⟩ := exists_smooth_spanning_disks_tendsto_area g hγ hw
    exact ge_of_tendsto ht (Eventually.of_forall fun j =>
      h.minimizesSmooth (wj j) (hwj j).1 (hwj j).2)
  · exact harea ▸ leastSpanningArea_le_competitor g γ hv

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/ExactAttainment.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/PositiveTrace.lean ======
section









noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]




omit [T3Space M] in
theorem IsMorreyDisk.exists_conformal_minimizing_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 3) {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hboundary : ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U) :
    ∃ (v : C(closedDisk, M)) (σ : C(loopCircle, loopCircle)) (U : ℂ → M),
      (v = u ∨ v = u.comp ⟨diskReflection, diskReflection.continuous⟩) ∧
      riemannianDiskArea g v = riemannianDiskArea g u ∧
      IsConformalMinimizingDisk g γ v σ U := by
  let _ := hd
  obtain ⟨U₀, hU₀⟩ := hboundary
  have hb : ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U := ⟨U₀, hU₀⟩
  obtain ⟨σ, ψ, hψ, hlift, htrace, hsign⟩ :=
    hu.trace.exists_smooth_signed_lift hγ hU₀.smoothUpToBoundary
  rcases hsign with ⟨hmono, hper⟩ | ⟨hanti, hper⟩
  · exact exists_conformal_minimizing_disk_of_smooth_positive_trace g hu hb σ
      ⟨ψ, hψ, hmono, hper, hlift⟩ (Or.inl htrace)
  · refine exists_conformal_minimizing_disk_of_smooth_positive_trace g hu hb
      (σ.comp ⟨fun θ => -θ, continuous_neg⟩) ?_ (Or.inr ?_)
    · refine ⟨fun t => ψ (-t), hψ.comp contDiff_neg, ?_, ?_, ?_⟩
      · exact hanti.comp (fun a b h => neg_le_neg h)
      · intro t
        simp only []
        have h := hper (-(t + 1))
        have h' : -(t + 1) + 1 = -t := by ring
        rw [h'] at h
        linarith
      · intro t
        exact (hlift (-t)).trans (congrArg σ (AddCircle.coe_neg (1 : ℝ) (x := t)))
    · ext θ
      simp only [diskTrace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [diskReflection_diskBoundary]
      exact congrArg (fun η : freeLoop M => η (-θ)) htrace

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/PositiveTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/SelectedConformalDisk.lean ======
section








noncomputable section

open Bundle Manifold DifferentialGeometry ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]




theorem selectedMorreyDisk_conformal_output (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 3) (hcomplete : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    ∃ (v : C(closedDisk, M)) (σ : C(loopCircle, loopCircle)) (U : ℂ → M),
      (v = selectedMorreyDisk g hcomplete hregular γ hγ hfinite ∨
        v = (selectedMorreyDisk g hcomplete hregular γ hγ hfinite).comp
          ⟨diskReflection, diskReflection.continuous⟩) ∧
      riemannianDiskArea g v =
        riemannianDiskArea g (selectedMorreyDisk g hcomplete hregular γ hγ hfinite) ∧
      IsConformalMinimizingDisk g γ v σ U := by
  have hu := selectedMorreyDisk_isMorrey g hcomplete hregular γ hγ hfinite
  exact hu.exists_conformal_minimizing_disk g hd hγ
    (hu.exists_smooth_extension g hd hγ)



theorem selectedMorreyDisk_area_eq_leastSpanningArea [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 3) (hcomplete : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : lipschitzContractibleLoop g) (hγ : IsSmoothEmbeddedLoop (E := E) γ.val.val)
    (hfinite : (spanningDiskCompetitors g γ.val.val).Nonempty) :
    riemannianDiskArea g
      (selectedMorreyDisk g hcomplete hregular γ.val.val hγ hfinite) =
      leastSpanningArea g γ := by
  obtain ⟨v, σ, U, _, heq, hv⟩ := selectedMorreyDisk_conformal_output g hd hcomplete hregular
    γ.val.val hγ hfinite
  exact heq.symm.trans (hv.area_eq_leastSpanningArea hγ.smooth)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/SelectedConformalDisk.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/MetricCompleteness.lean ======
section




noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianMetricComplete_of_compact [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : RiemannianMetricComplete g := by
  unfold RiemannianMetricComplete
  infer_instance

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_ne_top_of_preconnected [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x y : M) : riemannianEDistOf g x y ≠ ⊤ := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  exact DifferentialGeometry.Analysis.edist_ne_top_of_preconnected x y

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/MetricCompleteness.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/CompactHomogeneousRegularity.lean ======
section









open Set Bundle Manifold DifferentialGeometry
open scoped ContDiff Bundle Manifold

namespace DifferentialGeometry.Geometry

private theorem closedCube_subset_closedBall :
    plateauClosedCube ⊆ Metric.closedBall (0 : plateauCoordinateSpace) 2 := by
  intro y hy
  rw [EuclideanSpace.closedBall_zero_eq 2 (by norm_num)]
  change ∑ i : Fin 3, y i ^ 2 ≤ (2 : ℝ) ^ 2
  have hs : ∑ i : Fin 3, y i ^ 2 ≤ ∑ _ : Fin 3, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := abs_le.mp (hy i)
    nlinarith
  norm_num at hs ⊢
  linarith




theorem homogeneouslyRegularMetric_of_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 3) : HomogeneouslyRegularMetric g := by
  classical
  by_cases hM : Nonempty M
  · let := hM
    let e : plateauCoordinateSpace ≃L[ℝ] E :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hd, plateauCoordinateSpace])
    obtain ⟨m, A, hm, hmA, ψ, hψ, hC⟩ := exists_uniform_metric_charts g e 2
      (fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ))
    have hball : plateauOpenCube ⊆ Metric.closedBall (0 : plateauCoordinateSpace) 2 :=
      fun y hy => closedCube_subset_closedBall (fun i => (hy i).le)
    refine ⟨m, A, hm, hmA, ψ, ?_, ?_⟩
    · intro p
      exact ⟨closedCube_subset_closedBall.trans (hψ p).1, (hψ p).2.1,
        (hψ p).2.2.1, (hψ p).2.2.2.1, fun y hy => (hψ p).2.2.2.2 y (hball hy)⟩
    · intro k
      obtain ⟨C, hC0, hC⟩ := hC k
      exact ⟨C, hC0, fun p i j y hy => hC p i j y (hball hy)⟩
  · let : IsEmpty M := not_nonempty_iff.mp hM
    refine ⟨1, 1, zero_lt_one, le_rfl, (fun p => isEmptyElim p), ?_, ?_⟩
    · exact fun p => isEmptyElim p
    · exact fun _ => ⟨0, le_rfl, fun p => isEmptyElim p⟩

end DifferentialGeometry.Geometry
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/CompactHomogeneousRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/OpenTargetExtension.lean ======
section









noncomputable section

open Bundle Manifold DifferentialGeometry Set Filter ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]




theorem SmoothDiskExtension.exists_open_corestriction
    (N : TopologicalSpace.Opens M) {u : C(closedDisk, N)} {U : ℂ → M}
    (h : SmoothDiskExtension (E := E)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(N, M)).comp u) U) :
    ∃ V : ℂ → N, SmoothDiskExtension (E := E) u V ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (Subtype.val ∘ V) =ᶠ[𝓝 z] U := by
  classical
  obtain ⟨hval, S, hS, hDS, hU⟩ := h
  let V : ℂ → N := fun z => if hz : U z ∈ N then ⟨U z, hz⟩ else u (diskBoundary 0)
  let T := S ∩ U ⁻¹' (N : Set M)
  have hT : IsOpen T := hU.continuousOn.isOpen_inter_preimage hS N.isOpen
  have hDT : Metric.closedBall (0 : ℂ) 1 ⊆ T := by
    intro z hz
    refine ⟨hDS hz, ?_⟩
    change U z ∈ N
    rw [hval ⟨z, hz⟩]
    exact (u ⟨z, hz⟩).property
  have heq : EqOn (Subtype.val ∘ V) U T := by
    intro z hz
    dsimp only [Function.comp_apply, V]
    rw [dite_eq_left (show U z ∈ N from hz.2)]
  refine ⟨V, ⟨?_, T, hT, hDT, ?_⟩, ?_⟩
  · intro z
    apply Subtype.ext
    exact (heq (hDT z.property)).trans (hval z)
  · intro z hz
    apply (contMDiffWithinAt_subtypeVal_comp_iff N V T z).mp
    exact ((hU.mono inter_subset_left) z hz).congr heq (heq hz)
  · intro z hz
    exact Filter.eventuallyEq_of_mem (hT.mem_nhds (hDT hz)) heq

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/OpenTargetExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/ComponentDisk.lean ======
section










noncomputable section

open Bundle Manifold DifferentialGeometry Set Filter ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem isSmoothEmbeddedLoop_open_inclusion_iff (N : TopologicalSpace.Opens M)
    (γ : freeLoop N) :
    IsSmoothEmbeddedLoop (E := E)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(N, M)).comp γ) ↔
      IsSmoothEmbeddedLoop (E := E) γ := by
  have hs := contMDiff_subtypeVal_comp_iff (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))
    (n := ∞) N (fun t : ℝ => γ (t : loopCircle))
  have he := Topology.IsEmbedding.of_comp_iff (f := γ)
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (Subtype.val : N → M))
  have hd (t : ℝ) := DifferentialGeometry.Topology.mfderiv_subtypeVal_comp
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)) N (fun s : ℝ => γ (s : loopCircle)) t
  constructor
  · intro h
    refine ⟨hs.mp h.smooth, he.mp h.embedding, fun t => ?_⟩
    have ht := h.immersed t
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (Subtype.val ∘ (fun s : ℝ => γ (s : loopCircle))) t 1 ≠ 0 at ht
    rw [hd t] at ht
    exact ht
  · intro h
    refine ⟨hs.mpr h.smooth, he.mpr h.embedding, fun t => ?_⟩
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (Subtype.val ∘ (fun s : ℝ => γ (s : loopCircle))) t 1 ≠ 0
    rw [hd t]
    exact h.immersed t



theorem SmoothDiskExtension.exists_open_corestriction_differential
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (N : TopologicalSpace.Opens M) [T2Space N]
    {u : C(closedDisk, N)} {U : ℂ → M}
    (h : SmoothDiskExtension (E := E)
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(N, M)).comp u) U) :
    ∃ V : ℂ → N, SmoothDiskExtension (E := E) u V ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (Subtype.val ∘ V) =ᶠ[𝓝 z] U) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        DiskMapConformalAt (g.restrictOpen N) V z ↔ DiskMapConformalAt g U z) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        (diskMapTension (g.restrictOpen N) V z : E) = diskMapTension g U z := by
  obtain ⟨V, hV, heq⟩ := h.exists_open_corestriction N
  refine ⟨V, hV, heq, ?_, ?_⟩
  · intro z hz
    exact (diskMapConformalAt_restrictOpen g N V z).trans
      (diskMapConformalAt_congr_of_eventuallyEq g (heq z hz))
  · intro z hz
    obtain ⟨S, hS, hDS, hs⟩ := hV.2
    have hc := ((hs z (hDS hz)).contMDiffAt (hS.mem_nhds (hDS hz))).continuousAt
    exact (diskMapTension_restrictOpen g N V z hc).trans
      (diskMapTension_congr_of_eventuallyEq g (heq z hz))

variable [T2Space M]




theorem IsConformalMinimizingDisk.corestrict_component
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    {u : C(closedDisk, M)} {σ : C(loopCircle, loopCircle)} {U : ℂ → M}
    (h : IsConformalMinimizingDisk g γ u σ U) :
    ∃ V : ℂ → loopComponentOpen E γ,
      IsConformalMinimizingDisk (g.restrictOpen (loopComponentOpen E γ))
        (loopInComponent γ) (diskInLoopComponent γ σ u h.trace) σ V ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (Subtype.val ∘ V) =ᶠ[𝓝 z] U := by
  let N := loopComponentOpen E γ
  let uN : C(closedDisk, N) := diskInLoopComponent γ σ u h.trace
  let ι : C(N, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hιu : ι.comp uN = u := by ext z; rfl
  have hext : SmoothDiskExtension (E := E) (ι.comp uN) U := hιu.symm ▸ h.extension
  obtain ⟨V, hV, heq, hconf, htension⟩ := hext.exists_open_corestriction_differential g N
  refine ⟨V, ⟨hV, h.positiveTrace, diskInLoopComponent_trace γ σ u h.trace,
    fun z hz => (hconf z hz).mpr (h.conformal z hz), ?_, ?_⟩, heq⟩
  · intro z hz
    exact (htension z hz).trans (h.harmonic z hz)
  · intro v hv ht
    have hvM := (diskSmoothUpToBoundary_open_inclusion_iff N v).mpr hv
    have htM : diskTrace (ι.comp v) = γ := by
      ext θ
      exact congrArg Subtype.val (congrArg (fun f => f θ) ht)
    have hmin := h.minimizesSmooth (ι.comp v) hvM htM
    rw [riemannianDiskArea_restrictOpen, riemannianDiskArea_restrictOpen]
    exact hmin




theorem IsConformalMinimizingDisk.component_inclusion
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    {u : C(closedDisk, loopComponentOpen E γ)} {σ : C(loopCircle, loopCircle)}
    {U : ℂ → loopComponentOpen E γ}
    (h : IsConformalMinimizingDisk (g.restrictOpen (loopComponentOpen E γ))
      (loopInComponent γ) u σ U) :
    IsConformalMinimizingDisk g γ
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(loopComponentOpen E γ, M)).comp u)
      σ (Subtype.val ∘ U) := by
  let N := loopComponentOpen E γ
  let ι : C(N, M) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨h.extension.comp ι (contMDiff_subtype_val (I := 𝓘(ℝ, E))), h.positiveTrace,
    ?_, ?_, ?_, ?_⟩
  · ext θ
    exact congrArg Subtype.val (congrArg (fun f => f θ) h.trace)
  · intro z hz
    exact (diskMapConformalAt_restrictOpen g N U z).mp (h.conformal z hz)
  · intro z hz
    obtain ⟨S, hS, hDS, hU⟩ := h.extension.2
    have hc := ((hU z (hDS hz)).contMDiffAt (hS.mem_nhds (hDS hz))).continuousAt
    exact (diskMapTension_restrictOpen g N U z hc).symm.trans (h.harmonic z hz)
  · intro v hv ht
    have ht' : diskTrace v = γ.comp (ContinuousMap.id loopCircle) := by simpa using ht
    let vN : C(closedDisk, N) := diskInLoopComponent γ (ContinuousMap.id loopCircle) v ht'
    have hvN : DiskSmoothUpToBoundary (E := E) vN :=
      (diskSmoothUpToBoundary_open_inclusion_iff N vN).mp hv
    have htN : diskTrace vN = loopInComponent γ := by
      exact (diskInLoopComponent_trace γ (ContinuousMap.id loopCircle) v ht').trans
        (ContinuousMap.comp_id _)
    have hmin := h.minimizesSmooth vN hvN htN
    rw [riemannianDiskArea_restrictOpen, riemannianDiskArea_restrictOpen] at hmin
    exact hmin

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/ComponentDisk.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundarySmoothness.lean ======
section


noncomputable section

open Manifold Set Filter
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_smooth_extension_of_conformal_harmonic_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) (q : C(closedDisk, M))
    (hqi : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0)
    (τ : C(loopCircle, loopCircle)) (htrace : diskTrace q = γ.comp τ) :
    ∃ Q : ℂ → M, SmoothDiskExtension (E := E) q Q := by
  have hboundary : ∀ z : ℂ, ‖z‖ = 1 → diskExtension q z ∈ range γ := by
    intro z hz
    let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
    have hb : (diskBoundary θ : ℂ) = z := by
      have hc := congrArg (fun x : Circle => (x : ℂ)) hθ
      simpa only [AddCircle.homeomorphCircle_apply] using! hc
    refine ⟨τ θ, ?_⟩
    have he := congrArg (fun f : freeLoop M => f θ) htrace
    change q (diskBoundary θ) = γ (τ θ) at he
    rw [← hb, diskExtension_coe]
    exact he.symm
  have hclosed : DiskSmoothUpToBoundary (E := E) q :=
    contMDiffOn_closedDisk_of_embedded_loop g (by norm_num : (0 : ℝ) < 1)
      hγ.embedding hγ.smooth hγ.immersed
      (q.continuous.comp diskRetraction_lipschitz.continuous).continuousOn hqi hboundary
      (fun z hz => (hconf z hz).1) (fun z hz => (hconf z hz).2) hharm
  exact exists_smoothDiskExtension_of_diskSmoothUpToBoundary hclosed

theorem contDiff_lift_of_conformal_harmonic_disk
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) (q : C(closedDisk, M))
    (hqi : DiskSmoothInterior (E := E) q)
    (hconf : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z)
    (hharm : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0)
    (τ : C(loopCircle, loopCircle)) (htrace : diskTrace q = γ.comp τ)
    (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hlift : ∀ t : ℝ, (ψ t : loopCircle) = τ (t : loopCircle)) :
    ContDiff ℝ ∞ ψ := by
  obtain ⟨Q, hQ⟩ :=
    exists_smooth_extension_of_conformal_harmonic_disk g hγ q hqi hconf hharm τ htrace
  exact hγ.contDiff_weakTraceLift hQ.smoothUpToBoundary htrace hψ hlift

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin n)
local notation "μ" => volume.restrict (Metric.ball (0 : V) 1)

theorem exists_smooth_extension_and_normalized_lift_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (Metric.ball 0 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (Metric.ball 0 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[μ]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 μ) atTop (𝓝 0))
    (hweak : ∀ i (z : Lp V 2 μ),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (hae : ∀ᵐ x ∂μ,
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (v : V → F) (hvc : ContinuousOn v (Metric.ball (0 : V) 1))
    (hvw : v =ᵐ[μ] w) (hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ))
    (q : C(closedDisk, M))
    (hq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      diskExtension q z = r (v (Complex.orthonormalBasisOneI.repr z)))
    (τ : C(loopCircle, loopCircle)) (hτ : IsWeaklyMonotoneOnce τ)
    (hτ0 : τ 0 = 0) (hτ1 : τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle))
    (hτ2 : τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle))
    (htrace : diskTrace q = γ.comp τ)
    : ∃ Q : ℂ → M, SmoothDiskExtension (E := E) q Q ∧
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ Monotone ψ ∧
        (∀ t, ψ (t + 1) = ψ t + 1) ∧
        (∀ t : ℝ, (ψ t : loopCircle) = τ (t : loopCircle)) ∧
        ψ 0 = 0 ∧ ψ (1 / 3) = 1 / 3 ∧ ψ (2 / 3) = 2 / 3 := by
  let hv (i : Fin n) := (hw i).congr
    (hvw.symm.mono fun x hx => congrArg (fun y : F => y i) hx)
  have hsm := contMDiffOn_representative_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK
  let e := Complex.orthonormalBasisOneI.repr
  have hemap : MapsTo e (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : V) 1) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz
  have hqi : DiskSmoothInterior (E := E) q := by
    have h := hsm.1.comp e.contDiff.contMDiff.contMDiffOn hemap
    exact h.congr (fun z hz => hq z hz)
  let Γ : ℝ → F := fun t => Φ (γ (t : loopCircle))
  have hΓc : ContDiff ℝ ∞ Γ := (hΦ.comp hγ.smooth).contDiff
  have hΓp : Function.Periodic Γ 1 := by
    intro t
    simp only [Γ, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).image
    (hΓc.continuous_fderiv (by simp))).isBounded.exists_norm_le
  let KΓ : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hΓ : LipschitzWith KΓ Γ :=
    hΓp.lipschitzWith_of_norm_fderiv_le_Icc (by norm_num) (hΓc.differentiable (by simp))
      (fun t ht => (hB _ (mem_image_of_mem _ ht)).trans (le_max_left _ _))
  have hconf := diskMapConformalAt_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin w hs hw hrep hL2 hweak hae
    v hvc hvw hvK q hq hΓ τ hτ hτ0 hτ1 hτ2 htrace
  have hharm := diskMapTension_diskExtension_eq_zero_of_minimizing_sequence
    g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak v hv hvc hvw hvK q hq
  obtain ⟨Q, hQ⟩ :=
    exists_smooth_extension_of_conformal_harmonic_disk g hγ q hqi hconf hharm τ htrace
  obtain ⟨ψ, hψc, hlift, hmono, hinc, h0, h1, h2⟩ :=
    hτ.exists_monotone_lift_of_three_fixed_points (by norm_num : (0 : ℝ) < 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1) hτ0 hτ1 hτ2
  have hψ : ContDiff ℝ ∞ ψ := hγ.contDiff_weakTraceLift hQ.smoothUpToBoundary htrace hψc hlift
  exact ⟨Q, hQ, ψ, hψ, hmono, hinc, hlift, h0, h1, h2⟩

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundarySmoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/CompactConformalDisk.lean ======
section










noncomputable section

open Bundle Manifold DifferentialGeometry ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M]





theorem selectedMorreyDisk_conformal_output_of_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hd : Module.finrank ℝ E = 3)
    (γ : lipschitzContractibleLoop g) (hγ : IsSmoothEmbeddedLoop (E := E) γ.val.val) :
    let hcomplete := riemannianMetricComplete_of_compact g
    let hregular := homogeneouslyRegularMetric_of_compact g hd
    let hfinite := spanningDiskCompetitors_nonempty_of_compact g
      γ.property.choose_spec γ.val.property
    let u := selectedMorreyDisk g hcomplete hregular γ.val.val hγ hfinite
    ∃ (v : C(closedDisk, M)) (σ : C(loopCircle, loopCircle)) (U : ℂ → M),
      (v = u ∨ v = u.comp ⟨diskReflection, diskReflection.continuous⟩) ∧
      riemannianDiskArea g v = riemannianDiskArea g u ∧
      IsConformalMinimizingDisk g γ.val.val v σ U ∧
      riemannianDiskArea g v = leastSpanningArea g γ := by
  dsimp only
  obtain ⟨v, σ, U, hid, harea, hconf⟩ := selectedMorreyDisk_conformal_output g hd
    (riemannianMetricComplete_of_compact g) (homogeneouslyRegularMetric_of_compact g hd)
    γ.val.val hγ
    (spanningDiskCompetitors_nonempty_of_compact g γ.property.choose_spec γ.val.property)
  exact ⟨v, σ, U, hid, harea, hconf, hconf.area_eq_leastSpanningArea hγ.smooth⟩





theorem exists_conformalMinimizingDisk_of_compact
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hd : Module.finrank ℝ E = 3)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ) (hnull : γ.Nullhomotopic) :
    ∃ (u : C(closedDisk, M)) (σ : C(loopCircle, loopCircle)) (U : ℂ → M),
      IsConformalMinimizingDisk g γ u σ U := by
  let N := loopComponentOpen E γ
  let γN : freeLoop N := loopInComponent γ
  have hγN : IsSmoothEmbeddedLoop (E := E) γN :=
    (isSmoothEmbeddedLoop_open_inclusion_iff N γN).mp hγ
  obtain ⟨L, hL⟩ := exists_riemannian_lipschitz_freeLoop_of_contMDiff
    (g.restrictOpen N) (hγN.smooth.of_le (by simp))
  have hfinite : (weaklyMonotoneDiskCompetitors (g.restrictOpen N) γN).Nonempty :=
    (spanningDiskCompetitors_nonempty (g.restrictOpen N) hL
      (loopInComponent_nullhomotopic γ hnull)).mono
        (spanningDiskCompetitors_subset_weaklyMonotoneDiskCompetitors _ _)
  obtain ⟨q, hq⟩ := exists_morrey_disk_of_compact (g.restrictOpen N) γN hγN hfinite
  obtain ⟨τ, _, htrace⟩ := hq.trace
  obtain ⟨Q, hQ⟩ := exists_smooth_extension_of_conformal_harmonic_disk
    (g.restrictOpen N) hγN q hq.smoothInterior hq.conformal hq.harmonic τ htrace
  obtain ⟨u, σ, U, _, _, hu⟩ := hq.exists_conformal_minimizing_disk
    (g.restrictOpen N) hd hγN ⟨Q, hQ⟩
  exact ⟨_, σ, _, hu.component_inclusion g γ⟩


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/CompactConformalDisk.lean ======
