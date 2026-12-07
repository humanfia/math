-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Retraction/Approximation.lean, DifferentialGeometry/Geometry/Metric/ManifoldApproximation.lean, DifferentialGeometry/Geometry/Measure/Area/SpanningCompetitors.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Submission.DG.Geometry.Metric.NeighborhoodRetraction
import Submission.DG.Geometry.Measure.Area.ManifoldRademacherSource
import Submission.DG.Geometry.Measure.Area.GeodesicAnnulus
import Submission.DG.Topology.LoopSpace.AttachAnnulus
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.ContinuousFilling

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Retraction/Approximation.lean ======
section




noncomputable section

open Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {F Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [PseudoEMetricSpace Q] [CompactSpace Q]



theorem exists_uniform_retraction_radius {e : Q → F} {r : F → Q} {U : Set F}
    (he : Continuous e) (hU : IsOpen U) (heU : range e ⊆ U)
    (hr : ContinuousOn r U) (hleft : ∀ q, r (e q) = q)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q z, dist z (e q) < δ → z ∈ U ∧ edist (r z) q < ε := by
  have hS : IsCompact (range e) := isCompact_range he
  obtain ⟨η, hη, hηU⟩ := hS.exists_cthickening_subset_open hU heU
  obtain ⟨ρ, hρ, hρK⟩ := hS.exists_isCompact_cthickening
  let d := min η ρ
  have hd : 0 < d := lt_min hη hρ
  let K := cthickening d (range e)
  have hKU : K ⊆ U := (cthickening_mono (min_le_left η ρ) _).trans hηU
  have hK : IsCompact K := hρK.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right η ρ) _)
  have hur := hK.uniformContinuousOn_of_continuous (hr.mono hKU)
  obtain ⟨τ, hτ, hτr⟩ := EMetric.uniformContinuousOn_iff.mp hur ε hε
  obtain ⟨a, ha, haτ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hτ
  have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  refine ⟨min d (a : ℝ), lt_min hd ha0, ?_⟩
  intro q z hz
  have hzK : z ∈ K := mem_cthickening_of_dist_le z (e q) d (range e)
    (mem_range_self q) (hz.trans_le (min_le_left _ _)).le
  have hqK : e q ∈ K := self_subset_cthickening (range e) (mem_range_self q)
  refine ⟨hKU hzK, ?_⟩
  rw [← hleft q]
  apply hτr hzK hqK
  apply lt_trans _ haτ
  rw [edist_dist]
  simpa only [ENNReal.ofReal_coe_nnreal] using
    (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (hz.trans_le (min_le_right _ _))

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Retraction/Approximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ManifoldApproximation.lean ======
section











noncomputable section

open Set Filter Function Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold Bundle ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_smooth_riemannian_approximation
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : V → M} (hu : Continuous u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : V → M, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ v ∧
      ∀ x, riemannianEDistOf g (v x) (u x) < ENNReal.ofReal ε := by
  let : Nonempty M := ⟨u 0⟩
  obtain ⟨n, e, r, U, he, _, _, hU, heU, hr, hleft⟩ :=
    exists_compact_embedding_and_retraction (E := E) (M := M)
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  obtain ⟨δ, hδ, hδr⟩ := DifferentialGeometry.Analysis.exists_uniform_retraction_radius
    he.continuous hU heU hr.continuousOn hleft (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨w, hw, hwu, _⟩ := (he.continuous.comp hu).exists_contDiff_approx (⊤ : ℕ∞)
    continuous_const (fun _ => hδ)
  have hwU (x : V) : w x ∈ U := (hδr (u x) (w x) (hwu x)).1
  refine ⟨r ∘ w, ?_, ?_⟩
  · intro x
    exact ((hr (w x) (hwU x)).contMDiffAt (hU.mem_nhds (hwU x))).comp x
      hw.contMDiff.contMDiffAt
  · intro x
    exact (hδr (u x) (w x) (hwu x)).2



theorem exists_smooth_disk_approximation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : C(closedDisk, M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ v ∧
      ∀ z : closedDisk, riemannianEDistOf g (v z) (u z) < ENNReal.ofReal ε := by
  obtain ⟨v, hv, hvu⟩ := exists_smooth_riemannian_approximation g
    (u.continuous.comp diskRetraction_lipschitz.continuous) hε
  refine ⟨v, hv, fun z => ?_⟩
  simpa only [Function.comp_apply, diskRetraction_coe] using hvu (z : ℂ)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ManifoldApproximation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/SpanningCompetitors.lean ======
section











noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M]



def spanningDiskCompetitors (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    Set C(closedDisk, M) :=
  {u | diskTrace u = γ ∧ ∃ L : ℝ≥0, ∀ z w : closedDisk,
    riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem spanningDiskCompetitors_nonempty [Nonempty M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {L : ℝ≥0}
    (hγ : ∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t)
    (hnull : γ.Nullhomotopic) : (spanningDiskCompetitors g γ).Nonempty := by
  obtain ⟨ρ, _, hρ, _, hann⟩ := exists_geodesicAnnulus_area_bound g
  obtain ⟨v₀, htrace⟩ := exists_continuous_disk_of_nullhomotopic hnull
  obtain ⟨v, hv, hvnear⟩ := exists_smooth_disk_approximation g v₀ (ε := (ρ : ℝ))
    (by exact_mod_cast hρ)
  obtain ⟨Cv, hCv⟩ := exists_compact_source_riemannian_lipschitz g isOpen_univ
    (hv.of_le (by simp)).contMDiffOn (isCompact_closedBall (0 : ℂ) 1) (subset_univ _)
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : MetricSpace M := EMetricSpace.toMetricSpace DifferentialGeometry.Analysis.edist_ne_top_of_preconnected
  let U : ℂ → M := diskExtension (fun z : closedDisk => v z)
  have hUv : LipschitzWith Cv (fun z : closedDisk => v z) :=
    fun z w => hCv z z.property w w.property
  have hU : LipschitzWith Cv U := diskExtension_lipschitz hUv
  let η : loopCircle → M := fun θ => U (AddCircle.toCircle θ : ℂ)
  have hη := hU.comp circle_boundary_lipschitz
  have hnear (θ : loopCircle) : riemannianEDistOf g (η θ) (γ θ) ≤ (ρ : ℝ≥0∞) := by
    have h := (hvnear (diskBoundary θ)).le
    have ht : v₀ (diskBoundary θ) = γ θ := congrArg (fun f : freeLoop M => f θ) htrace
    have he : η θ = v (diskBoundary θ) := diskExtension_coe _ (diskBoundary θ)
    rw [he, ← ht, ← ENNReal.ofReal_coe_nnreal]
    exact h
  obtain ⟨⟨Kh, hKh⟩, _⟩ := hann η γ _ L ρ hη hγ le_rfl hnear
  have hH : LipschitzWith Kh (geodesicAnnulus g η γ) := hKh
  have hglue (θ : loopCircle) : U (AddCircle.toCircle θ : ℂ) = geodesicAnnulus g η γ (0, θ) :=
    (geodesicAnnulus_zero g η γ θ).symm
  have hA := attachDiskAnnulus_lipschitz hU hH hglue
  let u : C(closedDisk, M) := ⟨fun z => attachDiskAnnulus U (geodesicAnnulus g η γ) z,
    hA.continuous.comp continuous_subtype_val⟩
  refine ⟨u, ?_, ⟨_, fun z w => hA z w⟩⟩
  ext θ
  change attachDiskAnnulus U (geodesicAnnulus g η γ) (AddCircle.toCircle θ : ℂ) = γ θ
  rw [attachDiskAnnulus_boundary]
  exact geodesicAnnulus_one g η γ θ (ne_top_of_le_ne_top ENNReal.coe_ne_top (hnear θ))

omit [CompactSpace M] in
theorem spanningDiskCompetitor_integrable
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : u ∈ spanningDiskCompetitors g γ) :
    IntegrableOn (riemannianAreaDensity g (diskExtension u)) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨_, L, hL⟩ := hu
  exact integrable_riemannianDiskAreaDensity g hL

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/SpanningCompetitors.lean ======
