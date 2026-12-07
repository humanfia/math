-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/Area/AnnulusCompetitor.lean, DifferentialGeometry/Geometry/Measure/Area/LeastAreaAnnulus.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Measure.Area.AttachmentArea
import Submission.DG.Geometry.Measure.Area.SpanningCompetitors
import Submission.DG.Geometry.Metric.LoopDistance
import Submission.DG.Geometry.Measure.Area.LeastArea

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/AnnulusCompetitor.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory Metric
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [PreconnectedSpace M]



theorem exists_competitor_attach_geodesicAnnulus
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ₀ γ₁ : freeLoop M} {Kh : ℝ≥0}
    (hH : ∀ p q, riemannianEDistOf g (geodesicAnnulus g γ₀ γ₁ p) (geodesicAnnulus g γ₀ γ₁ q) ≤
      (Kh : ℝ≥0∞) * edist p q) {u : C(closedDisk, M)}
    (hu : u ∈ spanningDiskCompetitors g γ₀) :
    ∃ v ∈ spanningDiskCompetitors g γ₁,
      riemannianDiskArea g v = riemannianDiskArea g u + geodesicAnnulusArea g γ₀ γ₁ := by
  obtain ⟨htrace, Ku, hKu⟩ := hu
  let U := diskExtension u
  have hU := diskExtension_riemannian_lipschitz g hKu
  let H := geodesicAnnulus g γ₀ γ₁
  have hglue (θ : loopCircle) : U (AddCircle.toCircle θ : ℂ) = H (0, θ) := by
    have ht : u (diskBoundary θ) = γ₀ θ := congrArg (fun f : freeLoop M => f θ) htrace
    change diskExtension u (diskBoundary θ) = geodesicAnnulus g γ₀ γ₁ (0, θ)
    rw [diskExtension_coe, ht, geodesicAnnulus_zero]
  obtain ⟨Ka, hKa⟩ := attachDiskAnnulus_riemannian_lipschitz g hU hH hglue
  let A := attachDiskAnnulus U H
  let v : C(closedDisk, M) := ⟨fun z => A z,
    (continuous_of_riemannian_lipschitz g hKa).comp continuous_subtype_val⟩
  have hvtrace : diskTrace v = γ₁ := by
    ext θ
    change attachDiskAnnulus U H (AddCircle.toCircle θ : ℂ) = γ₁ θ
    rw [attachDiskAnnulus_boundary]
    exact geodesicAnnulus_one g γ₀ γ₁ θ
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (riemannianEDist_le_loopDistance g γ₀ γ₁ θ))
  refine ⟨v, ⟨hvtrace, Ka, fun z w => hKa z w⟩, ?_⟩
  rw [riemannianDiskArea_eq_of_extension g v A (fun _ => rfl), attachDiskAnnulus_area g hU hH hglue]
  rw [← geodesicAnnulusArea_eq_cylinderArea]
  rfl




theorem exists_nearby_loop_annulus [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧ ∀ (γ₀ γ₁ : freeLoop M) (L₀ L₁ : ℝ≥0),
      (∀ s t, riemannianEDistOf g (γ₀ s) (γ₀ t) ≤ (L₀ : ℝ≥0∞) * edist s t) →
      (∀ s t, riemannianEDistOf g (γ₁ s) (γ₁ t) ≤ (L₁ : ℝ≥0∞) * edist s t) →
      riemannianLoopDistance g γ₀ γ₁ < ρ →
      (∃ K : ℝ≥0, ∀ p q,
        riemannianEDistOf g (geodesicAnnulus g γ₀ γ₁ p) (geodesicAnnulus g γ₀ γ₁ q) ≤
          (K : ℝ≥0∞) * edist p q) ∧
      geodesicAnnulusArea g γ₀ γ₁ ≤ C * riemannianLoopDistance g γ₀ γ₁ *
        (riemannianCurveLength g (fun t => γ₀ (t : loopCircle)) 0 1 +
          riemannianCurveLength g (fun t => γ₁ (t : loopCircle)) 0 1) ∧
      ∀ u ∈ spanningDiskCompetitors g γ₀, ∃ v ∈ spanningDiskCompetitors g γ₁,
        riemannianDiskArea g v = riemannianDiskArea g u + geodesicAnnulusArea g γ₀ γ₁ := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_geodesicAnnulus_area_bound g
  refine ⟨ρ, C, hρ, hC, fun γ₀ γ₁ L₀ L₁ h₀ h₁ hnear => ?_⟩
  obtain ⟨⟨K, hK⟩, ha⟩ := h γ₀ γ₁ L₀ L₁ (riemannianLoopDistance g γ₀ γ₁)
    h₀ h₁ hnear.le (riemannianEDist_le_loopDistance g γ₀ γ₁)
  exact ⟨⟨K, hK⟩, ha, fun _ hu => exists_competitor_attach_geodesicAnnulus g hK hu⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/AnnulusCompetitor.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/LeastAreaAnnulus.lean ======
section




noncomputable section

open Manifold Set DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [PreconnectedSpace M] [Nonempty M]



theorem leastSpanningArea_le_add_annulus (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ γ₁ : lipschitzContractibleLoop g) {K : ℝ≥0}
    (hH : ∀ p q, riemannianEDistOf g
      (geodesicAnnulus g γ₀.val.val γ₁.val.val p) (geodesicAnnulus g γ₀.val.val γ₁.val.val q) ≤
        (K : ℝ≥0∞) * edist p q) :
    leastSpanningArea g γ₁ ≤ leastSpanningArea g γ₀ + geodesicAnnulusArea g γ₀.val.val γ₁.val.val := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu, huarea⟩ := exists_spanningDisk_area_lt g γ₀ hε
  obtain ⟨v, hv, hvarea⟩ := exists_competitor_attach_geodesicAnnulus g hH hu
  have hle := leastSpanningArea_le_competitor g γ₁ hv
  linarith



theorem exists_leastSpanningArea_annulus_bound (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧ ∀ γ₀ γ₁ : lipschitzContractibleLoop g,
      riemannianLoopDistance g γ₀.val.val γ₁.val.val < ρ →
      |leastSpanningArea g γ₀ - leastSpanningArea g γ₁| ≤
        C * riemannianLoopDistance g γ₀.val.val γ₁.val.val *
          (riemannianCurveLength g (fun t => γ₀.val.val (t : loopCircle)) 0 1 +
            riemannianCurveLength g (fun t => γ₁.val.val (t : loopCircle)) 0 1) := by
  obtain ⟨ρ, C, hρ, hC, hann⟩ := exists_nearby_loop_annulus g
  refine ⟨ρ, C, hρ, hC, fun γ₀ γ₁ hnear => ?_⟩
  obtain ⟨L₀, h₀⟩ := γ₀.property
  obtain ⟨L₁, h₁⟩ := γ₁.property
  obtain ⟨⟨K₀₁, hK₀₁⟩, harea₀₁, _⟩ := hann γ₀.val.val γ₁.val.val L₀ L₁ h₀ h₁ hnear
  have hnear' : riemannianLoopDistance g γ₁.val.val γ₀.val.val < ρ := by
    rw [riemannianLoopDistance_symm]
    exact hnear
  obtain ⟨⟨K₁₀, hK₁₀⟩, harea₁₀, _⟩ := hann γ₁.val.val γ₀.val.val L₁ L₀ h₁ h₀ hnear'
  have hle₀₁ := leastSpanningArea_le_add_annulus g γ₀ γ₁ hK₀₁
  have hle₁₀ := leastSpanningArea_le_add_annulus g γ₁ γ₀ hK₁₀
  rw [riemannianLoopDistance_symm g γ₁.val.val γ₀.val.val,
    add_comm (riemannianCurveLength g (fun t => γ₁.val.val (t : loopCircle)) 0 1)] at harea₁₀
  rw [abs_sub_le_iff]
  constructor <;> linarith

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/LeastAreaAnnulus.lean ======
