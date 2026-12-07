import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.TransportContinuity
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.CoordinateMetric
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.TimeTransport

open Set
open scoped Topology ContDiff Manifold
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

open NavierStokes.ParametricODE NavierStokes.SmoothPathFamily
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

variable (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S)
    (b : ℝ) (hb : 0 ≤ b) (hsubset : Icc 0 b ⊆ S)

/-- Continuous coefficient paths in a local tangent trivialization. -/
noncomputable def coordinateCoefficient (x₀ : M) (y : E) : Coefficient 0 b E :=
  pathFamily (fun p : E × ℝ => coordinateGenerator g S x₀ (p.2, p.1)) y

include hS hg hsubset

theorem coordinateGenerator_swap_continuous (x₀ : M) :
    ContinuousOn (fun p : E × ℝ => coordinateGenerator g S x₀ (p.2, p.1))
      ((extChartAt I x₀).target ×ˢ Icc 0 b) := by
  exact (coordinateGenerator_smooth g S hS hg x₀).continuousOn.comp
    continuous_swap.continuousOn (fun p hp => ⟨hsubset hp.2, hp.1⟩)

theorem coordinateCoefficient_apply (x₀ : M) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (t : Icc 0 b) :
    coordinateCoefficient g S b x₀ y t = coordinateGenerator g S x₀ (t, y) :=
  pathFamily_apply _ y (slice_continuous
    (coordinateGenerator_swap_continuous g S hS hg b hsubset x₀) hy) t

theorem coordinateCoefficient_continuous (x₀ : M) :
    ContinuousOn (coordinateCoefficient g S b x₀) (extChartAt I x₀).target :=
  continuousOn_pathFamily (coordinateGenerator_swap_continuous g S hS hg b hsubset x₀)

/-- Joint continuity of transported vectors in a fixed tangent chart. -/
theorem coordinateTransport_continuous (x₀ : M) :
    ContinuousOn (fun p : ℝ × E × E =>
      linearTransport hb (coordinateCoefficient g S b x₀ p.2.1) p.1 p.2.2)
      (univ ×ˢ ((extChartAt I x₀).target ×ˢ univ)) := by
  exact continuousOn_linearTransport_family hb (coordinateCoefficient g S b x₀)
    (coordinateCoefficient_continuous g S hS hg b hsubset x₀)

/-- Intrinsic time transport and its local coordinate solution agree. -/
theorem coordinateTransport_conjugate (x₀ : M) {q : M}
    (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Icc 0 b) (v : E) :
    frameMap I x₀ q
      (linearTransport hb (coordinateCoefficient g S b x₀ (extChartAt I x₀ q)) t v) =
      timeTransport g S hS hg b hb hsubset t q (frameMap I x₀ q v) := by
  apply linearTransport_conjugate hb _ _ (frameMap I x₀ q) _ ht
  intro r w
  rw [coordinateCoefficient_apply g S hS hg b hsubset x₀
    ((extChartAt I x₀).map_source (by simpa using hq))]
  exact coordinateGenerator_conjugate g S hS hg x₀ hq (hsubset r.2) w

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
