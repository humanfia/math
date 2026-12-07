import Mathlib

/-!
# What the regularity of metric segments provides

`SegmentRegular g`: every unit-speed metric segment `c` on `[0, L]` (for the Riemannian distance
of `g`) is smooth on `(0, L)`, has unit speed there, is continuous from the right at `0`, and near
`0`, in the chart at `c 0`, solves a second-order equation `y'' = Φ (y, y')` with `Φ` smooth and
bounded velocity. Applied to `s ↦ c (L - s)` it gives the same data at the right end.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace SegmentRegularity

open Set Bundle Manifold Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Interior smoothness, unit speed and left-end chart ODE data of unit-speed metric segments. -/
def SegmentRegular (g : RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ∀ (c : ℝ → M) (L : ℝ), 0 < L →
    (letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
      ∀ s ∈ Icc (0 : ℝ) L, ∀ t ∈ Icc (0 : ℝ) L,
        riemannianEDist I (c s) (c t) = ENNReal.ofReal |s - t|) →
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ c (Ioo 0 L) ∧
    (∀ s ∈ Ioo 0 L,
      g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s 1) (mfderiv 𝓘(ℝ, ℝ) I c s 1) = 1) ∧
    Tendsto c (𝓝[>] 0) (𝓝 (c 0)) ∧
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ L ∧ ∃ U : Set E, IsOpen U ∧ U ⊆ (extChartAt I (c 0)).target ∧
      extChartAt I (c 0) (c 0) ∈ U ∧
      ∃ Φ : E → E → E, ContDiffOn ℝ ∞ (fun q : E × E => Φ q.1 q.2) (U ×ˢ univ) ∧
      ∃ (y' : ℝ → E) (B : ℝ), (∀ s ∈ Ioo 0 s₁, c s ∈ (extChartAt I (c 0)).source) ∧
        (∀ s ∈ Ioo 0 s₁, HasDerivAt (fun u => extChartAt I (c 0) (c u)) (y' s) s ∧
          HasDerivAt y' (Φ (extChartAt I (c 0) (c s)) (y' s)) s ∧
          extChartAt I (c 0) (c s) ∈ U) ∧
        ∀ s ∈ Ioo 0 s₁, ‖y' s‖ ≤ B

end SegmentRegularity

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
