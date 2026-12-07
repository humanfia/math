import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.Equation

/-!
# Reduction to a scalar interior regularity estimate

`ScalarInteriorEstimate` below is a proposition, not an assumed instance or an
axiom. This file proves that it suffices for the requested manifold theorem.
The analytic estimate is proved by `ScalarGradient` and `GradientReduction`.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

/-- The precise purely Euclidean interior estimate needed here. It only bounds
spatial derivatives; the time-derivative estimates follow from the equation. -/
def ScalarInteriorEstimate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  Module.finrank ℝ E = 2 → ∀ Ω : Set E, IsOpen Ω →
    ∀ A₁ A₂ b : E → E, ∀ K₀ : E → ℝ,
      ContDiffOn ℝ ∞ A₁ Ω → ContDiffOn ℝ ∞ A₂ Ω → ContDiffOn ℝ ∞ b Ω →
      ContDiffOn ℝ ∞ K₀ Ω → (∀ z ∈ Ω, LinearIndependent ℝ ![A₁ z, A₂ z]) →
      ∀ k : ℝ, ∀ f : ℝ → E → ℝ,
        ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω) →
        (∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ z ∈ Ω, |f t z| ≤ C) →
        (∀ t : ℝ, 0 < t → ∀ z ∈ Ω,
          deriv (fun s : ℝ => f s z) t = k + Real.exp (-2 * f t z) *
            (fderiv ℝ (fderiv ℝ (f t)) z (A₁ z) (A₁ z) +
              fderiv ℝ (fderiv ℝ (f t)) z (A₂ z) (A₂ z) +
              fderiv ℝ (f t) z (b z) - K₀ z)) →
        ∀ z₀ ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.closedBall z₀ r ⊆ Ω ∧
          ∀ m : ℕ, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ z ∈ Metric.ball z₀ r,
            ‖iteratedFDeriv ℝ m (f t) z‖ ≤ B

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- All chart geometry and the time-derivative bootstrap are consequences of the
scalar interior estimate. Its hypothesis is explicit and is not proved here. -/
theorem chart_bounds_of_scalarInteriorEstimate
    (hreg : ScalarInteriorEstimate E)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (hdim : Module.finrank ℝ E = 2)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (k : ℝ) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1})
    (hflow : FlowEquation g cov k w)
    (hbound : ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : M, |w t x| ≤ C) :
    ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∀ m : ℕ, ∃ B : ℝ,
      ∀ t : ℝ, 1 ≤ t → ∀ y ∈ U,
        ‖iteratedFDeriv ℝ m (fun z : E => w t ((extChartAt I x₀).symm z))
          (extChartAt I x₀ y)‖ ≤ B ∧
        ‖iteratedFDeriv ℝ m
          (fun z : E => deriv (fun s : ℝ => w s ((extChartAt I x₀).symm z)) t)
          (extChartAt I x₀ y)‖ ≤ B := by
  intro x₀
  obtain ⟨Ω, hΩ, hxΩ, hΩtarget, A₁, A₂, b, K₀, hA₁, hA₂, hb, hK₀, hlin, heq⟩ :=
    exists_coordinate_equation g hg hdim.ge cov k w hw hflow x₀
  let φ := extChartAt I x₀
  let f : ℝ → E → ℝ := fun t z => w t (φ.symm z)
  have hfs : ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (Ioi (0 : ℝ) ×ˢ Ω) :=
    (contDiffOn_chart hw x₀).mono (prod_mono Subset.rfl hΩtarget)
  have hfb : ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ z ∈ Ω, |f t z| ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, fun t ht z _ => hC t ht (φ.symm z)⟩
  obtain ⟨r, hr, hrΩ, hspatial⟩ :=
    hreg hdim Ω hΩ A₁ A₂ b K₀ hA₁ hA₂ hb hK₀ hlin k f hfs hfb heq (φ x₀) hxΩ
  let V : Set E := Metric.ball (φ x₀) (r / 2)
  let K : Set E := Metric.closedBall (φ x₀) (r / 2)
  have hrhalf : 0 < r / 2 := half_pos hr
  have hKr : K ⊆ Metric.closedBall (φ x₀) r := Metric.closedBall_subset_closedBall (by linarith)
  have hKΩ : K ⊆ Ω := hKr.trans hrΩ
  have hVK : V ⊆ K := Metric.ball_subset_closedBall
  have hVΩ : V ⊆ Ω := hVK.trans hKΩ
  have hVr : V ⊆ Metric.ball (φ x₀) r := Metric.ball_subset_ball (by linarith)
  have hV : IsOpen V := Metric.isOpen_ball
  have hK : IsCompact K := isCompact_closedBall _ _
  have hfu : UniformSmoothFamily f (Ici 1) V := by
    refine ⟨?_, ?_⟩
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
      have hfΩ : ContDiffOn ℝ ∞ (f t) Ω :=
        hfs.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun z hz => ⟨htpos, hz⟩)
      exact hfΩ.mono hVΩ
    · intro m
      obtain ⟨B, hB⟩ := hspatial m
      exact ⟨B, fun t ht z hz => hB t ht z (hVr hz)⟩
  have hft : UniformSmoothFamily (fun t z => deriv (fun s : ℝ => f s z) t) (Ici 1) V :=
    timeDeriv_bounds_of_spatial hΩ hV hK hKΩ hVK A₁ A₂ b K₀ hA₁ hA₂ hb hK₀ k hfu
      (fun t ht z hz => heq t (lt_of_lt_of_le zero_lt_one ht) z (hVΩ hz))
  refine ⟨φ ⁻¹' V, ?_, ?_⟩
  · exact (continuousAt_extChartAt x₀).preimage_mem_nhds (Metric.ball_mem_nhds _ hrhalf)
  · intro m
    obtain ⟨B₁, hB₁⟩ := hfu.bound m
    obtain ⟨B₂, hB₂⟩ := hft.bound m
    exact ⟨max B₁ B₂, fun t ht y hy =>
      ⟨(hB₁ t ht (φ y) hy).trans (le_max_left _ _),
       (hB₂ t ht (φ y) hy).trans (le_max_right _ _)⟩⟩

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
