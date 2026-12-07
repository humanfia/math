import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.ModelBootstrap

/-! The complete scalar estimate from its local first derivative input. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

/-- The local uniform first derivative estimate, stated as an explicit
proposition so that the first derivative input is explicit. -/
def ScalarGradientEstimate (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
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
          ∃ B : ℝ, ∀ t : ℝ, 1 / 2 ≤ t → ∀ z ∈ Metric.ball z₀ r,
            ‖fderiv ℝ (f t) z‖ ≤ B

theorem scalarInteriorEstimate_of_gradientEstimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hgrad : ScalarGradientEstimate E) : ScalarInteriorEstimate E := by
  intro hdim Ω hΩ A₁ A₂ b K hA₁ hA₂ hb hK hlin k f hf hbound hflow z₀ hz₀
  obtain ⟨R, hR, hRΩ, B, hB⟩ :=
    hgrad hdim Ω hΩ A₁ A₂ b K hA₁ hA₂ hb hK hlin k f hf hbound hflow z₀ hz₀
  let V := Metric.ball z₀ R
  have hVΩ : V ⊆ Ω := Metric.ball_subset_closedBall.trans hRΩ
  have hfV : ContDiffOn ℝ ∞ (fun p : ℝ × E => f p.1 p.2) (Ioi (0 : ℝ) ×ˢ V) :=
    hf.mono (prod_mono Subset.rfl hVΩ)
  have hboundV : ∃ C : ℝ, ∀ t > 0, ∀ z ∈ V, |f t z| ≤ C := by
    obtain ⟨C, hC⟩ := hbound
    exact ⟨C, fun t ht z hz => hC t ht z (hVΩ hz)⟩
  obtain ⟨r, hr, hrV, hjets⟩ := model_interior_jets_of_first_bound hdim Metric.isOpen_ball
    A₁ A₂ b K (hA₁.mono hVΩ) (hA₂.mono hVΩ) (hb.mono hVΩ) (hK.mono hVΩ)
    (fun z hz => hlin z (hVΩ hz)) k f hfV hboundV ⟨B, hB⟩
    (fun t ht z hz => hflow t ht z (hVΩ hz)) z₀ (Metric.mem_ball_self hR)
  exact ⟨r, hr, hrV.trans hVΩ, hjets⟩

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
