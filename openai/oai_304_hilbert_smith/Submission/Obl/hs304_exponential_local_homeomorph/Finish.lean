import Submission.Obl.hs304_exponential_local_homeomorph.Chart
import Submission.Obl.hs304_exponential_local_homeomorph.Iteration
import Submission.Obl.hs304_exponential_local_homeomorph.Transfer
import Submission.Obl.hs304_exponential_local_homeomorph.Power

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]

/-- All chart and quantitative conclusions, from normalized power limits and inverse powers. -/
theorem exponential_chart_of_normalized_limits {l : GroupNorm G} {R C : ℝ} {k : ℕ}
    {γ : EuclideanSpace ℝ (Fin k) → ℝ → G}
    (hl : GaugeData l R C) (hγ : CurveData γ) (hlimits : NormalizedPowerLimits l) :
    ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) G) (a ρ : ℝ),
      0 ∈ e.source ∧ (∀ v ∈ e.source, e v = γ v 1) ∧ 0 < a ∧ 0 < ρ ∧
        ball 0 ρ ⊆ e.source ∧
          ∀ v w : EuclideanSpace ℝ (Fin k), ‖v‖ < ρ → ‖w‖ < ρ →
            a * ‖v - w‖ ≤ l ((γ v 1)⁻¹ * γ w 1) := by
  obtain ⟨c, r, hc, hr, hrad⟩ := exists_ray_lower hl hγ
  obtain ⟨K, ε, hK, hε, happ⟩ :=
    relative_approximation_of_normalized_limits hl.continuous hγ hlimits hc hr hrad
      (exists_inverse_power_bound hl)
  obtain ⟨δ, D, hδ, hD, hdef⟩ := Submission.hs304_exponential_trotter_defect l R C k γ
    ⟨hl.continuous, hl.small_balls, hl.radius_pos, hl.constant_ge_one, hl.escape, hl.commutator⟩
    ⟨hγ.continuous, hγ.add_time, hγ.zero_curve, hγ.smul_time, hγ.exhaustive, hγ.trotter⟩
  have hcont : Continuous (fun v => γ v 1) :=
    hγ.continuous.comp (continuous_id.prodMk continuous_const)
  have hsurj : ∀ r > 0, (fun v => γ v 1) '' ball 0 r ∈ nhds (1 : G) :=
    image_mem_nhds_of_approx l hl.continuous (fun v => γ v 1) hcont (hγ.zero_curve 1)
      hD hδ hK hε hdef happ
  obtain ⟨a, ρ, ha, hρ, hlower⟩ := exists_lower_lipschitz hl hγ
  obtain ⟨e, ρ', hzero, heq, hρ', hball, hlower'⟩ :=
    local_chart_of_surjectivity hγ ha hρ hlower (hsurj (ρ / 2) (half_pos hρ))
  exact ⟨e, a, ρ', hzero, heq, ha, hρ', hball, hlower'⟩

end Submission.Obl.hs304_exponential_local_homeomorph
