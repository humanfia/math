import Submission.Obl.k4_scalar_grid_cartesian_field.CorePointwise

namespace Submission.Obl.k4_scalar_grid_cartesian_field

/-- The packaged and curried finite interpolation contracts are interchangeable. -/
theorem cartesian_core_of_packet_output {M : ℕ}
    (hcore : ∃ (C : ℝ) (q q₀ : ℕ), 0 < C ∧ ∀ p : CorePacket M,
      C * p.Λ ^ q₀ * p.εT ≤ 1 → p.Output C q) : CartesianCoreStatement M := by
  obtain ⟨C, q, q₀, hC, hc⟩ := hcore
  refine ⟨C, q, q₀, hC, ?_⟩
  intro N Λ h a y₀ εT rT B L ξ δv δs ρ θ ν π E S₀ A G
  intro hN hΛ hh hh_one ha ha_one hεT hξ hδv hδs hsmall
  intro fit_precision graph_precision layer_precision base_precision velocity_precision fine_precision separation_budget separation_small
  intro finite_ρ finite_θ sigma_ν probability_π measurable_E measurable_S₀ measurable_A subset_E
  intro subset_packet positive_mass original_density original_mass lower_graph_density upper_graph_density coefficient_bound base_bound
  intro hidden_layer graph_bound coarse_lists separation palette qualified base_ceiling
  exact hc {
    N := N, Λ := Λ, h := h
    a := a, y₀ := y₀, εT := εT
    rT := rT, B := B, L := L
    ξ := ξ, δv := δv, δs := δs
    ρ := ρ, θ := θ, ν := ν
    π := π, E := E, S₀ := S₀
    A := A, G := G, hN := hN
    hΛ := hΛ, hh := hh, hh_one := hh_one
    ha := ha, ha_one := ha_one, hεT := hεT
    hξ := hξ, hδv := hδv, hδs := hδs
    fit_precision := fit_precision, graph_precision := graph_precision, layer_precision := layer_precision
    base_precision := base_precision, velocity_precision := velocity_precision, fine_precision := fine_precision
    separation_budget := separation_budget, separation_small := separation_small, finite_ρ := finite_ρ
    finite_θ := finite_θ, sigma_ν := sigma_ν, probability_π := probability_π
    measurable_E := measurable_E, measurable_S₀ := measurable_S₀, measurable_A := measurable_A
    subset_E := subset_E, subset_packet := subset_packet, positive_mass := positive_mass
    original_density := original_density, original_mass := original_mass, lower_graph_density := lower_graph_density
    upper_graph_density := upper_graph_density, coefficient_bound := coefficient_bound, base_bound := base_bound
    hidden_layer := hidden_layer, graph_bound := graph_bound, coarse_lists := coarse_lists
    separation := separation, palette := palette, qualified := qualified
    base_ceiling := base_ceiling
  } hsmall

/-- The finite core proof only needs source-incidence fits with fixed polynomial losses.
The retained original mass and whole-block comparison are then automatic. -/
theorem cartesian_core_of_pointwise {M : ℕ}
    (hsource : ∃ (C : ℝ) (q q₀ : ℕ), 1 ≤ C ∧ ∀ p : CorePacket M,
      C * p.Λ ^ q₀ * p.εT ≤ 1 → p.PointwiseOutput C q) : CartesianCoreStatement M := by
  obtain ⟨C, q, q₀, hC, hc⟩ := hsource
  have hCp : 0 < C := by linarith
  have hterm : 0 ≤ (16 * ((2 * M : ℕ) + 2 : ℝ) * C) ^ (2 * M + 1) * C := by positivity
  have hbig : C ≤ coreWholeConstant M C := by unfold coreWholeConstant; linarith
  have hpositive : 0 < coreWholeConstant M C := hCp.trans_le hbig
  apply cartesian_core_of_packet_output
  refine ⟨coreWholeConstant M C, coreWholePower M q, q₀, hpositive, fun p hsmall => ?_⟩
  have hε : 0 ≤ p.εT := by rw [p.hεT]; exact Real.rpow_nonneg (by linarith [p.hN]) _
  have hΛ : 0 ≤ p.Λ := by linarith [p.hΛ]
  apply p.output_of_pointwise hC
  apply hc p
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbig (pow_nonneg hΛ q₀)) hε).trans hsmall

end Submission.Obl.k4_scalar_grid_cartesian_field
