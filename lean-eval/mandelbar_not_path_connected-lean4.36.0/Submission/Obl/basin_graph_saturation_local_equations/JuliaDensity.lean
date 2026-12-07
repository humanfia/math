import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Landing

/-!
# Late forward images of a disc around a Julia point are dense

If the late images `F^n (B(y, ρ))`, `n ≥ N`, of a disc around a point `y` of the Julia set avoided
a disc `B(a, ε)`, the functions `1 / (F^n - a)` would be bounded by `1 / ε` on `B(y, ρ)`, hence
uniformly Lipschitz at `y` (Schwarz lemma). But they stay away from `0` at `y`, whose orbit is
bounded, and tend to `0` along the orbit of an escaping point arbitrarily close to `y`.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- An escaping orbit of `F = T^10` leaves every disc at arbitrarily late times. -/
lemma IsBoettcher.exists_late_large (hb : IsBoettcher c b) {u : ℂ} (hu : Escapes c u)
    (R : ℝ) (N : ℕ) : ∃ n ≥ N, R < ‖((Tantibar c)^[10])^[n] u‖ := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hb.continuous_green.continuousOn
  have hg := hb.green_pos hu
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / green c b u) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max n N, le_max_right _ _, ?_⟩
  by_contra hle
  push Not at hle
  have hmem : ((Tantibar c)^[10])^[max n N] u ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]; exact hle
  have h1 := hC _ hmem
  rw [← iterate_mul, hb.green_iterate, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) hg.le)] at h1
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ (10 * max n N) :=
    pow_le_pow_right₀ (by norm_num) (by have := le_max_left n N; omega)
  have h3 : C < 2 ^ n * green c b u := by rwa [div_lt_iff₀ hg] at hn
  nlinarith

/-- **Density of late forward images** of any disc around a point of the Julia set. -/
theorem dense_forward_images_of_frontier (hb : IsBoettcher c b)
    (hF : Differentiable ℂ ((Tantibar c)^[10])) {y : ℂ} (hy : y ∈ frontier (filledJulia c))
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    Dense (⋃ n ∈ Ici N, ((Tantibar c)^[10])^[n] '' ball y ρ) := by
  set F := (Tantibar c)^[10] with hFdef
  intro a
  by_contra ha
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds ha)
  -- the late images avoid `B(a, ε)`
  have havoid : ∀ n ≥ N, ∀ w ∈ ball y ρ, ε ≤ ‖F^[n] w - a‖ := by
    intro n hn w hw
    by_contra hlt
    push Not at hlt
    have hm : F^[n] w ∈ ball a ε := by rw [mem_ball, dist_eq_norm]; exact hlt
    exact hball hm (subset_closure (mem_iUnion₂.mpr ⟨n, hn, w, hw, rfl⟩))
  have hyK : y ∈ filledJulia c :=
    (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c).frontier_subset hy
  obtain ⟨RK, hRK⟩ :=
    (Submission.Obl.parabolic_basin_jordan_boundary.isCompact_filledJulia c).isBounded.subset_closedBall
      (0 : ℂ)
  have hRK0 : 0 ≤ RK := by
    have := hRK hyK
    rw [mem_closedBall, dist_zero_right] at this
    exact (norm_nonneg _).trans this
  set D : ℝ := RK + ‖a‖ + 1 with hD
  have hDpos : 0 < D := by positivity
  set c0 : ℝ := 1 / D with hc0
  have hc0pos : 0 < c0 := by positivity
  -- an escaping point very close to `y`
  have hycl : y ∈ closure (filledJulia c)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hy; exact hy.2
  set δ : ℝ := min ρ (c0 * ε * ρ / 4) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨u, hu, hyu⟩ := Metric.mem_closure_iff.mp hycl δ hδpos
  have huy : dist u y < δ := by rw [dist_comm]; exact hyu
  have hu_ball : u ∈ ball y ρ := mem_ball.mpr (lt_of_lt_of_le huy (min_le_left _ _))
  have hu_esc : Escapes c u := by
    by_contra h
    exact hu (Submission.Obl.basin_graph_saturation_local_equations.mem_filledJulia_iff.mpr h)
  obtain ⟨n, hn, hlarge⟩ := hb.exists_late_large hu_esc (‖a‖ + 2 / c0) N
  -- `g = 1 / (F^n - a)` on the disc
  set g : ℂ → ℂ := fun w => (F^[n] w - a)⁻¹ with hg
  have hne : ∀ w ∈ ball y ρ, F^[n] w - a ≠ 0 := fun w hw h => by
    have := havoid n hn w hw
    rw [h, norm_zero] at this
    linarith
  have hgd : DifferentiableOn ℂ g (ball y ρ) := fun w hw =>
    (((hF.iterate n).differentiableAt.sub_const a).inv (hne w hw)).differentiableWithinAt
  have hgb : ∀ w ∈ ball y ρ, ‖g w‖ ≤ 1 / ε := by
    intro w hw
    simp only [hg, norm_inv]
    rw [one_div]
    exact inv_anti₀ hε (havoid n hn w hw)
  have hmaps : MapsTo g (ball y ρ) (closedBall (g y) (2 / ε)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm]
    calc ‖g w - g y‖ ≤ ‖g w‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ 1 / ε + 1 / ε := add_le_add (hgb w hw) (hgb y (mem_ball_self hρ))
      _ = 2 / ε := by ring
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hgd hmaps hu_ball
  -- the value at `y` is not small
  have hFy : ‖F^[n] y‖ ≤ RK := by
    have hmem : F^[n] y ∈ filledJulia c := by
      rw [hFdef, ← iterate_mul]
      exact (Submission.Obl.parabolic_basin_jordan_boundary.iterate_mem_filledJulia_iff
        c y (10 * n)).mpr hyK
    have := hRK hmem
    rwa [mem_closedBall, dist_zero_right] at this
  have hgy : c0 < ‖g y‖ := by
    simp only [hg, norm_inv]
    have hpos : 0 < ‖F^[n] y - a‖ := norm_pos_iff.mpr (hne y (mem_ball_self hρ))
    have hle : ‖F^[n] y - a‖ < D := by
      have := norm_sub_le (F^[n] y) a
      rw [hD]; linarith
    rw [hc0, one_div]
    exact inv_strictAnti₀ hpos hle
  -- the value at `u` is small
  have hgu : ‖g u‖ < c0 / 2 := by
    simp only [hg, norm_inv]
    have h1 : 2 / c0 < ‖F^[n] u - a‖ := by
      have := norm_sub_norm_le (F^[n] u) a
      linarith
    have h2 : (‖F^[n] u - a‖)⁻¹ < (2 / c0)⁻¹ := inv_strictAnti₀ (by positivity) h1
    rw [inv_div] at h2
    linarith
  have hdist : dist (g u) (g y) ≤ c0 / 2 := by
    refine hschwarz.trans ?_
    have hδ' : dist u y ≤ c0 * ε * ρ / 4 := huy.le.trans (min_le_right _ _)
    calc 2 / ε / ρ * dist u y ≤ 2 / ε / ρ * (c0 * ε * ρ / 4) :=
          mul_le_mul_of_nonneg_left hδ' (by positivity)
      _ = c0 / 2 := by field_simp; ring
  have := norm_le_norm_add_norm_sub' (g y) (g u)
  rw [← dist_eq_norm, dist_comm] at this
  linarith

end Submission.Obl.basin_graph_saturation_local_equations
