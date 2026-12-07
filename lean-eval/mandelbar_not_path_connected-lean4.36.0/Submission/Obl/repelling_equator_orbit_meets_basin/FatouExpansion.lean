import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.CountableTube
import Submission.Obl.parabolic_basin_jordan_boundary.ExpansionAwayCycle
import Submission.Obl.parabolic_basin_covering_of_jordan.InverseBranches

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_basin_jordan_boundary parabolic_basin_covering_of_jordan

/-- Cauchy's estimate bounds all even-iterate derivatives at an interior point. -/
lemma interior_even_derivatives_bounded {c w : ℂ} (hw : w ∈ interior (filledJulia c)) :
    ∃ M : ℝ, ∀ n : ℕ, ‖deriv ((Tantibar c)^[2 * n]) w‖ ≤ M := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  refine ⟨(‖c‖ + 2) / (r / 2), fun n => ?_⟩
  have hd : Differentiable ℂ ((Tantibar c)^[2 * n]) := by
    convert (evenPolynomial c n).differentiable using 1
    exact (funext (eval_evenPolynomial c n)).symm
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) hd.diffContOnCl
  intro v hv
  apply norm_le_of_mem_filledJulia
  apply iterate_mem_filledJulia
  apply interior_subset (hball ?_)
  rw [mem_ball, mem_sphere] at *
  linarith

/-- An orbit of a Fatou point can only accumulate on the closed critical orbit
when that closed orbit is countable. -/
lemma interior_even_cluster_postcritical {c w q : ℂ} {ν : ℕ → ℕ}
    (hP : (closure (criticalTail c)).Countable)
    (hw : w ∈ interior (filledJulia c)) (hν : Tendsto ν atTop atTop)
    (hq : Tendsto (fun n => (Tantibar c)^[2 * ν n] w) atTop (𝓝 q)) :
    q ∈ closure (criticalTail c) := by
  by_contra hqP
  obtain ⟨D, hDo, hDc, hDb, hqD, hDP, v, hvD, hv⟩ :=
    convex_tube_avoiding_countable hP isClosed_closure hqP (‖c‖ + 2)
  have hout : (D ∩ (filledJulia c)ᶜ).Nonempty :=
    ⟨v, hvD, fun hvK => (not_lt_of_ge (norm_le_of_mem_filledJulia hvK)) hv⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hDo q hqD
  have hED : closedBall q (r / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ := interior_even_derivatives_bounded hw
  have hpos : 0 < |M| + 1 := by positivity
  obtain ⟨N, hN⟩ := inverse_branches_deriv_uniformly_shrink hDo hDc.isPreconnected hDb
    hout (isCompact_closedBall q (r / 2)) hED (one_div_pos.mpr hpos)
  have hnear := hq.eventually (ball_mem_nhds q (half_pos hr))
  obtain ⟨j, hjN, hjq⟩ := ((hν.eventually (eventually_ge_atTop N)).and hnear).exists
  let a := (Tantibar c)^[2 * ν j] w
  have ha : a ∈ closedBall q (r / 2) := ball_subset_closedBall hjq
  obtain ⟨g, hga, hgd, hgi⟩ := polynomial_inverse_on_convex hDo hDc (hED ha)
    (eval_evenPolynomial c (ν j) w) (by
      intro x hx hc
      exact disjoint_left.mp hDP hx
        (subset_closure (critical_evenPolynomial_value_mem_criticalTail hc)))
  have hgi' : ∀ x ∈ D, (Tantibar c)^[2 * ν j] (g x) = x := by
    simpa only [eval_evenPolynomial] using hgi
  have hsmall := hN (ν j) hjN g hgd hgi' a ha
  have hprod := deriv_even_iterate_mul_deriv_inverse (ν j) hDo (hED ha) hgd hga hgi'
  have heq : ‖deriv ((Tantibar c)^[2 * ν j]) w‖ * ‖deriv g a‖ = 1 := by
    rw [← norm_mul, hprod, norm_one]
  have hbound : ‖deriv ((Tantibar c)^[2 * ν j]) w‖ ≤ |M| + 1 :=
    (hM _).trans (by have := le_abs_self M; linarith)
  have hle := mul_le_mul_of_nonneg_right hbound (norm_nonneg (deriv g a))
  have hlt := mul_lt_mul_of_pos_left hsmall hpos
  have hcancel : (|M| + 1) * (1 / (|M| + 1)) = 1 := by field_simp
  rw [hcancel] at hlt
  linarith

lemma countable_postcritical_of_convergence {c z : ℂ}
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    (closure (criticalTail c)).Countable := by
  rw [closure_criticalTail ht]
  exact (countable_range _).union (finite_range _).countable

end Submission.Obl.repelling_equator_orbit_meets_basin
