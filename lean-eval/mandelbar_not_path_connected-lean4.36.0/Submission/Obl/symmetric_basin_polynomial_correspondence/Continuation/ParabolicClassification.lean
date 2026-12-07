import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.PuncturedMonomial

open Set Filter Topology Function

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Schwarz equality excludes a nonidentity parabolic germ at an interior
fixed point of a disk self-map, in coordinates centered at that point. -/
theorem disk_self_map_eq_id_of_parabolic {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hm : MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (h0 : f 0 = 0) (hd : deriv f 0 = 1) :
    EqOn f id (Metric.ball 0 1) := by
  have hm' : MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rw [h0]
    exact fun _ hw => Metric.ball_subset_closedBall (hm hw)
  have he := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hf hm'
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
    (by simp [dslope_same, hd] : ‖dslope f 0 0‖ = (1 : ℝ) / 1)
  intro z hz
  simpa only [h0, sub_zero, zero_add, dslope_same, hd, smul_eq_mul, mul_one, id_eq] using he hz

/-- A polynomial with nonzero second derivative has degree at least two. -/
theorem polynomial_degree_two_le_of_second_deriv_ne_zero (H : Polynomial ℂ) {z : ℂ}
    (hjet : deriv (deriv (fun w => H.eval w)) z ≠ 0) : 2 ≤ H.natDegree := by
  by_contra h
  have hdd : H.derivative.derivative = 0 := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      (Polynomial.iterate_derivative_eq_zero (p := H) (by omega : H.natDegree < 2))
  apply hjet
  have hd : deriv (fun w => H.eval w) = fun w => H.derivative.eval w :=
    funext (fun w => (H.hasDerivAt (x := w)).deriv)
  rw [hd, (H.derivative.hasDerivAt (x := z)).deriv, hdd, Polynomial.eval_zero]

/-- A finite-valent entire map with nonzero second derivative is a
polynomial of degree at least two. -/
theorem entire_finite_valence_parabolic_polynomial {f : ℂ → ℂ} {z : ℂ}
    (hf : Differentiable ℂ f) (hne : ∃ w, f w ≠ f 0) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ), (∀ x ∈ s, f x = y) → s.card ≤ N)
    (hjet : deriv (deriv f) z ≠ 0) :
    ∃ H : Polynomial ℂ, 2 ≤ H.natDegree ∧ ∀ w : ℂ, f w = H.eval w := by
  obtain ⟨H, hH⟩ := entire_finite_valence_exists_polynomial hf hne hN
  refine ⟨H, polynomial_degree_two_le_of_second_deriv_ne_zero H (z := z) ?_, hH⟩
  simpa only [funext hH] using hjet

/-- The punctured plane cannot carry a finite-valent self-map with a
nonidentity parabolic germ. -/
theorem no_punctured_finite_valence_parabolic_map {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f ({0}ᶜ : Set ℂ)) (hf0 : ∀ w : ℂ, w ≠ 0 → f w ≠ 0)
    (hne : ∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ f s ≠ f t) {N : ℕ}
    (hN : ∀ (s : Finset ℂ) (y : ℂ),
      (∀ x ∈ s, x ≠ 0 ∧ f x = y) → s.card ≤ N)
    (hz : z ≠ 0) (hfix : f z = z) (hder : deriv f z = 1)
    (hjet : deriv (deriv f) z ≠ 0) : False := by
  have hid := punctured_finite_valence_eq_id_of_parabolic hf hf0 hne hN hz hfix hder
  have he : f =ᶠ[𝓝 z] id := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact hid w hw
  apply hjet
  rw [he.deriv.deriv_eq]
  simp

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
