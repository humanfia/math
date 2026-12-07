import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.BasinCrossing
import Submission.Obl.parabolic_basin_jordan_boundary.ContinuumExpansion

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_characteristic_component_properties parabolic_basin_jordan_boundary

/-- If the entire real equator were Julia, it could not contain any phase of
the marked parabolic cycle: an even forward image gives a regular crossing of
the characteristic attracting petal. -/
lemma real_julia_continuation_avoids_cycle {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hΨ : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hiΨ : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (he : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (starRingEnd ℂ ξ + 1 / 2))
    (hJulia : ∀ t : ℝ, repellingContinuation c Ψ R t ∈ frontier (filledJulia c)) :
    ∀ t : ℝ, repellingContinuation c Ψ R t ∉ markedCycle c z := by
  intro t htcycle
  obtain ⟨j, hj⟩ := htcycle
  let E := repellingContinuation c Ψ R
  have hzj : (Tantibar c)^[5] ((Tantibar c)^[j.val] z) = (Tantibar c)^[j.val] z := by
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hz]
  have hEd : deriv E (t : ℂ) ≠ 0 :=
    repellingContinuation_regular_over_limit hi hzj hΨ hiΨ he hj.symm
  let m : ℕ := 5 + 2 * j.val
  let p := evenPolynomial c m
  let H : ℂ → ℂ := fun w => p.eval (E w)
  have hHdiff : Differentiable ℂ H := p.differentiable.comp
    (repellingContinuation_differentiable hΨ he)
  have hHt : H t = z := by
    change p.eval (E t) = z
    rw [show E t = (Tantibar c)^[j.val] z from hj.symm, eval_evenPolynomial,
      ← iterate_add_apply, show 2 * m + j.val = 5 * (j.val + 2) by dsimp [m]; omega,
      Function.iterate_mul, IsFixedPt.iterate hz]
  have hpder : deriv p.eval (E t) ≠ 0 := by
    have heq : p.eval = (Tantibar c)^[2 * m] := funext (eval_evenPolynomial c m)
    rw [heq]
    exact deriv_even_iterate_ne_zero_on_frontier_filledJulia hi hz hd1 hd2 ht m _ (hJulia t)
  have hHd : deriv H (t : ℂ) ≠ 0 := by
    rw [show deriv H (t : ℂ) = deriv p.eval (E t) * deriv E (t : ℂ) from
      deriv_comp (t : ℂ) (p.differentiable _) ((repellingContinuation_differentiable hΨ he) _)]
    exact mul_ne_zero hpder hEd
  obtain ⟨x, hx⟩ := regular_real_curve_meets_characteristic hi hz hper hd1 hd2 ht
    (hHdiff _) hHt hHd
  have hxK : H x ∈ interior (filledJulia c) :=
    interior_mono (fun _ hw => mem_filledJulia_of_mem_basin hw)
      (connectedComponentIn_subset _ _ hx)
  have hxJ : H x ∈ frontier (filledJulia c) := by
    change (evenPolynomial c m).eval (E x) ∈ _
    rw [eval_evenPolynomial]
    exact (iterate_mem_frontier_filledJulia_iff c (E x) (2 * m)).mpr (hJulia x)
  exact hxJ.2 hxK

end Submission.Obl.repelling_equator_orbit_meets_basin
