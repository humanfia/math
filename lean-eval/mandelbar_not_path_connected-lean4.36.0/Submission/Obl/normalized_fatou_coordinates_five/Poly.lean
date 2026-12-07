import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

/-!
# Polynomial form of `f_c^5` and `f_c^10`

`f_c^5 = conj ∘ Q` for a polynomial `Q`, so `f_c^10 = Q̄ ∘ Q` where `Q̄ = Q.map conj`.
At a fixed point `z` of `f_c^5` (`Q z = conj z`) the first two derivatives of `f_c^10` are
expressed through those of `Q`, and `Q` has a Taylor expansion of order three at `z`.
-/

open Polynomial Filter Topology
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.normalized_fatou_coordinates_five

theorem exists_Q (c : ℂ) : ∃ Q : ℂ[X], ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w) := by
  refine ⟨(X ^ 2 + C (conj c)).comp
    (((X ^ 2 + C (conj c)) ^ 2 + C c).comp ((X ^ 2 + C (conj c)) ^ 2 + C c)), fun w => ?_⟩
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, Tantibar]
  simp only [eval_comp, eval_add, eval_pow, eval_X, eval_C, map_add, map_pow, Complex.conj_conj]

theorem iterate_ten_eq {c : ℂ} {Q : ℂ[X]}
    (hQ : ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w)) :
    (Tantibar c)^[10] = fun w => ((Q.map (starRingEnd ℂ)).comp Q).eval w := by
  funext w
  rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hQ, hQ, eval_comp, eval_map,
    ← eval₂_at_apply, Complex.conj_conj]

private theorem eval_map_conj_conj (P : ℂ[X]) (w : ℂ) :
    (P.map (starRingEnd ℂ)).eval (conj w) = conj (P.eval w) := by
  rw [eval_map, eval₂_at_apply]

theorem deriv_iterate_ten {c z : ℂ} {Q : ℂ[X]}
    (hQ : ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w)) (hz : Q.eval z = conj z) :
    deriv ((Tantibar c)^[10]) z = Q.derivative.eval z * conj (Q.derivative.eval z) := by
  rw [iterate_ten_eq hQ, Polynomial.deriv, derivative_comp, derivative_map, eval_mul, eval_comp,
    hz, eval_map_conj_conj, mul_comm]

theorem deriv_deriv_iterate_ten {c z : ℂ} {Q : ℂ[X]}
    (hQ : ∀ w : ℂ, (Tantibar c)^[5] w = conj (Q.eval w)) (hz : Q.eval z = conj z) :
    deriv (deriv ((Tantibar c)^[10])) z =
      Q.derivative.derivative.eval z * conj (Q.derivative.eval z) +
        Q.derivative.eval z ^ 2 * conj (Q.derivative.derivative.eval z) := by
  have h1 : deriv ((Tantibar c)^[10]) =
      fun w => ((Q.map (starRingEnd ℂ)).comp Q).derivative.eval w := by
    funext w
    rw [iterate_ten_eq hQ, Polynomial.deriv]
  rw [h1, Polynomial.deriv, derivative_comp, derivative_mul, derivative_comp, derivative_map,
    derivative_map]
  simp only [eval_add, eval_mul, eval_comp, hz, eval_map_conj_conj]
  ring

/-- The second Taylor coefficient is half the second derivative. -/
private theorem taylor_coeff_two (Q : ℂ[X]) (z : ℂ) :
    (taylor z Q).coeff 2 = Q.derivative.derivative.eval z / 2 := by
  have h := congrArg (fun f => f Q) (factorial_smul_hasseDeriv (R := ℂ) (k := 2))
  simp only [LinearMap.smul_apply, Function.iterate_succ, Function.iterate_zero,
    Function.comp_apply, id] at h
  rw [taylor_coeff, ← h]
  simp

/-- Taylor expansion of order three with a quartic remainder on the unit disc. -/
theorem taylor_bound (Q : ℂ[X]) (z : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℂ, ‖h‖ ≤ 1 →
      ‖Q.eval (z + h) - (Q.eval z + Q.derivative.eval z * h +
        Q.derivative.derivative.eval z / 2 * h ^ 2 + (taylor z Q).coeff 3 * h ^ 3)‖ ≤
        K * ‖h‖ ^ 4 := by
  set p := taylor z Q with hp
  set N := p.natDegree + 5 with hN
  refine ⟨∑ i ∈ Finset.range N, ‖p.coeff i‖, Finset.sum_nonneg (fun i _ => norm_nonneg _),
    fun h hh => ?_⟩
  have hev : Q.eval (z + h) = ∑ i ∈ Finset.range N, p.coeff i * h ^ i := by
    rw [add_comm, ← taylor_eval, ← hp, eval_eq_sum_range' (n := N) (by omega)]
  have hsplit : ∑ i ∈ Finset.range N, p.coeff i * h ^ i =
      ∑ i ∈ Finset.range 4, p.coeff i * h ^ i + ∑ i ∈ Finset.Ico 4 N, p.coeff i * h ^ i := by
    rw [Finset.sum_range_add_sum_Ico _ (by omega)]
  have hfirst : ∑ i ∈ Finset.range 4, p.coeff i * h ^ i = Q.eval z + Q.derivative.eval z * h +
      Q.derivative.derivative.eval z / 2 * h ^ 2 + p.coeff 3 * h ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hp, taylor_coeff_zero,
      taylor_coeff_one, taylor_coeff_two]
    ring
  rw [hev, hsplit, ← hfirst, add_sub_cancel_left]
  calc ‖∑ i ∈ Finset.Ico 4 N, p.coeff i * h ^ i‖
      ≤ ∑ i ∈ Finset.Ico 4 N, ‖p.coeff i * h ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Ico 4 N, ‖p.coeff i‖ * ‖h‖ ^ 4 := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [norm_mul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact pow_le_pow_of_le_one (norm_nonneg _) hh (Finset.mem_Ico.mp hi).1
    _ = (∑ i ∈ Finset.Ico 4 N, ‖p.coeff i‖) * ‖h‖ ^ 4 := by rw [Finset.sum_mul]
    _ ≤ (∑ i ∈ Finset.range N, ‖p.coeff i‖) * ‖h‖ ^ 4 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => norm_nonneg _)
        intro i hi
        simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
        exact hi.2

end Submission.Obl.normalized_fatou_coordinates_five
