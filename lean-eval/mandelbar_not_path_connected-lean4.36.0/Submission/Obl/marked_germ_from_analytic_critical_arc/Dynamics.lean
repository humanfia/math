import Submission.Port.RealIrreducible
import Submission.Seed.Mandelbar.SecondIterate

open Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.marked_germ_from_analytic_critical_arc

/-- The even iterates are analytic, since the second iterate is a polynomial. -/
theorem analyticAt_even_iterate (c : ℂ) (n : ℕ) (z : ℂ) :
    AnalyticAt ℂ ((Tantibar c)^[2 * n]) z := by
  rw [Submission.Seed.Mandelbar.iterate_two_mul]
  induction n generalizing z with
  | zero => exact analyticAt_id
  | succ n ih =>
    rw [iterate_succ]
    exact (ih _).comp
      (AnalyticOnNhd.eval_polynomial (Submission.Seed.Mandelbar.secondIterate c) z (Set.mem_univ z))

/-- Ordinary conjugation intertwines all corresponding iterates. -/
theorem conj_iterate (c w : ℂ) (n : ℕ) :
    conj ((Tantibar c)^[n] w) = (Tantibar (conj c))^[n] (conj w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply',
      ← Submission.Seed.Mandelbar.tantibar_conj, ih]

/-- The tail beginning at the critical value is part of the critical orbit. -/
theorem critical_value_iterate (c : ℂ) (n : ℕ) :
    (Tantibar c)^[n] c = (Tantibar c)^[n + 1] 0 := by
  rw [iterate_succ_apply]
  simp only [Tantibar, map_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]

/-- An injective critical orbit never reaches a periodic point. -/
theorem critical_tail_ne_periodic {c z : ℂ}
    (hi : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hz : (Tantibar c)^[5] z = z) (n : ℕ) :
    (Tantibar c)^[5 * n] c ≠ z := by
  intro hn
  have heq : (Tantibar c)^[5 + (5 * n + 1)] 0 = (Tantibar c)^[5 * n + 1] 0 := by
    rw [iterate_add_apply, ← critical_value_iterate, hn, hz]
  have hindices := hi heq
  omega

/-- Applying the tenth iterate moves the five-step tail forward by two terms. -/
theorem return_critical_tail (c : ℂ) (n : ℕ) :
    (Tantibar c)^[10] ((Tantibar c)^[5 * n] c) = (Tantibar c)^[5 * (n + 2)] c := by
  rw [← iterate_add_apply]
  congr 1
  omega

/-- A period-five point is fixed by the tenth iterate. -/
theorem return_fixed {c z : ℂ} (hz : (Tantibar c)^[5] z = z) :
    (Tantibar c)^[10] z = z := by
  change (Tantibar c)^[5 + 5] z = z
  rw [iterate_add_apply, hz, hz]

end Submission.Obl.marked_germ_from_analytic_critical_arc
