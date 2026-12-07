import Submission.Port.RealIrreducible
import Submission.Obl.marked_germ_from_analytic_critical_arc.Reflection
import Submission.Obl.marked_germ_from_analytic_critical_arc.Dynamics

/-!
# A marked analytic conjugacy from a real critical tail

Reflect through the nonsingular analytic chart. The reflection agrees with complex
conjugation along the critical tail. The analytic identity theorem then gives
conjugacy of the tenth iterates, since the tail accumulates at the periodic point
without reaching it.
-/

open Filter Topology
open LeanEval.ComplexAnalysis
open Submission.Obl.marked_germ_from_analytic_critical_arc
open scoped ComplexConjugate

theorem Submission.marked_germ_from_analytic_critical_arc : ∀ (c z : ℂ) (σ : ℂ → ℂ), Function.Injective (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (n) (0)) → Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5) (z) = z → Filter.Tendsto (fun n : ℕ => Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) Filter.atTop (nhds z) → AnalyticAt ℂ σ z → deriv σ z ≠ 0 → Filter.Eventually (fun n : ℕ => (σ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) c)).im = 0) Filter.atTop → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ deriv h z ≠ 0 ∧ h z = starRingEnd ℂ z ∧ Filter.Eventually (fun w : ℂ => h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (10) (w)) = Nat.iterate (LeanEval.ComplexAnalysis.Tantibar (starRingEnd ℂ c)) (10) (h w)) (nhds z) ∧ (∃ N : ℕ, ∀ n : ℕ, N ≤ n → h (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c)) = starRingEnd ℂ (Nat.iterate (LeanEval.ComplexAnalysis.Tantibar c) (5 * n) (c))) := by
  intro c z σ hi hz hu hσ hd hreal
  obtain ⟨h, hha, hhd, hhz, hmark⟩ := reflection_of_real_chart hσ hd hu hreal
  obtain ⟨N, hN⟩ := eventually_atTop.1 hmark
  refine ⟨h, hha, hhd, hhz, ?_, N, hN⟩
  have hleft : AnalyticAt ℂ (fun w => h ((Tantibar c)^[10] w)) z :=
    (show AnalyticAt ℂ h ((Tantibar c)^[10] z) by rw [return_fixed hz]; exact hha).comp
      (analyticAt_even_iterate c 5 z)
  have hright : AnalyticAt ℂ (fun w => (Tantibar (conj c))^[10] (h w)) z :=
    (analyticAt_even_iterate (conj c) 5 (h z)).comp hha
  apply (hleft.frequently_eq_iff_eventually_eq hright).mp
  have hpunctured : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝[≠] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall (critical_tail_ne_periodic hi hz)⟩
  apply hpunctured.frequently
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [return_critical_tail, hN (n + 2) (by omega), hN n hn]
  rw [← return_critical_tail, conj_iterate]
