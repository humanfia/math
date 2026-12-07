/-
Adapted from: here:o040
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteCoreMass.lean,
branch x0145 through f1e1d91f (OriginalFrameProducts from the same session).
Earlier attributions are retained below.
-/

import Submission.Lib.BR3FiniteCore.Products

namespace Submission.Lib.BR3OriginalMiddle

open Finset
open Submission.Lib.BR3FiniteCore (setMass fiberIn)
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

lemma finiteCore_setMass_eq_indicator (p : Ω → ℝ) (S : Finset Ω) :
    setMass p S = ∑ ω, if ω ∈ S then p ω else 0 := by
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rfl

/-- Pull a likelihood cut back to the original incidences. Several
incidences may have the same observed coordinate tuple. -/
theorem finiteCore_pullback_mass {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (x : Ω → S) (B : Finset S) :
    setMass p (univ.filter (fun ω => x ω ∈ B)) = ∑ s ∈ B, fiberIn p univ x s := by
  unfold setMass fiberIn
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : x ω ∈ B <;> simp [eq_comm, h]


/-- Original marginal weights have total mass at most one on every
finite set of values, even for an infinite observation alphabet. -/
theorem finiteCore_marginal_sum_le {S : Type*} [DecidableEq S]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) (x : Ω → S) (B : Finset S) :
    (∑ s ∈ B, fiberIn p univ x s) ≤ 1 := by
  unfold fiberIn
  simp_rw [sum_filter]
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun ω _ => ?_)) hp1.le
  by_cases h : x ω ∈ B
  · simp [eq_comm, h]
  · simpa [eq_comm, h] using hp ω

/-- Two pulled-back exceptional events are charged on the original law. -/
theorem finiteCore_delete_two_events (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (H : Finset Ω)
    (bad₁ bad₂ : Ω → Prop) [DecidablePred bad₁] [DecidablePred bad₂] :
    setMass p H - setMass p (H.filter (fun ω => ¬bad₁ ω ∧ ¬bad₂ ω)) ≤
      setMass p (univ.filter bad₁) + setMass p (univ.filter bad₂) := by
  simp only [finiteCore_setMass_eq_indicator, mem_filter, mem_univ, true_and]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  by_cases hH : ω ∈ H <;> by_cases h₁ : bad₁ ω <;> by_cases h₂ : bad₂ ω <;>
    simp only [hH, h₁, h₂, not_true_eq_false, not_false_eq_true, and_true, true_and, and_false,
      false_and, ite_true, ite_false] <;> linarith only [hp ω]

end Submission.Lib.BR3OriginalMiddle
