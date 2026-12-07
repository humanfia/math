/-
Adapted from: here:o044
Finite packet credit and candidate laws, developed by session x0156.
-/

import Mathlib

/-!
The uniform candidate extension from Section 11. The full endpoint sample is
retained as a coordinate, so stochastic incoming labels need not be recovered
from its geometric observation.
-/

namespace Submission.Lib.BR3PacketCredit

open scoped BigOperators

/-- Adjoin to an endpoint sample a uniformly chosen member of its candidate
set. The endpoint sample may already contain arbitrary stochastic tags. -/
noncomputable def uniformCandidateLaw
    {O T Q : Type*} [DecidableEq T]
    (pi : O → ℝ) (query : O → Q) (candidates : Q → Finset T)
    (o : O) (t : T) : ℝ :=
  if t ∈ candidates (query o) then pi o / (candidates (query o)).card else 0

/-- The candidate extension is nonnegative and preserves the full endpoint
law and every endpoint observable. Its joint `(query, atom)` marginal is the
query marginal times the uniform candidate kernel, including zero fibers. -/
theorem uniformCandidateLaw_spec
    {O T Q : Type*} [Fintype O] [Fintype T] [DecidableEq T] [DecidableEq Q]
    (pi : O → ℝ) (query : O → Q) (candidates : Q → Finset T)
    (hpi : ∀ o, 0 ≤ pi o) (hprob : (∑ o, pi o) = 1)
    (hne : ∀ o, 0 < pi o → (candidates (query o)).Nonempty) :
    (∀ o t, 0 ≤ uniformCandidateLaw pi query candidates o t) ∧
    (∀ o, (∑ t, uniformCandidateLaw pi query candidates o t) = pi o) ∧
    ((∑ o, ∑ t, uniformCandidateLaw pi query candidates o t) = 1) ∧
    (∀ F : O → ℝ,
      (∑ o, ∑ t, uniformCandidateLaw pi query candidates o t * F o) =
        ∑ o, pi o * F o) ∧
    (∀ q t,
      (∑ o, if query o = q then uniformCandidateLaw pi query candidates o t else 0) =
        if t ∈ candidates q then
          (∑ o, if query o = q then pi o else 0) / (candidates q).card else 0) := by
  classical
  have hrow (o : O) : (∑ t, uniformCandidateLaw pi query candidates o t) = pi o := by
    by_cases hz : pi o = 0
    · simp [uniformCandidateLaw, hz]
    have hp : 0 < pi o := lt_of_le_of_ne (hpi o) (Ne.symm hz)
    have hcard : ((candidates (query o)).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (hne o hp).card_pos).ne'
    simp only [uniformCandidateLaw]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    field_simp
  refine ⟨?_, hrow, ?_, ?_, ?_⟩
  · intro o t
    unfold uniformCandidateLaw
    split_ifs
    · exact div_nonneg (hpi o) (Nat.cast_nonneg _)
    · exact le_rfl
  · simp_rw [hrow]
    exact hprob
  · intro F
    simp_rw [← Finset.sum_mul, hrow]
  · intro q t
    by_cases ht : t ∈ candidates q
    · simp only [if_pos ht]
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro o _
      by_cases ho : query o = q
      · simp [uniformCandidateLaw, ho, ht]
      · simp [ho]
    · simp only [if_neg ht]
      apply Finset.sum_eq_zero
      intro o _
      by_cases ho : query o = q
      · simp [uniformCandidateLaw, ho, ht]
      · simp [ho]

end Submission.Lib.BR3PacketCredit
