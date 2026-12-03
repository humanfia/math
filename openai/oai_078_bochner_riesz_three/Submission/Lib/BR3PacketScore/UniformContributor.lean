/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3PacketCredit.CandidateLaw
import Submission.Lib.BR3PacketFinite.Information

/-!
# Entropy of a uniformly chosen contributor (Sections 9 and 10)

In the contributor calculation a contributor `T` is chosen uniformly in a finite
candidate set `𝒯_Z`, independently of everything else given the coarse query
`Z`.  With x0156's accepted `uniformCandidateLaw` (BR3PacketCredit) on the
sample space `O × T`, both conditional entropies are the mean log-count:

  `H(T | Z) = H(T | O) = ∑_o π(o) log #𝒯_{Z(o)}`.

The second equality is the conditional-independence input
`H(T | Z, D) = H(T | Z)` of `contributor_score_le` whenever `O` records `(Z, D)`.
-/

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information Submission.Lib.BR3PacketCredit

namespace Submission.Lib.BR3PacketScore

variable {O T Q : Type*} [Fintype O] [Fintype T] [Fintype Q] [DecidableEq T] [DecidableEq Q]
  [MeasurableSpace O] [MeasurableSpace T] [MeasurableSpace Q]
  [MeasurableSingletonClass O] [MeasurableSingletonClass T] [MeasurableSingletonClass Q]

/-- **Uniform contributors.** Both `H(T | Z)` and `H(T | O)` equal the mean
log-size of the candidate sets. -/
theorem uniformCandidate_conditional (pi : O → ℝ) (query : O → Q) (candidates : Q → Finset T)
    (hpi : ∀ o, 0 ≤ pi o) (hprob : (∑ o, pi o) = 1)
    (hne : ∀ o, 0 < pi o → (candidates (query o)).Nonempty) :
    conditional (tableMeasure (fun x : O × T => uniformCandidateLaw pi query candidates x.1 x.2))
        (fun x => x.2) (fun x => query x.1) =
      ∑ o, pi o * Real.log ((candidates (query o)).card : ℝ) ∧
    conditional (tableMeasure (fun x : O × T => uniformCandidateLaw pi query candidates x.1 x.2))
        (fun x => x.2) (fun x => x.1) =
      ∑ o, pi o * Real.log ((candidates (query o)).card : ℝ) := by
  classical
  obtain ⟨hnn, hrow, hsum, havg, hjoint⟩ :=
    uniformCandidateLaw_spec pi query candidates hpi hprob hne
  set ν : O × T → ℝ := fun x => uniformCandidateLaw pi query candidates x.1 x.2 with hνdef
  have hν : ∀ x, 0 ≤ ν x := fun x => hnn x.1 x.2
  have hνsum : ∑ x, ν x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hsum
  -- on the support, the candidate is admissible and the query mass is positive
  have hsupp : ∀ x : O × T, 0 < ν x →
      x.2 ∈ candidates (query x.1) ∧ 0 < pi x.1 := by
    intro x hx
    simp only [hνdef, uniformCandidateLaw] at hx
    split_ifs at hx with hmem
    · refine ⟨hmem, ?_⟩
      by_contra hneg
      have : pi x.1 = 0 := le_antisymm (not_lt.mp hneg) (hpi x.1)
      rw [this, zero_div] at hx
      exact lt_irrefl 0 hx
    · exact absurd hx (lt_irrefl 0)
  -- the mean log-count, written on the sample space
  have hmean : ∑ x, ν x * Real.log ((candidates (query x.1)).card : ℝ) =
      ∑ o, pi o * Real.log ((candidates (query o)).card : ℝ) := by
    rw [Fintype.sum_prod_type]
    exact havg (fun o => Real.log ((candidates (query o)).card : ℝ))
  -- the query marginal
  set P : Q → ℝ := fun q => ∑ o, if query o = q then pi o else 0 with hPdef
  have hfibQ : ∀ q, fiberMass ν (fun x => query x.1) q = P q := by
    intro q
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro o _
    split_ifs with h
    · exact hrow o
    · simp
  have hfibTQ : ∀ t q, fiberMass ν (fun x => (x.2, query x.1)) (t, q) =
      if t ∈ candidates q then P q / (candidates q).card else 0 := by
    intro t q
    rw [← hjoint q t]
    unfold fiberMass
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro o _
    rw [Finset.sum_eq_single t]
    · simp only [Prod.mk.injEq, true_and, hνdef]
    · intro t' _ ht'
      simp [Prod.mk.injEq, ht']
    · simp
  have hfibO : ∀ o, fiberMass ν (fun x => x.1) o = pi o := by
    intro o
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · simpa using hrow o
    · intro o' _ ho'
      simp [ho']
    · simp
  have hfibTO : ∀ t o, fiberMass ν (fun x => (x.2, x.1)) (t, o) = ν (o, t) := by
    intro t o
    unfold fiberMass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ ht'
        simp [ht']
      · simp
    · intro o' _ ho'
      apply Finset.sum_eq_zero
      intro t' _
      simp [ho']
    · simp
  refine ⟨?_, ?_⟩
  · rw [conditional_table_eq_sum ν hν hνsum, ← hmean]
    apply Finset.sum_congr rfl
    intro x _
    rcases (hν x).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · obtain ⟨hmem, hpix⟩ := hsupp x hpos
      have hcard : (0 : ℝ) < (candidates (query x.1)).card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.2, hmem⟩)
      have hP : 0 < P (query x.1) := by
        have := fiber_mass_pos ν hν (fun x => query x.1) x hpos
        rwa [hfibQ] at this
      rw [hfibQ, hfibTQ, if_pos hmem, Real.log_div hP.ne' hcard.ne']
      ring
  · rw [conditional_table_eq_sum ν hν hνsum, ← hmean]
    apply Finset.sum_congr rfl
    intro x _
    rcases (hν x).eq_or_lt with h0 | hpos
    · rw [← h0]
      ring
    · obtain ⟨hmem, hpix⟩ := hsupp x hpos
      have hcard : (0 : ℝ) < (candidates (query x.1)).card :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x.2, hmem⟩)
      have hx : ν (x.1, x.2) = pi x.1 / (candidates (query x.1)).card := by
        simp [hνdef, uniformCandidateLaw, hmem]
      rw [hfibO, hfibTO, hx, Real.log_div hpix.ne' hcard.ne']
      ring

end Submission.Lib.BR3PacketScore
