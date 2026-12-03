/-
Adapted from: here:o044
Finite packet credit and candidate laws, developed by session x0156.
-/

import Submission.Lib.BR3Transport

/-!
The faithful-aperture resampling in Section 11. The full old sample is kept,
and the new aperture is sampled using only its coarse cell. The joint law of
the cell and aperture is preserved exactly, including zero-probability cells.
-/

namespace Submission.Lib.BR3PacketCredit

open scoped BigOperators
open Submission.Lib.BR3Transport

/-- The conditional law of an old label given the coarse label. -/
noncomputable def resampleKernel
    {O P G : Type*} [Fintype O] [DecidableEq P] [DecidableEq G]
    (pi : O → ℝ) (coarse : O → P) (old : O → G) (p : P) (g : G) : ℝ :=
  fiberMass pi (fun o => (coarse o, old o)) (p, g) / fiberMass pi coarse p

/-- Adjoin a new label using the conditional kernel, while keeping the entire
old sample, including any incoming stochastic labels. -/
noncomputable def resampledLaw
    {O P G : Type*} [Fintype O] [DecidableEq P] [DecidableEq G]
    (pi : O → ℝ) (coarse : O → P) (old : O → G) (o : O) (g : G) : ℝ :=
  pi o * resampleKernel pi coarse old (coarse o) g

/-- Resampling preserves the old law and the `(coarse, label)` joint law.
The factorization records conditional independence of the new label from
the old sample, given the coarse label. Every positive new value occurred
under the old law in the same coarse cell. -/
theorem resampledLaw_spec
    {O P G : Type*} [Fintype O] [Fintype G] [DecidableEq P] [DecidableEq G]
    (pi : O → ℝ) (coarse : O → P) (old : O → G) (hpi : ∀ o, 0 ≤ pi o) :
    (∀ o g, 0 ≤ resampledLaw pi coarse old o g) ∧
    (∀ o, (∑ g, resampledLaw pi coarse old o g) = pi o) ∧
    (∀ p g,
      (∑ o, if coarse o = p then resampledLaw pi coarse old o g else 0) =
        fiberMass pi (fun o => (coarse o, old o)) (p, g)) ∧
    (∀ o g,
      resampledLaw pi coarse old o g * fiberMass pi coarse (coarse o) =
        pi o * fiberMass pi (fun o => (coarse o, old o)) (coarse o, g)) ∧
    (∀ o g, 0 < resampledLaw pi coarse old o g →
      ∃ o', 0 < pi o' ∧ coarse o' = coarse o ∧ old o' = g) := by
  classical
  let marginal : P → ℝ := fiberMass pi coarse
  let joint : P → G → ℝ := fun p g =>
    fiberMass pi (fun o => (coarse o, old o)) (p, g)
  have hmarg (p : P) : 0 ≤ marginal p := fiberMass_nonneg pi coarse hpi p
  have hjoint (p : P) (g : G) : 0 ≤ joint p g :=
    fiberMass_nonneg pi (fun o => (coarse o, old o)) hpi (p, g)
  have hsum (p : P) : (∑ g, joint p g) = marginal p := by
    dsimp [joint, marginal, fiberMass]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : coarse o = p
    · simp [Prod.mk.injEq, ho]
    · simp [Prod.mk.injEq, ho]
  have hsmall (p : P) (g : G) : joint p g ≤ marginal p := by
    rw [← hsum]
    exact Finset.single_le_sum (fun g _ => hjoint p g) (Finset.mem_univ g)
  have hrow (o : O) : (∑ g, resampledLaw pi coarse old o g) = pi o := by
    change (∑ g, pi o * (joint (coarse o) g / marginal (coarse o))) = pi o
    rw [← Finset.mul_sum, ← Finset.sum_div, hsum]
    by_cases hz : pi o = 0
    · simp [hz]
    have hpos : 0 < marginal (coarse o) :=
      (lt_of_le_of_ne (hpi o) (Ne.symm hz)).trans_le (le_fiberMass pi coarse hpi o)
    rw [div_self hpos.ne', mul_one]
  have hfactor (o : O) (g : G) :
      resampledLaw pi coarse old o g * marginal (coarse o) = pi o * joint (coarse o) g := by
    by_cases hz : pi o = 0
    · simp [resampledLaw, hz]
    have hpos : 0 < marginal (coarse o) :=
      (lt_of_le_of_ne (hpi o) (Ne.symm hz)).trans_le (le_fiberMass pi coarse hpi o)
    change pi o * (joint (coarse o) g / marginal (coarse o)) * marginal (coarse o) = _
    field_simp
  refine ⟨?_, hrow, ?_, hfactor, ?_⟩
  · intro o g
    exact mul_nonneg (hpi o) (div_nonneg (hjoint _ _) (hmarg _))
  · intro p g
    change (∑ o, if coarse o = p then pi o * (joint (coarse o) g / marginal (coarse o))
      else 0) = joint p g
    calc
      _ = (∑ o, if coarse o = p then pi o else 0) * (joint p g / marginal p) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro o _
        by_cases ho : coarse o = p <;> simp [ho]
      _ = marginal p * (joint p g / marginal p) := rfl
      _ = joint p g := by
        by_cases hz : marginal p = 0
        · have hjz : joint p g = 0 := le_antisymm (by simpa [hz] using hsmall p g) (hjoint p g)
          simp [hz, hjz]
        · field_simp
  · intro o g hpos
    have hpipos : 0 < pi o := by
      by_contra! hn
      have hz : pi o = 0 := le_antisymm hn (hpi o)
      simp [resampledLaw, hz] at hpos
    have hmpos : 0 < marginal (coarse o) := hpipos.trans_le (le_fiberMass pi coarse hpi o)
    have hprod := mul_pos hpos hmpos
    rw [hfactor] at hprod
    have hjpos : 0 < joint (coarse o) g := by
      by_contra! hn
      have := mul_nonpos_of_nonneg_of_nonpos (hpi o) hn
      linarith
    change 0 < ∑ o', if (coarse o', old o') = (coarse o, g) then pi o' else 0 at hjpos
    have hn : ∀ o' ∈ Finset.univ,
        0 ≤ if (coarse o', old o') = (coarse o, g) then pi o' else 0 := by
      intro o' _
      split_ifs
      · exact hpi o'
      · exact le_rfl
    obtain ⟨o', _, ho'⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp hjpos
    by_cases heq : (coarse o', old o') = (coarse o, g)
    · rw [if_pos heq] at ho'
      exact ⟨o', ho', congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · simp [heq] at ho'

end Submission.Lib.BR3PacketCredit
