/-
Adapted from: here:o063
Finite kernel extensions preserving the complete original sample.
Written in this workspace.
-/

import Submission.Lib.BR3Transport

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport

/-- Adjoin an independently chosen finite observation using only a fixed
base value, retaining the entire original sample. The new joint law of the
base and observation is supplied explicitly. -/
noncomputable def adjoinedKernelLaw {O B D : Type*} [Fintype O] [DecidableEq B]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ) (o : O) (d : D) : ℝ :=
  p o * (q (base o) d / fiberMass p base (base o))

/-- Exact preservation of the original law and the prescribed incoming
observation law. Thus all later labels and the original time are retained. -/
theorem adjoinedKernelLaw_spec {O B D : Type*} [Fintype O] [Fintype D]
    [DecidableEq B] (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b) :
    (∀ o d, 0 ≤ adjoinedKernelLaw p base q o d) ∧
    (∀ o, ∑ d, adjoinedKernelLaw p base q o d = p o) ∧
    (∀ b d, (∑ o, if base o = b then adjoinedKernelLaw p base q o d else 0) = q b d) ∧
    (∀ o d, adjoinedKernelLaw p base q o d * fiberMass p base (base o) = p o * q (base o) d) ∧
    (∀ o d, 0 < adjoinedKernelLaw p base q o d → 0 < p o ∧ 0 < q (base o) d) := by
  classical
  have hμ (b : B) : 0 ≤ fiberMass p base b := fiberMass_nonneg p base hp b
  have hqle (b : B) (d : D) : q b d ≤ fiberMass p base b := by
    rw [← hrow b]
    exact single_le_sum (fun e _ => hq b e) (mem_univ d)
  have hpzero (o : O) (hz : fiberMass p base (base o) = 0) : p o = 0 :=
    le_antisymm (by simpa only [hz] using le_fiberMass p base hp o) (hp o)
  refine ⟨fun o d => mul_nonneg (hp o) (div_nonneg (hq _ _) (hμ _)), ?_, ?_, ?_, ?_⟩
  · intro o
    unfold adjoinedKernelLaw
    rw [← mul_sum, ← sum_div, hrow]
    by_cases hz : fiberMass p base (base o) = 0
    · simp [hz, hpzero o hz]
    · rw [div_self hz, mul_one]
  · intro b d
    calc
      (∑ o, if base o = b then adjoinedKernelLaw p base q o d else 0) =
          fiberMass p base b * (q b d / fiberMass p base b) := by
        unfold fiberMass
        rw [sum_mul]
        apply sum_congr rfl
        intro o _
        by_cases ho : base o = b <;> simp [adjoinedKernelLaw, ho, fiberMass]
      _ = q b d := by
        by_cases hz : fiberMass p base b = 0
        · have hqzero : q b d = 0 := le_antisymm (by simpa [hz] using hqle b d) (hq b d)
          simp [hz, hqzero]
        · exact mul_div_cancel₀ _ hz
  · intro o d
    by_cases hz : fiberMass p base (base o) = 0
    · simp [adjoinedKernelLaw, hz, hpzero o hz]
    · unfold adjoinedKernelLaw
      field_simp
  · intro o d hpos
    have hp' : 0 < p o := by
      by_contra! hn
      have hz : p o = 0 := le_antisymm hn (hp o)
      simp [adjoinedKernelLaw, hz] at hpos
    have hden : 0 < fiberMass p base (base o) :=
      hp'.trans_le (le_fiberMass p base hp o)
    have hq' : 0 < q (base o) d := by
      have hh : 0 < q (base o) d / fiberMass p base (base o) :=
        pos_of_mul_pos_right hpos (hp o)
      by_contra! hn
      exact (not_le_of_gt hh) (div_nonpos_of_nonpos_of_nonneg hn hden.le)
    exact ⟨hp', hq'⟩

/-- Any retained observable of the original sample is conditionally
independent of the adjoined observation over the prescribed base. -/
theorem adjoinedKernelLaw_factorization {O B D S : Type*} [Fintype O] [Fintype D]
    [DecidableEq B] [DecidableEq S]
    (p : O → ℝ) (base : O → B) (q : B → D → ℝ)
    (hp : ∀ o, 0 ≤ p o) (hq : ∀ b d, 0 ≤ q b d)
    (hrow : ∀ b, ∑ d, q b d = fiberMass p base b)
    (X : O → S) (s : S) (b : B) (d : D) :
    (∑ o, if X o = s ∧ base o = b then adjoinedKernelLaw p base q o d else 0) *
        fiberMass p base b =
      (∑ o, if X o = s ∧ base o = b then p o else 0) * q b d := by
  classical
  have hfactor := (adjoinedKernelLaw_spec p base q hp hq hrow).2.2.2.1
  rw [sum_mul, sum_mul]
  apply sum_congr rfl
  intro o _
  by_cases ho : X o = s ∧ base o = b
  · simp only [ite_eq_left ho]
    simpa only [ho.2] using hfactor o d
  · simp only [ite_eq_right ho, zero_mul]

end Submission.Lib.BR3RootSupremum
