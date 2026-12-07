import Submission.Obl.Quartic__randomized_totalization.FiniteLaw

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open Submission.Obl.Quartic__randomized_totalization

/-- A union bound for the retained address registers; independence is unnecessary. -/
theorem correct_address_mass {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (μ : Law Ω) (output : Ω → ι → Bool) (s : ι → Bool) (δ : ℝ)
    (herr : ∀ h, μ.expect (fun z => indicator (output z h ≠ s h)) ≤ δ) :
    1 - (Fintype.card ι : ℝ) * δ ≤
      μ.expect (fun z => indicator (output z = s)) := by
  classical
  have hcomp : ∀ z,
      indicator (output z = s) = 1 - indicator (∃ h, output z h ≠ s h) := by
    intro z
    by_cases h : output z = s
    · simp [h]
    · have he : ∃ h, output z h ≠ s h := by
        by_contra hn
        push Not at hn
        exact h (funext hn)
      simp [indicator, h, he]
  simp_rw [hcomp]
  rw [μ.expect_sub, μ.expect_const]
  have h := μ.expect_mono (fun z => indicator_exists_le_sum (fun h => output z h ≠ s h))
  rw [μ.expect_sum] at h
  have hs : (∑ h, μ.expect (fun z => indicator (output z h ≠ s h))) ≤
      (Fintype.card ι : ℝ) * δ := by
    calc
      _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum (fun h _ => herr h)
      _ = _ := by simp
  linarith

/-- A fresh conditional verifier accepts with the average of its branch probabilities.
Its completeness follows from the mass of one correct decoded address. -/
theorem verification_expect_complete {Ω σ : Type*} [Fintype Ω]
    (μ : Law Ω) (output : Ω → σ) (s : σ) (prob : σ → ℝ)
    (hprob : ∀ u, 0 ≤ prob u) (hyes : prob s = 1) :
    μ.expect (fun z => indicator (output z = s)) ≤
      μ.expect (fun z => prob (output z)) := by
  apply μ.expect_mono
  intro z
  by_cases hz : output z = s
  · simp [indicator, hz, hyes]
  · simpa [indicator, hz] using hprob (output z)

/-- On a nonwinner every proposed address has the same soundness bound. -/
theorem verification_expect_sound {Ω σ : Type*} [Fintype Ω]
    (μ : Law Ω) (output : Ω → σ) (prob : σ → ℝ) (ε : ℝ)
    (hno : ∀ u, prob u ≤ ε) : μ.expect (fun z => prob (output z)) ≤ ε :=
  μ.expect_le_const (fun z => hno (output z))

end Submission.Obl.Quartic__addressed_candidate_verification
