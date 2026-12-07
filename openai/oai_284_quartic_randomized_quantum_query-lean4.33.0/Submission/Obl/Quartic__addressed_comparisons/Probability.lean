import Submission.Obl.Quartic__randomized_totalization.FiniteLaw
import Submission.Lib.QuarticCertificate.Comparison

set_option autoImplicit false

namespace Submission.Obl.Quartic__addressed_comparisons

open Submission.Obl.Quartic__randomized_totalization

/-- Union bound for simultaneously retained outputs; no independence is required. -/
theorem retained_outputs_correct {α ι : Type*} [Fintype α] [Fintype ι]
    (μ : Law α) (out : α → ι → Bool) (s : ι → Bool) (ε : ℝ)
    (h : ∀ i, μ.expect (fun a => indicator (out a i ≠ s i)) ≤ ε) :
    1 - (Fintype.card ι : ℝ) * ε ≤ μ.expect (fun a => indicator (out a = s)) := by
  classical
  have hbad : μ.expect (fun a => indicator (out a ≠ s)) ≤
      (Fintype.card ι : ℝ) * ε := by
    calc
      μ.expect (fun a => indicator (out a ≠ s)) ≤
          μ.expect (fun a => ∑ i, indicator (out a i ≠ s i)) := by
        apply μ.expect_mono
        intro a
        rw [Function.ne_iff]
        exact indicator_exists_le_sum _
      _ = ∑ i, μ.expect (fun a => indicator (out a i ≠ s i)) := μ.expect_sum _
      _ ≤ ∑ _ : ι, ε := Finset.sum_le_sum (fun i _ => h i)
      _ = (Fintype.card ι : ℝ) * ε := by simp
  have hsum : μ.expect (fun a => indicator (out a = s)) +
      μ.expect (fun a => indicator (out a ≠ s)) = 1 := by
    rw [← Law.expect_add]
    calc
      μ.expect (fun a => indicator (out a = s) + indicator (out a ≠ s)) =
          μ.expect (fun _ => 1) := by
        congr 1
        funext a
        by_cases ha : out a = s <;> simp [indicator, ha]
      _ = 1 := μ.expect_const 1
  linarith

/-- Distribution on a finite retained register obtained by reading a finite outcome. -/
noncomputable def outputLaw {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (out : α → β) : Law β where
  weight := fun b => μ.expect (fun a => indicator (out a = b))
  nonneg := fun b => μ.expect_nonneg (fun a => indicator_nonneg _)
  total := by
    classical
    rw [← Law.expect_sum]
    calc
      μ.expect (fun a => ∑ b, indicator (out a = b)) = μ.expect (fun _ => 1) := by
        congr 1
        funext a
        simp [indicator]
      _ = 1 := μ.expect_const 1

/-- Correctness of decoding every address bit from independent fresh runs. -/
theorem independent_outputs_correct {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq ι] (μ : ι → Law α) (out : ι → α → Bool) (s : ι → Bool) (ε : ℝ)
    (h : ∀ i, (μ i).expect (fun a => indicator (out i a ≠ s i)) ≤ ε) :
    1 - (Fintype.card ι : ℝ) * ε ≤
      (outputLaw (Law.pi μ) (fun a i => out i (a i))).weight s := by
  apply retained_outputs_correct
  intro i
  apply Law.expect_pi_le μ i
  intro a
  simpa using h i

/-- Reading a retained output commutes with finite expectation. -/
theorem outputLaw_expect {α β : Type*} [Fintype α] [Fintype β]
    (μ : Law α) (out : α → β) (f : β → ℝ) :
    (outputLaw μ out).expect f = μ.expect (fun a => f (out a)) := by
  classical
  simp only [Law.expect, outputLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [indicator, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp

/-- Address distributions obtained by retaining independent decoder outcomes. -/
theorem comparison_probability_of_outcomes {m r l N S : ℕ} {α : Type*} [Fintype α]
    (decode : (Fin l → Bool) ≃ Fin m)
    (x : Submission.Lib.QuarticCertificate.BitIndex m r l N S → Bool)
    (μ : Fin m → Law α) (out : α → Fin r → Bool) (i j : Fin m) :
    Submission.Lib.QuarticCertificate.comparisonProbability decode x
      (fun k => (outputLaw (μ k) out).weight) i j =
      ((μ i).prod (μ j)).expect (fun a =>
        indicator (Submission.Lib.QuarticCertificate.compareLeft decode x
          i (out a.1) j (out a.2) = true)) := by
  classical
  calc
    _ = (outputLaw (μ i) out).expect (fun s =>
        (outputLaw (μ j) out).expect (fun u =>
          indicator (Submission.Lib.QuarticCertificate.compareLeft decode x i s j u = true))) := by
      simp [Submission.Lib.QuarticCertificate.comparisonProbability, Law.expect,
        indicator, Finset.mul_sum]
    _ = _ := by simp only [outputLaw_expect, Law.expect_prod]


end Submission.Obl.Quartic__addressed_comparisons
