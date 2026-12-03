import Submission.Lib.BR3CapRoot.RootBounds

namespace Submission.Lib.BR3CapRoot

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel (FiniteCapData)

/-- The conditional entropy of the actual time values, in natural units. -/
noncomputable def timeEntropy {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) : ℝ :=
  -(∑ i, ∑ j, F.p i j * Real.log
    ((∑ k, if F.c k = F.c j then F.p i k else 0) / F.μ i))

/-- The frozen information expression is mutual information minus twice
conditional time entropy, including every zero-probability entry. -/
theorem finite_logTransport_eq {γ ρ a : ℝ} (F : FiniteCapData γ ρ a) :
    Submission.Lib.BR3RateModel.logTransport F.p F.μ F.ν F.c =
      tableInformation F.p - 2 * timeEntropy F := by
  rw [tableInformation_eq_sum F.p F.nonneg]
  simp_rw [← F.row, ← F.col]
  unfold Submission.Lib.BR3RateModel.logTransport timeEntropy
  have hterm (i : Fin F.n) (j : Fin F.m) :
      F.p i j * (2 * Real.log ((∑ k, if F.c k = F.c j then F.p i k else 0) / F.μ i)) =
        2 * (F.p i j * Real.log ((∑ k, if F.c k = F.c j then F.p i k else 0) / F.μ i)) := by
    ring
  simp_rw [mul_add, hterm, sum_add_distrib, ← mul_sum]
  ring

/-- A high score forces positive conditional time entropy. This is a
finite estimate with an explicit bounded-covering error. -/
theorem finite_excess_le_timeEntropy {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) :
    F.excess ≤ 2 * timeEntropy F / Real.log (1 / ρ) + Real.log 4 / Real.log (1 / ρ) := by
  have hshape (j : Fin F.m) : 0 ≤ (0 : ℝ) ∧ 0 ≤ a ∧ a + 1 ≤ 1 + a ∧
      F.c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖F.r j‖ = 1 :=
    ⟨le_rfl, ha, by linarith, (F.time j).1, (F.time j).2⟩
  have hcomp (i : Fin F.n) (j : Fin F.m) (hij : 0 < F.p i j) :
      InRectangle (F.V i) (F.z j) (F.r j) (ρ ^ (0 : ℝ)) (ρ ^ a) ∧
      InRectangle (F.A₀ i + F.c j • F.V i) (F.w j) (F.r j)
        (ρ ^ ((0 : ℝ) + 1)) (ρ ^ (a + 1)) := by
    have hh := F.compat i j hij
    simpa only [InRectangle, Real.rpow_zero, zero_add, Real.rpow_one, and_assoc] using hh
  have hb := transport_score_le_root hρ hρ1 (t := 1) zero_le_one F.nonneg F.prob
    F.row hshape hcomp (rootBound_of_finiteCapData F hρ hρ1)
  have hw : (∑ i, ∑ j, F.p i j * apertureWeight γ 0 a) = (1 - γ) * a := by
    simp_rw [← sum_mul]
    rw [F.prob, one_mul]
    simp only [apertureWeight, mul_zero, zero_add]
  rw [hw] at hb
  unfold FiniteCapData.excess
  rw [finite_logTransport_eq]
  have heq : (1 - γ) * a - (tableInformation F.p - 2 * timeEntropy F) /
      Real.log (1 / ρ) - F.h =
      ((1 - γ) * a - tableInformation F.p / Real.log (1 / ρ) - F.h) +
        2 * timeEntropy F / Real.log (1 / ρ) := by ring
  rw [heq]
  linarith only [hb]

/-- A positive excess forces a uniform positive time-information rate at
all sufficiently small precisions, independently of the finite alphabets. -/
theorem positive_time_rate_of_excess {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
      ∀ γ a : ℝ, 0 ≤ a → ∀ F : FiniteCapData γ ρ a, σ ≤ F.excess →
        σ / 4 ≤ timeEntropy F / Real.log (1 / ρ) := by
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := exists_precision_threshold (C := Real.log 4) (κ := σ / 2)
    (by positivity)
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' γ a ha F hF => ?_⟩
  have hρ1 : ρ < 1 := hρ'.trans_le (min_le_right _ _)
  have hb := finite_excess_le_timeEntropy F hρ hρ1 ha
  have herr := Hρ ρ hρ hρ'
  rw [mul_div_assoc] at hb
  linarith

/-- The actual separated time parameter has entropy capacity one, with
an absolute logarithmic endpoint error. Repeated labels count only once. -/
theorem timeEntropy_le {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    timeEntropy F ≤ Real.log (1 / ρ) + Real.log 2 := by
  have ht := table_conditional_time_le F.p F.μ F.c F.nonneg F.prob F.row
  have hsep : ∀ j k, F.c j ≠ F.c k → ρ ^ (1 : ℝ) ≤ |F.c j - F.c k| := by
    simpa only [Real.rpow_one] using F.sep
  have hb := distinct_time_log_card_le F.c hρ hρ1 (t := 1) zero_le_one
    (fun j => (F.time j).1) hsep
  simpa only [timeEntropy, one_mul] using ht.trans hb

end Submission.Lib.BR3CapRoot
