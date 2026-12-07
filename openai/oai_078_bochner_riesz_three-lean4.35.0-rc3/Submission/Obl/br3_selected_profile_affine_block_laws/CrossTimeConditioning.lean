/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CrossTimeConditioning.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/CrossTimeConditioning.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CrossTimeScores
import Submission.Obl.br3_selected_profile_affine_block_laws.PartitionBudgets

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence
open Submission.Lib.BR3Transport (apertureWeight)

namespace CrossTimeAperturePair

variable {ρ r t L br er bt et : ℝ} (S : CrossTimeAperturePair ρ r t L br er bt et)

noncomputable abbrev conditionalPair {J : Type*} [Fintype J]
    (tag : Fin S.N → J) (Q : SupportedFinitePartition S.p tag) (j : J) :
    CrossTimeAperturePair ρ r t L br er bt et :=
  S.reweight (Q.law j) (Q.nonneg j) (Q.prob j) (Q.support j)

theorem conditionalPair_sine {J : Type*} [Fintype J]
    (tag : Fin S.N → J) (Q : SupportedFinitePartition S.p tag) (j : J)
    (hρ : 0 < ρ) (ω : Fin S.N) :
    ((S.conditionalPair tag Q j).convertedPair hρ).sine ω = (S.convertedPair hρ).sine ω := rfl

theorem conditionalPair_conversionLoss {J : Type*} [Fintype J]
    (tag : Fin S.N → J) (Q : SupportedFinitePartition S.p tag) (j : J) :
    (S.conditionalPair tag Q j).conversionLoss = S.conversionLoss := rfl

theorem leftDeficit_partition_budget {J : Type*}
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {γ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL : 0 ≤ L)
    (tag : Fin S.N → J) (Q : SupportedFinitePartition S.p tag) :
    (∑ j, fiberMass S.p tag j * (S.conditionalPair tag Q j).leftDeficit γ β) ≤
      S.leftDeficit γ β + 3 * Real.log (Fintype.card J) / Real.log (1 / ρ) := by
  exact partition_actual_deficit_budget hρ hρ1 hγ hγ1 hL S.p S.T S.left tag S.time
    S.V S.A₀ S.nonneg S.prob Q.law Q.nonneg Q.prob
    (fun ω j => by
      by_cases heq : tag ω = j
      · simpa only [ite_eq_left heq] using Q.factor ω j
      · simpa only [ite_eq_right heq] using Q.factor ω j)
    (apertureWeight γ br (br + er)) (β * r)

theorem rightDeficit_partition_budget {J : Type*}
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {γ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL : 0 ≤ L)
    (tag : Fin S.N → J) (Q : SupportedFinitePartition S.p tag) :
    (∑ j, fiberMass S.p tag j * (S.conditionalPair tag Q j).rightDeficit γ β) ≤
      S.rightDeficit γ β + 3 * Real.log (Fintype.card J) / Real.log (1 / ρ) := by
  exact partition_actual_deficit_budget hρ hρ1 hγ hγ1 hL S.p S.T S.right tag (S.fineTime ∘ S.right)
    S.V S.A₀ S.nonneg S.prob Q.law Q.nonneg Q.prob
    (fun ω j => by
      by_cases heq : tag ω = j
      · simpa only [ite_eq_left heq] using Q.factor ω j
      · simpa only [ite_eq_right heq] using Q.factor ω j)
    (apertureWeight γ bt (bt + et)) (β * t)

/-- Both ORIGINAL deficits have a common conditional budget before any
shape conversion. The conversion loss is consequently paid per band. -/
theorem deficit_sum_partition_budget {J : Type*}
    [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [DecidableEq J]
    {γ β κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL : 0 ≤ L)
    (tag : Fin S.N → J) (Q : SupportedFinitePartition S.p tag) :
    (∑ j, fiberMass S.p tag j *
      ((S.conditionalPair tag Q j).leftDeficit γ β + (S.conditionalPair tag Q j).rightDeficit γ β + 2 * κ)) ≤
      S.leftDeficit γ β + S.rightDeficit γ β + 2 * κ +
        6 * Real.log (Fintype.card J) / Real.log (1 / ρ) := by
  have hleft := S.leftDeficit_partition_budget (β := β) hρ hρ1 hγ hγ1 hL tag Q
  have hright := S.rightDeficit_partition_budget (β := β) hρ hρ1 hγ hγ1 hL tag Q
  have hsum : ∑ j, fiberMass S.p tag j = 1 := (fiberMass_sum S.p tag).trans S.prob
  simp_rw [mul_add]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, hsum, one_mul]
  linear_combination hleft + hright

end CrossTimeAperturePair

end Submission.Obl.br3_selected_profile_affine_block_laws
