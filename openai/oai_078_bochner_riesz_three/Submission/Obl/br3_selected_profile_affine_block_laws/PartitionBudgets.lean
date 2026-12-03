/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PartitionBudgets.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o063, branch x0237, commit bdcfae2.
Source: Submission/Obl/br3_compact_positive_aspect_rate_improvement/PartitionBudgets.lean. Written in this workspace by x0237.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Lib.BR3ApertureCoherence.PartitionSaturation

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open scoped Classical
open Finset MeasureTheory
open Submission.Lib.BR3RootSupremum
open Submission.Lib.BR3Transport (RootBound)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ApertureCoherence

/-- Expose support preservation for the accepted normalized partition
laws, including their harmless zero-class completions. -/
theorem exists_supported_partition_laws {Ω J : Type*}
    [Fintype Ω] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace J]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (tag : Ω → J) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) :
    ∃ q : J → Ω → ℝ,
      (∀ j ω, 0 ≤ q j ω) ∧ (∀ j, ∑ ω, q j ω = 1) ∧
      (∀ ω j, (if tag ω = j then p ω else 0) = fiberMass p tag j * q j ω) ∧
      (∀ j ω, 0 < q j ω → 0 < p ω) := by
  obtain ⟨q₀, hq₀, hprob₀, hfactor₀⟩ := exists_normalized_partition_laws p tag hp hprob
  let π := fiberMass p tag
  let q := fun j ω => if 0 < π j then q₀ j ω else p ω
  have hπ (j : J) : 0 ≤ π j := fiberMass_nonneg p hp tag j
  have hq (j : J) (ω : Ω) : 0 ≤ q j ω := by
    dsimp only [q]
    split_ifs
    · exact hq₀ j ω
    · exact hp ω
  have hqprob (j : J) : ∑ ω, q j ω = 1 := by
    by_cases hj : 0 < π j
    · simpa only [q, hj, ite_true] using hprob₀ j
    · simpa only [q, hj, ite_false] using hprob
  refine ⟨q, hq, hqprob, ?_, ?_⟩
  · intro ω j
    by_cases hj : 0 < π j
    · simpa only [q, hj, ite_true] using hfactor₀ ω j
    · have hz : π j = 0 := le_antisymm (le_of_not_gt hj) (hπ j)
      have hh := hfactor₀ ω j
      change (if tag ω = j then p ω else 0) = π j * q₀ j ω at hh
      change (if tag ω = j then p ω else 0) = π j * q j ω
      simpa only [hz, zero_mul] using hh
  · intro j ω hω
    by_cases hj : 0 < π j
    · have hqpos : 0 < q₀ j ω := by simpa only [q, hj, ite_true] using hω
      have hprod : 0 < π j * q₀ j ω := mul_pos hj hqpos
      have hh := hfactor₀ ω j
      change (if tag ω = j then p ω else 0) = π j * q₀ j ω at hh
      rw [← hh] at hprod
      split_ifs at hprod
      · exact hprod
      · exact False.elim (lt_irrefl _ hprod)
    · simpa only [q, hj, ite_false] using hω

structure SupportedFinitePartition {Ω J : Type*} [Fintype Ω] [Fintype J]
    (p : Ω → ℝ) (tag : Ω → J) where
  law : J → Ω → ℝ
  nonneg : ∀ j ω, 0 ≤ law j ω
  prob : ∀ j, ∑ ω, law j ω = 1
  factor : ∀ ω j, (if tag ω = j then p ω else 0) = fiberMass p tag j * law j ω
  support : ∀ j ω, 0 < law j ω → 0 < p ω

noncomputable def makeSupportedFinitePartition {Ω J : Type*}
    [Fintype Ω] [Fintype J] [MeasurableSpace Ω] [MeasurableSpace J]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
    (p : Ω → ℝ) (tag : Ω → J) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1) :
    SupportedFinitePartition p tag := by
  let h := exists_supported_partition_laws p tag hp hprob
  let q := Classical.choose h
  have hq := Classical.choose_spec h
  exact ⟨q, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩

noncomputable def finiteLawApertureScore {Ω G C : Type*} {n : ℕ}
    [Fintype Ω] [Fintype G] [Fintype C]
    [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace C]
    (ρ weight : ℝ) (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → G) (time : Ω → C) : ℝ :=
  weight - mutualInformation (tableMeasure p) T obs / Real.log (1 / ρ) +
    2 * conditional (tableMeasure p) time T / Real.log (1 / ρ)

/-- The accepted partition saturation theorem gives the mean ORIGINAL
score deficit from the actual conditional root benchmark. The target
rate is arbitrary and unchanged across partition classes. -/
theorem partition_actual_deficit_budget {Ω J G C : Type*} {n : ℕ}
    [Fintype Ω] [Fintype J] [Fintype G] [Fintype C] [DecidableEq J]
    [MeasurableSpace Ω] [MeasurableSpace J] [MeasurableSpace G] [MeasurableSpace C]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass J]
    [MeasurableSingletonClass G] [MeasurableSingletonClass C]
    {ρ γ L : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hL : 0 ≤ L)
    (p : Ω → ℝ) (T : Ω → Fin n) (obs : Ω → G) (tag : Ω → J) (time : Ω → C)
    (V A₀ : Fin n → ℂ) (hp : ∀ ω, 0 ≤ p ω) (hprob : ∑ ω, p ω = 1)
    (q : J → Ω → ℝ) (hq : ∀ j ω, 0 ≤ q j ω) (hqprob : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = fiberMass p tag j * q j ω)
    (weight target : ℝ) :
    (∑ j, fiberMass p tag j *
      (rootSupremum ρ γ L (fiberMass (q j) T) V A₀ + target -
        finiteLawApertureScore ρ weight (q j) T obs time)) ≤
      rootSupremum ρ γ L (fiberMass p T) V A₀ + target - finiteLawApertureScore ρ weight p T obs time +
        3 * Real.log (Fintype.card J) / Real.log (1 / ρ) := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hroot := rootBound_of_probability (V := V) (A₀ := A₀) (L := L) hρ hρ1 hγ hγ1
    (fiberMass_nonneg p hp T) ((fiberMass_sum p T).trans hprob)
  have hlocal (j : J) : RootBound ρ γ L (fiberMass (q j) T) V A₀ (2 * L) :=
    rootBound_of_probability hρ hρ1 hγ hγ1 (fiberMass_nonneg (q j) (hq j) T)
      ((fiberMass_sum (q j) T).trans (hqprob j))
  have hh := finite_partition_saturation_ge_log_card p T obs tag time hp hprob q hq hqprob hjoint
    (fun _ => 2 * L) hell hL hroot hlocal weight
  have hπsum : ∑ j, fiberMass p tag j = 1 := (fiberMass_sum p tag).trans hprob
  have hrearr : (∑ j, fiberMass p tag j *
      (rootSupremum ρ γ L (fiberMass (q j) T) V A₀ + target -
        finiteLawApertureScore ρ weight (q j) T obs time)) = target -
      ∑ j, fiberMass p tag j * (finiteLawApertureScore ρ weight (q j) T obs time -
        rootSupremum ρ γ L (fiberMass (q j) T) V A₀) := by
    calc
      _ = ∑ j, fiberMass p tag j * (target -
          (finiteLawApertureScore ρ weight (q j) T obs time - rootSupremum ρ γ L (fiberMass (q j) T) V A₀)) := by
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hπsum, one_mul]
  rw [hrearr]
  change finiteLawApertureScore ρ weight p T obs time - rootSupremum ρ γ L (fiberMass p T) V A₀ -
    3 * Real.log (Fintype.card J) / Real.log (1 / ρ) ≤
      ∑ j, fiberMass p tag j * (finiteLawApertureScore ρ weight (q j) T obs time -
        rootSupremum ρ γ L (fiberMass (q j) T) V A₀) at hh
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws
