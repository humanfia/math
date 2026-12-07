/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalSurpriseComparison.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalSurpriseComparison.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, commit 37ddd2fec19599754657153d7dff734bcc25bd10.
Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalSurpriseComparison.lean.
Relocated into o080; all previous provenance comments retained.
-/

/-
Adapted from this LOT tree, obligation o134, session x0483, revision 4daa5fc6.
Source: Submission/Obl/br3_selected_critical_information_profile/SurpriseComparison.lean. Original attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalEntropyBridge
import Submission.Lib.BR3Homogenization.FiniteObservations

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open scoped Classical
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- Natural-log surprise of a finite observation on the original sample. -/
noncomputable def observationSurprisal {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (X : Ω → A) (ω : Ω) : ℝ :=
  -Real.log (fiberMass p X (X ω))

/-- Recovery in both directions bounds the mean absolute difference of
sampled surprises. This has no alphabet or parent-entropy term. -/
theorem observationSurprisal_mean_difference_le {Ω A B : Type*}
    [Fintype Ω] [DecidableEq A] [DecidableEq B]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → A) (Y : Ω → B) :
    (∑ ω, p ω * |observationSurprisal p X ω - observationSurprisal p Y ω|) ≤
      Obs.condEnt p X Y + Obs.condEnt p Y X := by
  let XY := fun ω => (X ω, Y ω)
  have hpoint (ω : Ω) : p ω * |observationSurprisal p X ω - observationSurprisal p Y ω| ≤
      p ω * ((Real.log (fiberMass p X (X ω)) - Real.log (fiberMass p XY (XY ω))) +
        (Real.log (fiberMass p Y (Y ω)) - Real.log (fiberMass p XY (XY ω)))) := by
    rcases (hp ω).eq_or_lt with hz | hpos
    · simp only [← hz, zero_mul, le_refl]
    · have hXY := Obs.fiberMass_pos hp XY hpos
      have hX := Obs.fiberMass_pos hp X hpos
      have hY := Obs.fiberMass_pos hp Y hpos
      have hx := Real.log_le_log hXY (Obs.fiberMass_le_of_factor hp XY X
        (fun _ _ h => congrArg Prod.fst h) ω)
      have hy := Real.log_le_log hXY (Obs.fiberMass_le_of_factor hp XY Y
        (fun _ _ h => congrArg Prod.snd h) ω)
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      unfold observationSurprisal
      exact abs_le.mpr ⟨by linarith only [hx, hy], by linarith only [hx, hy]⟩
  apply (sum_le_sum (fun ω _ => hpoint ω)).trans_eq
  rw [Obs.condEnt, Obs.condEnt, Obs.ent_pair_comm p Y X]
  simp only [Obs.ent, mul_add, mul_sub, mul_neg, sum_add_distrib, sum_sub_distrib,
    sum_neg_distrib, XY]
  ring

/-- The sampled conditional surprise is the joint surprise minus the
parent surprise. No observation of the parent itself needs to be binned. -/
noncomputable def conditionalObservationSurprisal {Ω A B : Type*} [Fintype Ω]
    [DecidableEq A] [DecidableEq B] (p : Ω → ℝ) (X : Ω → A) (Y : Ω → B) (ω : Ω) : ℝ :=
  observationSurprisal p (fun ω => (X ω, Y ω)) ω - observationSurprisal p X ω

theorem conditionalObservationSurprisal_mean_difference_le {Ω A B C D : Type*}
    [Fintype Ω] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → A) (Y : Ω → B) (X' : Ω → C) (Y' : Ω → D) :
    (∑ ω, p ω * |conditionalObservationSurprisal p X Y ω -
      conditionalObservationSurprisal p X' Y' ω|) ≤
      Obs.condEnt p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) +
      Obs.condEnt p (fun ω => (X' ω, Y' ω)) (fun ω => (X ω, Y ω)) +
      (Obs.condEnt p X X' + Obs.condEnt p X' X) := by
  calc
    _ ≤ (∑ ω, p ω * (|observationSurprisal p (fun ω => (X ω, Y ω)) ω -
        observationSurprisal p (fun ω => (X' ω, Y' ω)) ω| +
        |observationSurprisal p X ω - observationSurprisal p X' ω|)) := by
      apply sum_le_sum
      intro ω _
      apply mul_le_mul_of_nonneg_left _ (hp ω)
      unfold conditionalObservationSurprisal
      convert abs_sub
        (observationSurprisal p (fun ω => (X ω, Y ω)) ω -
          observationSurprisal p (fun ω => (X' ω, Y' ω)) ω)
        (observationSurprisal p X ω - observationSurprisal p X' ω) using 1 <;> ring
    _ = (∑ ω, p ω * |observationSurprisal p (fun ω => (X ω, Y ω)) ω -
        observationSurprisal p (fun ω => (X' ω, Y' ω)) ω|) +
        ∑ ω, p ω * |observationSurprisal p X ω - observationSurprisal p X' ω| := by
      simp only [mul_add, sum_add_distrib]
    _ ≤ _ := add_le_add (observationSurprisal_mean_difference_le p hp _ _)
      (observationSurprisal_mean_difference_le p hp _ _)

theorem normalized_surprise_eq {Ω A B : Type*} [Fintype Ω] [Fintype A] [Fintype B]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → A) (Y : Ω → B)
    (e : ℝ) {ω : Ω} (hω : 0 < p ω) :
    Submission.Lib.BR3Homogenization.FiniteObservations.surprise e p X Y ω =
      conditionalObservationSurprisal p X Y ω / Real.log (1 / e) := by
  classical
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.surprise
    Submission.Lib.BR3Homogenization.Homogenization.conditionalSurprise
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row]
  simp only [Submission.Lib.BR3Homogenization.FiniteObservations.table]
  rw [← transport_fiberMass_eq_information p X (X ω),
    ← transport_fiberMass_eq_information p (fun ω => (X ω, Y ω)) (X ω, Y ω),
    Real.log_div (Obs.fiberMass_pos hp _ hω).ne' (Obs.fiberMass_pos hp _ hω).ne']
  unfold conditionalObservationSurprisal observationSurprisal
  ring

theorem normalized_surprise_mean_difference_le {Ω A B C D : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → A) (Y : Ω → B) (X' : Ω → C) (Y' : Ω → D) {e : ℝ}
    (hell : 0 < Real.log (1 / e)) :
    (∑ ω, p ω * |Submission.Lib.BR3Homogenization.FiniteObservations.surprise e p X Y ω -
      Submission.Lib.BR3Homogenization.FiniteObservations.surprise e p X' Y' ω|) ≤
      (Obs.condEnt p (fun ω => (X ω, Y ω)) (fun ω => (X' ω, Y' ω)) +
        Obs.condEnt p (fun ω => (X' ω, Y' ω)) (fun ω => (X ω, Y ω)) +
        (Obs.condEnt p X X' + Obs.condEnt p X' X)) / Real.log (1 / e) := by
  classical
  have heq : (∑ ω, p ω * |Submission.Lib.BR3Homogenization.FiniteObservations.surprise e p X Y ω -
      Submission.Lib.BR3Homogenization.FiniteObservations.surprise e p X' Y' ω|) =
      (∑ ω, p ω * |conditionalObservationSurprisal p X Y ω -
        conditionalObservationSurprisal p X' Y' ω|) / Real.log (1 / e) := by
    rw [sum_div]
    apply sum_congr rfl
    intro ω _
    rcases (hp ω).eq_or_lt with hz | hω
    · simp only [← hz, zero_mul, zero_div]
    · rw [normalized_surprise_eq p hp X Y e hω, normalized_surprise_eq p hp X' Y' e hω,
        ← sub_div, abs_div, abs_of_pos hell]
      ring
  rw [heq]
  exact div_le_div_of_nonneg_right (conditionalObservationSurprisal_mean_difference_le p hp X Y X' Y') hell.le

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
