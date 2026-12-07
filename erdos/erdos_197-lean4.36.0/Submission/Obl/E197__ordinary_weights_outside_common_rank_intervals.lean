import Mathlib
import ChallengeDeps
import Submission.Lib.OrdinaryRankSections
import Submission.Lib.RankComponents
import Submission.Lib.RankedDilation
import Submission.Lib.ResidueMeans
import Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals.Countability
set_option linter.unusedVariables false

/-!
# `Submission.E197.ordinary_weights_outside_common_rank_intervals`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/E197__ordinary_weights_outside_common_rank_intervals/`
belong to this obligation.
-/

open MeasureTheory Filter
open Submission.Lib RankedDilation
open Submission.Obl.E197__ordinary_weights_outside_common_rank_intervals

theorem Submission.E197.ordinary_weights_outside_common_rank_intervals : ∀ (e : Bool → ℕ → ℕ) (d : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full d e → ∀ᵐ s ∂d.ordinaryHaar, ∀ p : Submission.Lib.RankComponents.RankSection, Submission.Lib.OrdinaryRankSections.Represents p (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar s → Submission.Lib.RankComponents.RankSection.HasComplementaryWeights p → Submission.Lib.RankComponents.RankSection.HasReflectionInequality p → Submission.Lib.RankComponents.RankSection.HasStrictReflectionInequality p → ∀ c : Bool, ∀ᵐ x ∂ProbabilityTheory.expMeasure 1, x ∉ Submission.Lib.ResidueMeans.commonOpen (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c s → Submission.Lib.RankedDilation.weight (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c (x,s) ≤ 1/2 ∧ (Submission.Lib.RankedDilation.weight (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c (x,s) = 1/2 → ¬ Submission.Lib.RankedDilation.LayerCommon (Submission.Lib.RankedDilation.projectLaw d.ordinaryCoordinate d.law) d.ordinaryHaar c (x,s)) := by
  intro e m he hm
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have h := section_estimate (P := ordinary m) (H := m.ordinaryHaar)
    (RetainedColourWeights.project_base hbase m.ordinaryCoordinate) (by
      apply ae_all_iff.mpr
      intro c
      filter_upwards [countable_common_ranks he hm c, common_of_above_half he hm c] with s hc hh
      obtain ⟨D,hD,hcover⟩ := hc
      exact ⟨D,hD,hh.and hcover⟩)
  exact h.mono fun s hs p hp _ ↦ hs p hp
