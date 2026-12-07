import Mathlib
import Submission.Lib.SurgeryVertex
import Submission.Obl.Surgery__stationaryMeridianMoment.Witness
import Submission.Obl.Surgery__stationaryMeridianMoment.Moment
import Submission.Obl.Surgery__stationaryMeridianMoment.ConeIntegral
set_option linter.unusedVariables false

/-!
# `Submission.Surgery.stationaryMeridianMoment`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Surgery__stationaryMeridianMoment`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Surgery__stationaryMeridianMoment/`
belong to this obligation.
-/

theorem Submission.Surgery.stationaryMeridianMoment : ∃ S : Submission.Lib.SurgeryVertex.Stationary, ∀ F : Submission.Lib.SurgeryVertex.Stationary.Flags S, Submission.Lib.SurgeryVertex.Stationary.moment S F ≠ 0 := by
  obtain ⟨S⟩ := Submission.Obl.Surgery__stationaryMeridianMoment.StaticDeletions.exists_stationary
  refine ⟨S,fun F ↦ ?_⟩
  rw [Submission.Obl.Surgery__stationaryMeridianMoment.Moment.eq_end S F,
    Submission.Obl.Surgery__stationaryMeridianMoment.ConeIntegral.value S F]
  exact one_ne_zero
