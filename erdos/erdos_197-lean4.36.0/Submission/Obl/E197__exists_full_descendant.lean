import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Obl.E197__exists_full_descendant.Lift
import Submission.Obl.E197__full_extension_of_dyadic_samples

theorem Submission.E197.exists_full_descendant : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∃ d : Submission.Lib.RankedDilation.Model, Submission.Lib.RankedDilation.Model.Full d e ∧ Submission.Lib.RankedDilation.Descends d m := by
  intro e m he hm
  exact Submission.Obl.E197__exists_full_descendant.descendant_of_extension he hm
    (fun N v ↦ Submission.E197.full_extension_of_dyadic_samples e N v he)
