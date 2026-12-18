import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordReturn
import Submission.Obl.Clifford__gaussianProfile.Prescription
import Submission.Obl.Clifford__gaussianProfile.Region
import Submission.Obl.Clifford__gaussianProfile.Trial
import Submission.Obl.Clifford__trialRealBound
import Submission.Obl.Clifford__trialHeight
import Submission.Obl.Clifford__gaussianProfile.Charts
import Submission.Obl.Clifford__gaussianFirstBarrier

/-! # Continue the fixed trial in a region of first jets -/

open Submission.Obl.Clifford__gaussianProfile.Drive

theorem Submission.Clifford.gaussianProfile : ∃ H : Submission.Lib.CliffordProfile.Profile, Submission.Lib.CliffordProfile.Admissible H ∧ Submission.Lib.CliffordReturn.Transverse H ∧ Submission.Lib.CliffordProfile.Solves 0 H ∧ Submission.Lib.CliffordReturn.Nondegenerate H := by
  obtain ⟨hX,a,hm⟩ := Submission.Obl.Clifford__gaussianProfile.Radial.lift
  have ha := trial_sharp Submission.Clifford.trialRealBound hX hm
    (Submission.Clifford.trialHeight Submission.Clifford.trialGrowth a hm)
  obtain ⟨f,hr,hf,hζ⟩ := small_seed ha
  have hw := trial_accuracy Submission.Clifford.trialRealBound hm hr
  obtain ⟨S,hc,h₀,hd,he⟩ := Submission.Clifford.gaussianFirstBarrier a f hm ha hr hf hζ hw
  exact complete (reference hr) (enclose ha hm hr hζ hw (S := S) hc h₀ hd he)
    (fun _ ht => sharpInverse (reference hr) (fun p hp => (hw p hp).trans (by norm_num)) ht)
