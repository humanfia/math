import Mathlib
import ChallengeDeps
import Submission.Lib.KnotTrace
import Submission.Lib.TraceGluing
import Submission.Obl.Piccirillo__existsCollaredSliceDisk
import Submission.Obl.Piccirillo__normalSectionOfZeroFraming
import Submission.Obl.Piccirillo__completeRelativeDiskFrame
import Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.Frame

open Submission.Lib.KnotTrace Submission.Piccirillo
open Submission.Obl.Piccirillo__embedTraceOfTransverseDisk

theorem Submission.Piccirillo.embedTraceOfTransverseDisk : ∀ (J : LeanEval.KnotTheory.Knot) (T : Set Submission.Lib.KnotTrace.TraceSpace), Submission.Lib.KnotTrace.IsZeroTrace J T → Submission.Lib.KnotTrace.TransverseSliceDisk J → Submission.Lib.KnotTrace.EmbedsInFour T := by
  intro J T trace disk
  apply Submission.Lib.TraceGluing.embedsInFour_of_handle_extension trace
  intro tube hz
  obtain ⟨d, hd⟩ := existsCollaredSliceDisk J tube hz disk
  obtain ⟨s, hs, hnormal, hboundary⟩ := normalSectionOfZeroFraming J tube d hz hd
  let L (p : Plane) := fderiv ℝ (fun w : Plane => attach tube (p, w)) 0
  obtain ⟨N, hN, hrank, hmatch⟩ :=
    completeRelativeDiskFrame (fderiv ℝ d.disk) L s (d.smooth.fderiv_right (by decide))
      d.immersion (fun u hu => boundary_fiber_frame hz d hu (hd u hu)) hs hnormal hboundary
  exact exists_handle_of_framed_disk hz d hd N hN hrank hmatch
