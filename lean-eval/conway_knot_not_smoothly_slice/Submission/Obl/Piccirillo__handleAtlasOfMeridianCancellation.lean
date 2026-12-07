import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyMarking
import Submission.Lib.KnotTrace
import Submission.Lib.MarkedHandles
import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Assembly
import Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.Clearance
import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
import Submission.Obl.Piccirillo__compressZeroFramingInCollar
import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
import Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
set_option linter.unusedVariables false

/-!
# `Submission.Piccirillo.handleAtlasOfMeridianCancellation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/Piccirillo__handleAtlasOfMeridianCancellation/`
belong to this obligation.
-/

theorem Submission.Piccirillo.handleAtlasOfMeridianCancellation : ∀ (r b g : Submission.Lib.KirbyBands.Loop), Submission.Lib.KirbyBands.Diagram.Valid ⟨r, b, g⟩ → Submission.Lib.KirbyBands.Cancels r b g → ∃ J : Bool → LeanEval.KnotTheory.Knot, Submission.Lib.KirbyMarking.Marks ⟨r, b, g⟩ J ∧ ((∃ t, Submission.Lib.KnotTrace.IsZeroFraming (J false) t) → ∀ T : Set Submission.Lib.KnotTrace.TraceSpace, Submission.Lib.MarkedHandles.HandleAtlas J T ↔ Submission.Lib.KnotTrace.IsZeroTrace (J true) T) := by
  intro r b g valid cancels
  obtain ⟨disk⟩ := Submission.Lib.KirbyMeridians.meridianDisk_of_cancels valid cancels
  have clear := Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.vertices_off_meridian cancels
  obtain ⟨J,mark,axial⟩ := Submission.Piccirillo.axialMarkingOfPiercedTriangle r b g valid disk clear
  exact ⟨J,mark,Submission.Obl.Piccirillo__handleAtlasOfMeridianCancellation.atlas_iff_of_axial
    Submission.Piccirillo.compressZeroFramingInCollar Submission.Piccirillo.placeDrillOnMeridianFiber
    Submission.Piccirillo.cancelHandleAtMeridianFiber axial⟩
