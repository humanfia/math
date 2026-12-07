-- Adapted from: here:o017
import Submission.Lib.MarkedHandles

/-! Simultaneous markings of the dotted circle and both smooth attaching knots. -/

namespace Submission.Lib.KirbyMarking

open LeanEval.KnotTheory KirbyBands MarkedHandles

/-- A single ambient isotopy sends the three ordered smooth components to the diagram. -/
def Marks (d : Diagram) (J : Bool → Knot) : Prop :=
  ∃ Φ : TopAmbientIsotopy, Φ.H 1 '' redCircle = loopImage d.red ∧
    ∀ i, Φ.H 1 '' Set.range (J i).curve = loopImage (colored d i)

theorem presents_iff {d : Diagram} {T : Set KnotTrace.TraceSpace} :
    Presents d T ↔ ∃ J, Marks d J ∧ HandleAtlas J T := by
  constructor
  · rintro ⟨J, Φ, hr, hc, ha⟩
    exact ⟨J, ⟨Φ, hr, hc⟩, ha⟩
  · rintro ⟨J, ⟨Φ, hr, hc⟩, ha⟩
    exact ⟨J, Φ, hr, hc, ha⟩

end Submission.Lib.KirbyMarking
