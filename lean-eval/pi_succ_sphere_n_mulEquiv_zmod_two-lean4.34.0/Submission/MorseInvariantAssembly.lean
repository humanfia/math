import Mathlib
import Submission.MorsePositionExistence
import Submission.MorseEventExcision
import Submission.TubeChosenValues

/-!
# Global signed delta invariance from resolved Morse events

This file joins the analytic Morse-position pipeline to the finite event
induction.  A resolution consists of an actual vertical perturbation of the
given signed cobordism, its finite Morse position, and the framed-excision
comparisons at every event.  Since a vertical perturbation preserves both
signed endpoints, the chronological theorem immediately proves equality of
their positive deltas.

The final constructor packages this argument uniformly as
`SignedCobordismDeltaInvariant`.  Thus no additional global bookkeeping is
needed once every signed cobordism admits a resolved perturbation.
-/

noncomputable section

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- A Morse perturbation of one signed cobordism with every local event
identified, by framed excision, with its literal birth/saddle model. -/
structure SignedMorseDeltaResolution
    (C : SignedFramedLevelCobordism S₀ S₁) (hn : 2 ≤ n) where
  perturbation : SignedMorsePerturbation C
  position : MorsePosition perturbation.signedCobordism.cobordism
  crossings : position.EventDeltaCrossings

namespace SignedMorseDeltaResolution

variable {C : SignedFramedLevelCobordism S₀ S₁} {hn : 2 ≤ n}

/-- The resolved finite event schedule proves the endpoint equality of the
original signed cobordism.  The perturbation has the original endpoint signs
definitionally, so no transport lemma is required here. -/
theorem endpoint_positiveDelta_eq (R : SignedMorseDeltaResolution C hn) :
    S₀.positiveDelta = S₁.positiveDelta :=
  R.position.endpoint_positiveDelta_eq_of_eventCrossings R.crossings

end SignedMorseDeltaResolution

namespace SignedMorseGeometry

variable {C : SignedFramedLevelCobordism S₀ S₁}
variable {iota : Type*} [Fintype iota]
variable {B : FiniteIFTSurfaceChartFamily C.cobordism iota}
variable {G : GenericFiniteIFTSurfaceAtlas B}

/-- Once framed excision has been established for the position constructed by
`SignedMorseGeometry`, all remaining fields of a delta resolution are already
present in the analytic installation record. -/
def toDeltaResolution (R : SignedMorseGeometry C B G) (hn : 2 ≤ n)
    (K : R.position.FramedEventExcisions hn) :
    SignedMorseDeltaResolution C hn where
  perturbation := R.perturbation
  position := R.position
  crossings := R.position.eventDeltaCrossingsOfFramedExcisions hn K

/-- Direct endpoint form of the preceding construction. -/
theorem endpoint_positiveDelta_eq (R : SignedMorseGeometry C B G)
    (hn : 2 ≤ n) (K : R.position.FramedEventExcisions hn) :
    S₀.positiveDelta = S₁.positiveDelta :=
  (R.toDeltaResolution hn K).endpoint_positiveDelta_eq

end SignedMorseGeometry

/-- Uniformly resolving every signed cobordism into finitely many excised
Morse events supplies the global invariant used by the tube and final
classification modules. -/
theorem signedCobordismDeltaInvariant_of_morseResolutions (hn : 2 ≤ n)
    (resolve : ∀ {X Y : FramedLevelSet n}
      (S : FiberSign X) (T : FiberSign Y)
      (C : SignedFramedLevelCobordism S T),
      Nonempty (SignedMorseDeltaResolution C hn)) :
    SignedCobordismDeltaInvariant n where
  eq_of_nonempty := by
    intro X Y S T hC
    obtain ⟨C⟩ := hC
    obtain ⟨R⟩ := resolve S T C
    exact R.endpoint_positiveDelta_eq

end Submission
