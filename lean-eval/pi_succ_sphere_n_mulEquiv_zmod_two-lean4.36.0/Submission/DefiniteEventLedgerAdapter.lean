import Mathlib
import Submission.PositiveEventIndexAssembly

/-!
# Tail-aware ledger adapters for installed definite events

A minimum inserts one distinguished class-one circle while transporting every
pre-existing positive component to its complement.  A maximum is the same
geometry read backwards.  The generic ledger lemmas already prove the required
permutations; this file packages them with the actual event slices as
`PositiveEventLedgerMoveData`.
-/

set_option autoImplicit false

noncomputable section

namespace Submission
namespace PositiveEventLedgerMoveData

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {C : SignedFramedLevelCobordism S₀ S₁}
variable {P : MorsePosition C.cobordism}
variable {t : ℝ} {ht : t ∈ P.eventTimes}

/-- Package the actual complement transport of a newly born class-one circle
as the complete positive-sheet minimum move, retaining the arbitrary exterior
tail. -/
def minimum_of_distinguished_complement_transport
    (hindex : (P.eventModel t ht).index = .minimum)
    (Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).before (P.eventBracket t ht).before_regular))
    (Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).after (P.eventBracket t ht).after_regular))
    (new : Vafter.SelectedOrbitIndex
      ((C.sliceSign (P.eventBracket t ht).after
        (P.eventBracket t ht).after_regular).positiveOrbitCollection Vafter))
    (T : Vbefore.SelectedDeltaTransport Vafter
      ((C.sliceSign (P.eventBracket t ht).before
        (P.eventBracket t ht).before_regular).positiveOrbitCollection Vbefore)
      (((C.sliceSign (P.eventBracket t ht).after
          (P.eventBracket t ht).after_regular).positiveOrbitCollection Vafter) \
        {((new.1 : Vafter.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))}))
    (hnew : Vafter.orbitFrameClass new.1 = 1) :
    PositiveEventLedgerMoveData C P t ht where
  beforeField := Vbefore
  afterField := Vafter
  move := by
    rw [hindex]
    simpa only [FiberSign.positiveFrameLedger] using
      IndexedMorseLedgerMove.minimum_of_distinguished_complement_transport
        Vbefore Vafter _ _ new T hnew

/-- Package the reverse complement transport of a dying class-one circle as
the complete positive-sheet maximum move. -/
def maximum_of_distinguished_complement_transport
    (hindex : (P.eventModel t ht).index = .maximum)
    (Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).before (P.eventBracket t ht).before_regular))
    (Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).after (P.eventBracket t ht).after_regular))
    (old : Vbefore.SelectedOrbitIndex
      ((C.sliceSign (P.eventBracket t ht).before
        (P.eventBracket t ht).before_regular).positiveOrbitCollection Vbefore))
    (T : Vafter.SelectedDeltaTransport Vbefore
      ((C.sliceSign (P.eventBracket t ht).after
        (P.eventBracket t ht).after_regular).positiveOrbitCollection Vafter)
      (((C.sliceSign (P.eventBracket t ht).before
          (P.eventBracket t ht).before_regular).positiveOrbitCollection Vbefore) \
        {((old.1 : Vbefore.OrbitIndex) :
          Set (EuclideanSpace ℝ (Fin (n + 1))))}))
    (hold : Vbefore.orbitFrameClass old.1 = 1) :
    PositiveEventLedgerMoveData C P t ht where
  beforeField := Vbefore
  afterField := Vafter
  move := by
    rw [hindex]
    simpa only [FiberSign.positiveFrameLedger] using
      IndexedMorseLedgerMove.maximum_of_distinguished_complement_transport
        Vafter Vbefore _ _ old T hold

end PositiveEventLedgerMoveData
end Submission
