import Mathlib
import Submission.DefiniteEventLedgerAdapter
import Submission.FramedMorseDefiniteEvent

/-!
# Positive orbit selection for installed definite circles

The installed minimum/maximum circle is already packaged as a
`SimpleClosedOrbitParam`.  This file turns such a parameter into the actual
selected positive component and feeds it to the tail-aware definite ledger
adapters.  Thus the remaining local inputs are exactly positivity at one point,
the parameter-loop class, and transport of the exterior components.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

open Set

variable {n : ℕ}

namespace SimpleClosedOrbitParam

variable {X : FramedLevelSet n} {V : TamedField X}

/-- A once-around parameter whose base point has positive label canonically
selects its actual intrinsic orbit component in the positive collection. -/
def selectedPositiveOrbitIndex
    (P : SimpleClosedOrbitParam X V) (S : FiberSign X)
    (hpositive : 0 < S P.p) :
    V.SelectedOrbitIndex (S.positiveOrbitCollection V) :=
  ⟨P.orbitIndex, by
    rw [S.mem_positiveOrbitCollection_iff]
    exact (S.pos_iff_of_mem_orbit V P.hp P.orbitPoint_mem_param_orbit).mp
      hpositive⟩

@[simp] theorem selectedPositiveOrbitIndex_val
    (P : SimpleClosedOrbitParam X V) (S : FiberSign X)
    (hpositive : 0 < S P.p) :
    (P.selectedPositiveOrbitIndex S hpositive).1 = P.orbitIndex := rfl

/-- The frame class stored on the selected positive component is exactly the
class read along the supplied once-around parameter. -/
theorem orbitFrameClass_selectedPositiveOrbitIndex
    (P : SimpleClosedOrbitParam X V) (S : FiberSign X)
    (hpositive : 0 < S P.p) :
    V.orbitFrameClass (P.selectedPositiveOrbitIndex S hpositive).1 =
      loopClassZ2 P.paramFrameLoop P.paramFrameLoop_closed := by
  exact P.orbitFrameClass_eq_paramFrameClass

end SimpleClosedOrbitParam

namespace PositiveEventLedgerMoveData

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {C : SignedFramedLevelCobordism S₀ S₁}
variable {P : MorsePosition C.cobordism}
variable {t : ℝ} {ht : t ∈ P.eventTimes}

/-- A positive once-around parameter for the born component, together with
transport of its complement, is the complete minimum ledger move. -/
def minimum_of_positive_param
    (hindex : (P.eventModel t ht).index = .minimum)
    (Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).before (P.eventBracket t ht).before_regular))
    (Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).after (P.eventBracket t ht).after_regular))
    (newParam : SimpleClosedOrbitParam
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).after (P.eventBracket t ht).after_regular)
      Vafter)
    (hpositive : 0 <
      (C.sliceSign (P.eventBracket t ht).after
        (P.eventBracket t ht).after_regular) newParam.p)
    (T : Vbefore.SelectedDeltaTransport Vafter
      ((C.sliceSign (P.eventBracket t ht).before
        (P.eventBracket t ht).before_regular).positiveOrbitCollection Vbefore)
      (((C.sliceSign (P.eventBracket t ht).after
          (P.eventBracket t ht).after_regular).positiveOrbitCollection Vafter) \
        {(((newParam.selectedPositiveOrbitIndex
          (C.sliceSign (P.eventBracket t ht).after
            (P.eventBracket t ht).after_regular) hpositive).1 :
          Vafter.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1))))}))
    (hclass : loopClassZ2 newParam.paramFrameLoop
      newParam.paramFrameLoop_closed = 1) :
    PositiveEventLedgerMoveData C P t ht :=
  minimum_of_distinguished_complement_transport hindex Vbefore Vafter
    (newParam.selectedPositiveOrbitIndex
      (C.sliceSign (P.eventBracket t ht).after
        (P.eventBracket t ht).after_regular) hpositive)
    T (by
      rw [newParam.orbitFrameClass_selectedPositiveOrbitIndex]
      exact hclass)

/-- The same adapter read backwards for a positive component immediately
before a maximum. -/
def maximum_of_positive_param
    (hindex : (P.eventModel t ht).index = .maximum)
    (Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).before (P.eventBracket t ht).before_regular))
    (Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).after (P.eventBracket t ht).after_regular))
    (oldParam : SimpleClosedOrbitParam
      (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
        (P.eventBracket t ht).before (P.eventBracket t ht).before_regular)
      Vbefore)
    (hpositive : 0 <
      (C.sliceSign (P.eventBracket t ht).before
        (P.eventBracket t ht).before_regular) oldParam.p)
    (T : Vafter.SelectedDeltaTransport Vbefore
      ((C.sliceSign (P.eventBracket t ht).after
        (P.eventBracket t ht).after_regular).positiveOrbitCollection Vafter)
      (((C.sliceSign (P.eventBracket t ht).before
          (P.eventBracket t ht).before_regular).positiveOrbitCollection Vbefore) \
        {(((oldParam.selectedPositiveOrbitIndex
          (C.sliceSign (P.eventBracket t ht).before
            (P.eventBracket t ht).before_regular) hpositive).1 :
          Vbefore.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1))))}))
    (hclass : loopClassZ2 oldParam.paramFrameLoop
      oldParam.paramFrameLoop_closed = 1) :
    PositiveEventLedgerMoveData C P t ht :=
  maximum_of_distinguished_complement_transport hindex Vbefore Vafter
    (oldParam.selectedPositiveOrbitIndex
      (C.sliceSign (P.eventBracket t ht).before
        (P.eventBracket t ht).before_regular) hpositive)
    T (by
      rw [oldParam.orbitFrameClass_selectedPositiveOrbitIndex]
      exact hclass)

end PositiveEventLedgerMoveData
end Submission
