import Submission.ProductionMorseChronologicalWindow
import Submission.DeltaFrameTransport
import Submission.SelectedDeltaTransport

/-!
# Regular transport to the local production Morse window

The embedded production chart is used at the smaller chronological times
`center ± a²`, while the global ledger is stated at the endpoints of the
canonical event bracket.  The two intervening closed intervals contain no
critical time.  This file constructs their ordinary regular-slab flows and
packages the resulting positive-component transports.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open Set

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {C : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

variable (D : ValueSeparatedSignedMorsePackage C)
variable (t : ℝ) (ht : t ∈ D.position.eventTimes)

/-- The canonical tamed field on the inner incoming slice. -/
def chronologicalBeforeField : TamedField (D.chronologicalBeforeSlice t ht) :=
  (D.chronologicalBeforeSlice t ht).exists_tamedField.some

/-- The canonical tamed field on the inner outgoing slice. -/
def chronologicalAfterField : TamedField (D.chronologicalAfterSlice t ht) :=
  (D.chronologicalAfterSlice t ht).exists_tamedField.some

private theorem eventTime_eq_of_mem_bracket
    {s : ℝ} (hsEvent : s ∈ D.position.eventTimes)
    (hs : s ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after) :
    s = t := by
  let v := D.position.eventCenter s hsEvent
  have hvCritical : v ∈ timeCritical D.signedOutput.cobordism.G :=
    (D.position.eventCenter_mem_coreCriticalPoints s hsEvent).1
  have hvInterval : tcoord v ∈
      Icc (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).after := by
    change tcoord (D.position.eventCenter s hsEvent) ∈ _
    rw [D.position.eventCenter_time s hsEvent]
    exact hs
  have hvEq : v = D.position.eventCenter t ht :=
    (D.position.eventBracket t ht).isolates v hvCritical hvInterval
  calc
    s = tcoord (D.position.eventCenter s hsEvent) :=
      (D.position.eventCenter_time s hsEvent).symm
    _ = tcoord (D.position.eventCenter t ht) := congrArg tcoord hvEq
    _ = t := D.position.eventCenter_time t ht

/-- There is no critical time between the bracket's incoming endpoint and the
smaller embedded-chart slice. -/
theorem regularSlab_before_chronologicalWindow :
    regularSlab D.signedOutput.cobordism.G
      (D.position.eventBracket t ht).before
      (D.chronologicalBeforeTime t ht) := by
  rw [D.position.regularSlab_iff_avoid_eventTimes]
  intro s hsEvent hs
  have hsBracket : s ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after :=
    ⟨hs.1, hs.2.trans
      (D.chronologicalBeforeTime_mem_bracket t ht).2.le⟩
  have hst : s = t := D.eventTime_eq_of_mem_bracket t ht hsEvent hsBracket
  have hinner_lt_t : D.chronologicalBeforeTime t ht < t :=
    (D.chronologicalBeforeTime_mem_beforeCenter t ht).2.trans_eq
      (D.position.eventCenter_time t ht)
  exact (not_le_of_gt hinner_lt_t) (calc
    t = s := hst.symm
    _ ≤ D.chronologicalBeforeTime t ht := hs.2)

/-- There is no critical time between the smaller outgoing chart slice and
the bracket's outgoing endpoint. -/
theorem regularSlab_after_chronologicalWindow :
    regularSlab D.signedOutput.cobordism.G
      (D.chronologicalAfterTime t ht)
      (D.position.eventBracket t ht).after := by
  rw [D.position.regularSlab_iff_avoid_eventTimes]
  intro s hsEvent hs
  have hsBracket : s ∈ Icc (D.position.eventBracket t ht).before
      (D.position.eventBracket t ht).after :=
    ⟨(D.chronologicalAfterTime_mem_bracket t ht).1.le.trans hs.1, hs.2⟩
  have hst : s = t := D.eventTime_eq_of_mem_bracket t ht hsEvent hsBracket
  have ht_lt_inner : t < D.chronologicalAfterTime t ht := calc
    t = tcoord (D.position.eventCenter t ht) :=
      (D.position.eventCenter_time t ht).symm
    _ < D.chronologicalAfterTime t ht :=
      (D.chronologicalAfterTime_mem_afterCenter t ht).1
  exact (not_le_of_gt ht_lt_inner) (calc
    D.chronologicalAfterTime t ht ≤ s := hs.1
    _ = t := hst)

/-- A compactly supported time field on the incoming regular subslab. -/
def chronologicalBeforeSlabField :
    SlabTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.position.eventBracket t ht).before
      (D.chronologicalBeforeTime t ht) :=
  (exists_slabTamedField D.signedOutput.cobordism.toLevelCobordismData
    (D.regularSlab_before_chronologicalWindow t ht)).some

/-- A compactly supported time field on the outgoing regular subslab. -/
def chronologicalAfterSlabField :
    SlabTamedField D.signedOutput.cobordism.toLevelCobordismData
      (D.chronologicalAfterTime t ht)
      (D.position.eventBracket t ht).after :=
  (exists_slabTamedField D.signedOutput.cobordism.toLevelCobordismData
    (D.regularSlab_after_chronologicalWindow t ht)).some

/-! ## Arbitrary endpoint fields

The production event builders choose their local tamed field to contain a
distinguished parameter, whereas the ledger owns its own endpoint fields.
The transport statements are therefore deliberately polymorphic in both
choices.
-/

/-- Full component and frame-class transport from the bracket's incoming
slice to the smaller incoming local slice. -/
def beforeWindowDeltaTransport
    (Vendpoint : TamedField
      (SlabTamedField.sliceFLSAt
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).before_regular))
    (Vlocal : TamedField (D.chronologicalBeforeSlice t ht)) :
    Vendpoint.DeltaTransport Vlocal := by
  let hreg := D.regularSlab_before_chronologicalWindow t ht
  let W := D.chronologicalBeforeSlabField t ht
  have ha : (D.position.eventBracket t ht).before ∈
      Icc (D.position.eventBracket t ht).before
        (D.chronologicalBeforeTime t ht) :=
    ⟨le_rfl, (D.chronologicalBeforeTime_mem_bracket t ht).1.le⟩
  have hb : D.chronologicalBeforeTime t ht ∈
      Icc (D.position.eventBracket t ht).before
        (D.chronologicalBeforeTime t ht) :=
    ⟨(D.chronologicalBeforeTime_mem_bracket t ht).1.le, le_rfl⟩
  let H := D.signedOutput.concreteRegularSlabFrameTransport
    W hreg ha hb Vendpoint Vlocal
  exact H.toDeltaTransport

/-- Full component and frame-class transport from the smaller outgoing local
slice to the bracket's outgoing slice. -/
def afterWindowDeltaTransport
    (Vlocal : TamedField (D.chronologicalAfterSlice t ht))
    (Vendpoint : TamedField
      (SlabTamedField.sliceFLSAt
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventBracket t ht).after
        (D.position.eventBracket t ht).after_regular)) :
    Vlocal.DeltaTransport Vendpoint := by
  let hreg := D.regularSlab_after_chronologicalWindow t ht
  let W := D.chronologicalAfterSlabField t ht
  have ha : D.chronologicalAfterTime t ht ∈
      Icc (D.chronologicalAfterTime t ht)
        (D.position.eventBracket t ht).after :=
    ⟨le_rfl, (D.chronologicalAfterTime_mem_bracket t ht).2.le⟩
  have hb : (D.position.eventBracket t ht).after ∈
      Icc (D.chronologicalAfterTime t ht)
        (D.position.eventBracket t ht).after :=
    ⟨(D.chronologicalAfterTime_mem_bracket t ht).2.le, le_rfl⟩
  let H := D.signedOutput.concreteRegularSlabFrameTransport
    W hreg ha hb Vlocal Vendpoint
  exact H.toDeltaTransport

/-- Positive components transported from the global incoming ledger slice to
the inner local slice. -/
def beforeWindowPositiveTransport
    (Vendpoint : TamedField
      (SlabTamedField.sliceFLSAt
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).before_regular))
    (Vlocal : TamedField (D.chronologicalBeforeSlice t ht)) :
    Vendpoint.SelectedDeltaTransport Vlocal
      ((D.signedOutput.sliceSign
        (D.position.eventBracket t ht).before
        (D.position.eventBracket t ht).before_regular).positiveOrbitCollection
          Vendpoint)
      ((D.signedOutput.sliceSign (D.chronologicalBeforeTime t ht)
        (D.chronologicalBeforeTime_regular t ht)).positiveOrbitCollection
          Vlocal) := by
  let hreg := D.regularSlab_before_chronologicalWindow t ht
  let W := D.chronologicalBeforeSlabField t ht
  have ha : (D.position.eventBracket t ht).before ∈
      Icc (D.position.eventBracket t ht).before
        (D.chronologicalBeforeTime t ht) :=
    ⟨le_rfl, (D.chronologicalBeforeTime_mem_bracket t ht).1.le⟩
  have hb : D.chronologicalBeforeTime t ht ∈
      Icc (D.position.eventBracket t ht).before
        (D.chronologicalBeforeTime t ht) :=
    ⟨(D.chronologicalBeforeTime_mem_bracket t ht).1.le, le_rfl⟩
  let H := D.signedOutput.concreteRegularSlabFrameTransport
    W hreg ha hb Vendpoint Vlocal
  exact TamedField.SelectedDeltaTransport.ofDeltaTransport
    H.toDeltaTransport
    (D.signedOutput.sliceOrbitEquiv_mem_positive_iff
      W hreg ha hb Vendpoint Vlocal)

/-- Positive components transported from the inner local slice to the global
outgoing ledger slice. -/
def afterWindowPositiveTransport
    (Vlocal : TamedField (D.chronologicalAfterSlice t ht))
    (Vendpoint : TamedField
      (SlabTamedField.sliceFLSAt
        D.signedOutput.cobordism.toLevelCobordismData
        (D.position.eventBracket t ht).after
        (D.position.eventBracket t ht).after_regular)) :
    Vlocal.SelectedDeltaTransport Vendpoint
      ((D.signedOutput.sliceSign (D.chronologicalAfterTime t ht)
        (D.chronologicalAfterTime_regular t ht)).positiveOrbitCollection Vlocal)
      ((D.signedOutput.sliceSign
        (D.position.eventBracket t ht).after
        (D.position.eventBracket t ht).after_regular).positiveOrbitCollection
          Vendpoint) := by
  let hreg := D.regularSlab_after_chronologicalWindow t ht
  let W := D.chronologicalAfterSlabField t ht
  have ha : D.chronologicalAfterTime t ht ∈
      Icc (D.chronologicalAfterTime t ht)
        (D.position.eventBracket t ht).after :=
    ⟨le_rfl, (D.chronologicalAfterTime_mem_bracket t ht).2.le⟩
  have hb : (D.position.eventBracket t ht).after ∈
      Icc (D.chronologicalAfterTime t ht)
        (D.position.eventBracket t ht).after :=
    ⟨(D.chronologicalAfterTime_mem_bracket t ht).2.le, le_rfl⟩
  let H := D.signedOutput.concreteRegularSlabFrameTransport
    W hreg ha hb Vlocal Vendpoint
  exact TamedField.SelectedDeltaTransport.ofDeltaTransport
    H.toDeltaTransport
    (D.signedOutput.sliceOrbitEquiv_mem_positive_iff
      W hreg ha hb Vlocal Vendpoint)

end ValueSeparatedSignedMorsePackage
end Submission
