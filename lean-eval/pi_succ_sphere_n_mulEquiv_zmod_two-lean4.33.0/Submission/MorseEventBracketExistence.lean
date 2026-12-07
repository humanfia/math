import Mathlib
import Submission.MorseEventExcision

/-!
# Canonical regular brackets around finite Morse events

A `MorsePosition` has finitely many pairwise distinct critical times.  Hence
every listed event has two nearby regular times whose closed interval contains
no other critical point.  This file constructs those times, so framed excision
no longer has to assume its chronological bracket, regularity, or isolation.

The remaining event input is purely orbit-level: local component transport to
the literal birth/saddle model and unchanged exterior component transport.
-/

noncomputable section

open Set

namespace Submission

variable {n : ℕ}

/-! ## Brackets from finiteness of the event schedule -/

/-- Two regular slices isolating one listed Morse event. -/
structure MorseEventBracket {C : FramedLevelCobordism n}
    (P : MorsePosition C) (t : ℝ) (ht : t ∈ P.eventTimes) where
  before : ℝ
  after : ℝ
  before_lt : before < tcoord (P.eventCenter t ht)
  lt_after : tcoord (P.eventCenter t ht) < after
  symmetric : tcoord (P.eventCenter t ht) - before =
    after - tcoord (P.eventCenter t ht)
  before_regular : sliceRegular C.G before
  after_regular : sliceRegular C.G after
  isolates : ∀ v, v ∈ timeCritical C.G →
    tcoord v ∈ Icc before after → v = P.eventCenter t ht

namespace MorsePosition

variable {C : FramedLevelCobordism n}

/-- Finiteness and distinct critical times provide an isolating regular
bracket around every event. -/
theorem exists_eventBracket (P : MorsePosition C) (t : ℝ)
    (ht : t ∈ P.eventTimes) : Nonempty (MorseEventBracket P t ht) := by
  let other : Set ℝ := ↑(P.eventTimes.erase t)
  have hotherFinite : other.Finite := (P.eventTimes.erase t).finite_toSet
  have hotherClosed : IsClosed other := hotherFinite.isClosed
  have htOther : t ∈ otherᶜ := by
    simp [other]
  obtain ⟨epsilon, hEpsilon, hball⟩ :=
    Metric.isOpen_iff.mp hotherClosed.isOpen_compl t htOther
  let before := t - epsilon / 2
  let after := t + epsilon / 2
  have hhalf : 0 < epsilon / 2 := by positivity
  have hbeforeBall : before ∈ Metric.ball t epsilon := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [before]
    rw [show t - epsilon / 2 - t = -(epsilon / 2) by ring,
      abs_neg, abs_of_pos hhalf]
    linarith
  have hafterBall : after ∈ Metric.ball t epsilon := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [after]
    rw [show t + epsilon / 2 - t = epsilon / 2 by ring,
      abs_of_pos hhalf]
    linarith
  have hbeforeNot : before ∉ P.eventTimes := by
    intro hmem
    have hne : before ≠ t := by dsimp [before]; linarith
    have herase : before ∈ other := by
      change before ∈ P.eventTimes.erase t
      exact Finset.mem_erase.mpr ⟨hne, hmem⟩
    exact (hball hbeforeBall) herase
  have hafterNot : after ∉ P.eventTimes := by
    intro hmem
    have hne : after ≠ t := by dsimp [after]; linarith
    have herase : after ∈ other := by
      change after ∈ P.eventTimes.erase t
      exact Finset.mem_erase.mpr ⟨hne, hmem⟩
    exact (hball hafterBall) herase
  refine ⟨{
    before := before
    after := after
    before_lt := ?_
    lt_after := ?_
    symmetric := ?_
    before_regular := (P.sliceRegular_iff_not_mem_eventTimes before).2 hbeforeNot
    after_regular := (P.sliceRegular_iff_not_mem_eventTimes after).2 hafterNot
    isolates := ?_
  }⟩
  · rw [P.eventCenter_time t ht]
    dsimp [before]
    linarith
  · rw [P.eventCenter_time t ht]
    dsimp [after]
    linarith
  · rw [P.eventCenter_time t ht]
    dsimp [before, after]
    ring
  · intro v hvCritical hvInterval
    have hvCore : v ∈ coreCriticalPoints C :=
      C.timeCritical_subset_coreCriticalPoints hvCritical
    have hvEvent : tcoord v ∈ P.eventTimes := by
      rw [P.mem_eventTimes_iff]
      exact ⟨v, hvCore, rfl⟩
    have hvTime : tcoord v = t := by
      by_contra hne
      have hvErase : tcoord v ∈ other := by
        change tcoord v ∈ P.eventTimes.erase t
        exact Finset.mem_erase.mpr ⟨hne, hvEvent⟩
      have hvAbs : |tcoord v - t| ≤ epsilon / 2 := by
        rw [abs_le]
        dsimp [before, after] at hvInterval
        constructor <;> linarith [hvInterval.1, hvInterval.2]
      have hvBall : tcoord v ∈ Metric.ball t epsilon := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hvAbs.trans_lt (by linarith)
      exact (hball hvBall) hvErase
    apply P.distinct_times hvCore (P.eventCenter_mem_coreCriticalPoints t ht)
    rw [hvTime, P.eventCenter_time t ht]

/-- A canonical choice of the bracket just proved to exist. -/
def eventBracket (P : MorsePosition C) (t : ℝ) (ht : t ∈ P.eventTimes) :
    MorseEventBracket P t ht :=
  (P.exists_eventBracket t ht).some

end MorsePosition

namespace MorseEventBracket

variable {C : FramedLevelCobordism n}
variable {P : MorsePosition C} {t : ℝ} {ht : t ∈ P.eventTimes}

/-- The positive Morse-coordinate radius represented by a symmetric event
bracket. -/
def modelRadius (B : MorseEventBracket P t ht) : ℝ :=
  Real.sqrt (tcoord (P.eventCenter t ht) - B.before)

theorem modelRadius_pos (B : MorseEventBracket P t ht) :
    0 < B.modelRadius := by
  rw [modelRadius, Real.sqrt_pos]
  exact sub_pos.mpr B.before_lt

theorem modelRadius_sq (B : MorseEventBracket P t ht) :
    B.modelRadius ^ 2 = tcoord (P.eventCenter t ht) - B.before := by
  rw [modelRadius]
  exact Real.sq_sqrt (sub_nonneg.mpr B.before_lt.le)

/-- The before slice is exactly the negative standard-Morse slice at the
bracket radius. -/
theorem before_eq_center_sub_modelRadius_sq
    (B : MorseEventBracket P t ht) :
    B.before = tcoord (P.eventCenter t ht) - B.modelRadius ^ 2 := by
  rw [B.modelRadius_sq]
  ring

/-- The after slice is the corresponding positive standard-Morse slice. -/
theorem after_eq_center_add_modelRadius_sq
    (B : MorseEventBracket P t ht) :
    B.after = tcoord (P.eventCenter t ht) + B.modelRadius ^ 2 := by
  rw [B.modelRadius_sq]
  linarith [B.symmetric]

end MorseEventBracket

/-! ## The reduced orbit-only excision input -/

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- After choosing the canonical regular bracket, the only remaining excision
data consists of component transports. -/
structure FramedEventOrbitTransportData
    (C : SignedFramedLevelCobordism S₀ S₁)
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (t : ℝ) (ht : t ∈ P.eventTimes) where
  beforeField : TamedField
    (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
      (P.eventBracket t ht).before (P.eventBracket t ht).before_regular)
  afterField : TamedField
    (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
      (P.eventBracket t ht).after (P.eventBracket t ht).after_regular)
  sourceField : TamedField (P.eventDeltaModel hn t ht).source
  targetField : TamedField (P.eventDeltaModel hn t ht).target
  beforeLocal : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))
  afterLocal : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))
  beforeLocal_positive : beforeLocal ⊆
    (C.sliceSign (P.eventBracket t ht).before
      (P.eventBracket t ht).before_regular).positiveOrbitCollection beforeField
  afterLocal_positive : afterLocal ⊆
    (C.sliceSign (P.eventBracket t ht).after
      (P.eventBracket t ht).after_regular).positiveOrbitCollection afterField
  sourceLocalTransport : beforeField.SelectedDeltaTransport sourceField
    beforeLocal
    ((P.eventDeltaModel hn t ht).sourceSign.positiveOrbitCollection sourceField)
  targetLocalTransport : afterField.SelectedDeltaTransport targetField
    afterLocal
    ((P.eventDeltaModel hn t ht).targetSign.positiveOrbitCollection targetField)
  exteriorTransport : beforeField.SelectedDeltaTransport afterField
    ((C.sliceSign (P.eventBracket t ht).before
      (P.eventBracket t ht).before_regular).positiveOrbitCollection beforeField \
        beforeLocal)
    ((C.sliceSign (P.eventBracket t ht).after
      (P.eventBracket t ht).after_regular).positiveOrbitCollection afterField \
        afterLocal)

namespace FramedEventOrbitTransportData

variable {C : SignedFramedLevelCobordism S₀ S₁}
variable {P : MorsePosition C.cobordism} {hn : 2 ≤ n}
variable {t : ℝ} {ht : t ∈ P.eventTimes}

/-- Add the automatically constructed chronological bracket to the orbit-only
input, obtaining the existing full framed-excision record. -/
def toFramedEventExcisionData
    (D : FramedEventOrbitTransportData C P hn t ht) :
    FramedEventExcisionData C (P.eventModel t ht)
      (P.eventDeltaModel hn t ht) where
  before := (P.eventBracket t ht).before
  after := (P.eventBracket t ht).after
  before_lt := (P.eventBracket t ht).before_lt
  lt_after := (P.eventBracket t ht).lt_after
  before_regular := (P.eventBracket t ht).before_regular
  after_regular := (P.eventBracket t ht).after_regular
  isolates := (P.eventBracket t ht).isolates
  beforeField := D.beforeField
  afterField := D.afterField
  sourceField := D.sourceField
  targetField := D.targetField
  beforeLocal := D.beforeLocal
  afterLocal := D.afterLocal
  beforeLocal_positive := D.beforeLocal_positive
  afterLocal_positive := D.afterLocal_positive
  sourceLocalTransport := D.sourceLocalTransport
  targetLocalTransport := D.targetLocalTransport
  exteriorTransport := D.exteriorTransport

end FramedEventOrbitTransportData

/-! ## Canonical tamed fields and the component-only kernel -/

namespace MorsePosition

variable {C : SignedFramedLevelCobordism S₀ S₁}

/-- A canonical tamed field on the incoming regular slice of an event. -/
def eventBeforeField (P : MorsePosition C.cobordism)
    (t : ℝ) (ht : t ∈ P.eventTimes) : TamedField
    (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
      (P.eventBracket t ht).before (P.eventBracket t ht).before_regular) :=
  (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
    (P.eventBracket t ht).before
    (P.eventBracket t ht).before_regular).exists_tamedField.some

/-- A canonical tamed field on the outgoing regular slice of an event. -/
def eventAfterField (P : MorsePosition C.cobordism)
    (t : ℝ) (ht : t ∈ P.eventTimes) : TamedField
    (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
      (P.eventBracket t ht).after (P.eventBracket t ht).after_regular) :=
  (SlabTamedField.sliceFLSAt C.cobordism.toLevelCobordismData
    (P.eventBracket t ht).after
    (P.eventBracket t ht).after_regular).exists_tamedField.some

/-- Canonical tamed field on the literal incoming local model. -/
def eventSourceField (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (t : ℝ) (ht : t ∈ P.eventTimes) :
    TamedField (P.eventDeltaModel hn t ht).source :=
  (P.eventDeltaModel hn t ht).source.exists_tamedField.some

/-- Canonical tamed field on the literal outgoing local model. -/
def eventTargetField (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (t : ℝ) (ht : t ∈ P.eventTimes) :
    TamedField (P.eventDeltaModel hn t ht).target :=
  (P.eventDeltaModel hn t ht).target.exists_tamedField.some

end MorsePosition

/-- With brackets and tamed fields constructed automatically, the irreducible
event-excision input is three component transports and the two selected local
component families. -/
structure FramedEventComponentTransportData
    (C : SignedFramedLevelCobordism S₀ S₁)
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (t : ℝ) (ht : t ∈ P.eventTimes) where
  beforeLocal : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))
  afterLocal : Set (Set (EuclideanSpace ℝ (Fin (n + 1))))
  beforeLocal_positive : beforeLocal ⊆
    (C.sliceSign (P.eventBracket t ht).before
      (P.eventBracket t ht).before_regular).positiveOrbitCollection
        (P.eventBeforeField t ht)
  afterLocal_positive : afterLocal ⊆
    (C.sliceSign (P.eventBracket t ht).after
      (P.eventBracket t ht).after_regular).positiveOrbitCollection
        (P.eventAfterField t ht)
  sourceLocalTransport : (P.eventBeforeField t ht).SelectedDeltaTransport
    (P.eventSourceField hn t ht) beforeLocal
    ((P.eventDeltaModel hn t ht).sourceSign.positiveOrbitCollection
      (P.eventSourceField hn t ht))
  targetLocalTransport : (P.eventAfterField t ht).SelectedDeltaTransport
    (P.eventTargetField hn t ht) afterLocal
    ((P.eventDeltaModel hn t ht).targetSign.positiveOrbitCollection
      (P.eventTargetField hn t ht))
  exteriorTransport : (P.eventBeforeField t ht).SelectedDeltaTransport
    (P.eventAfterField t ht)
    ((C.sliceSign (P.eventBracket t ht).before
      (P.eventBracket t ht).before_regular).positiveOrbitCollection
        (P.eventBeforeField t ht) \ beforeLocal)
    ((C.sliceSign (P.eventBracket t ht).after
      (P.eventBracket t ht).after_regular).positiveOrbitCollection
        (P.eventAfterField t ht) \ afterLocal)

namespace FramedEventComponentTransportData

variable {C : SignedFramedLevelCobordism S₀ S₁}
variable {P : MorsePosition C.cobordism} {hn : 2 ≤ n}
variable {t : ℝ} {ht : t ∈ P.eventTimes}

/-- Reinsert the canonically chosen tamed fields. -/
def toOrbitTransportData
    (D : FramedEventComponentTransportData C P hn t ht) :
    FramedEventOrbitTransportData C P hn t ht where
  beforeField := P.eventBeforeField t ht
  afterField := P.eventAfterField t ht
  sourceField := P.eventSourceField hn t ht
  targetField := P.eventTargetField hn t ht
  beforeLocal := D.beforeLocal
  afterLocal := D.afterLocal
  beforeLocal_positive := D.beforeLocal_positive
  afterLocal_positive := D.afterLocal_positive
  sourceLocalTransport := D.sourceLocalTransport
  targetLocalTransport := D.targetLocalTransport
  exteriorTransport := D.exteriorTransport

/-- Direct conversion to the existing full event-excision package. -/
def toFramedEventExcisionData
    (D : FramedEventComponentTransportData C P hn t ht) :
    FramedEventExcisionData C (P.eventModel t ht)
      (P.eventDeltaModel hn t ht) :=
  D.toOrbitTransportData.toFramedEventExcisionData

end FramedEventComponentTransportData

namespace MorsePosition

variable {C : SignedFramedLevelCobordism S₀ S₁}

/-- Orbit-only transport at every event now suffices for the existing framed
excision family. -/
theorem framedEventExcisions_of_orbitTransports
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (K : ∀ (t : ℝ) (ht : t ∈ P.eventTimes),
      Nonempty (FramedEventOrbitTransportData C P hn t ht)) :
    P.FramedEventExcisions hn := by
  intro t ht
  exact ⟨(K t ht).some.toFramedEventExcisionData⟩

/-- Component transports alone now give all event excisions. -/
theorem framedEventExcisions_of_componentTransports
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (K : ∀ (t : ℝ) (ht : t ∈ P.eventTimes),
      Nonempty (FramedEventComponentTransportData C P hn t ht)) :
    P.FramedEventExcisions hn := by
  intro t ht
  exact ⟨(K t ht).some.toFramedEventExcisionData⟩

end MorsePosition

end Submission
