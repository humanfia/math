import Mathlib
import Submission.MorseEventSchedule
import Submission.SignedMorseBridge
import Submission.StandardBirthFrameClass
import Submission.StandardSaddleFrameWinding

/-!
# Delta across one standard Morse event

The explicit birth and Cassini-saddle calculations live in different ambient
coordinate modules.  This file puts them behind one common geometric interface
and connects that interface to `StandardMorseEventAt` and `MorsePosition`.

There is one genuinely additional geometric input.  A `StandardMorseEventAt`
records the time quadratic form, but it does not record an identification of
the ambient normal framing (or of the exterior, unchanged orbit pieces) with
the explicit standard model.  `EventDeltaComparison` isolates exactly that
excision datum: equality of the two nearby slice deltas with the two standard
model deltas.  Once those two equalities are supplied, the local calculations
below prove invariance across the event with no further assumption.
-/

noncomputable section

open Set

namespace Submission

variable {n : ℕ}

/-! ## One common package for the literal local models -/

/-- A literal signed local Morse model whose endpoint delta equality has been
computed.  The cobordism field ensures that this is geometric data rather than
only a pair of abstract invariants. -/
structure LocalSignedEventModel (n : ℕ) where
  index : MorseIndexTwo
  source : FramedLevelSet n
  target : FramedLevelSet n
  sourceSign : FiberSign source
  targetSign : FiberSign target
  cobordism : SignedFramedLevelCobordism sourceSign targetSign
  delta_eq : sourceSign.positiveDelta = targetSign.positiveDelta

namespace LocalSignedEventModel

/-- Reverse a local event.  Birth becomes death, maximum becomes minimum, and
a saddle merge becomes a saddle split. -/
def reverseIndex : MorseIndexTwo → MorseIndexTwo
  | .minimum => .maximum
  | .saddle => .saddle
  | .maximum => .minimum

def reverse (D : LocalSignedEventModel n) : LocalSignedEventModel n where
  index := reverseIndex D.index
  source := D.target
  target := D.source
  sourceSign := D.targetSign
  targetSign := D.sourceSign
  cobordism := D.cobordism.reverse
  delta_eq := D.delta_eq.symm

/-- Transport a model across a propositional equality of dimensions. -/
def cast {n n' : ℕ} (h : n = n')
    (D : LocalSignedEventModel n) : LocalSignedEventModel n' :=
  h ▸ D

@[simp] theorem cast_index {n n' : ℕ} (h : n = n')
    (D : LocalSignedEventModel n) : (cast h D).index = D.index := by
  subst n'
  rfl

end LocalSignedEventModel

/-- The literal positive-definite birth, together with its completed frame
calculation.  Positivity of `m` is exactly the stable-frame hypothesis used by
`StandardBirthFrameClass`. -/
def standardBirthDeltaModel (m : ℕ) (hm : 0 < m) :
    LocalSignedEventModel (m + 1) where
  index := .minimum
  source := StandardBirth.sourceFLS m
  target := StandardBirth.targetFLS m
  sourceSign := StandardBirth.sourceSign m
  targetSign := StandardBirth.targetSign m
  cobordism := StandardBirth.signedCobordism m
  delta_eq := StandardBirth.source_target_positiveDelta_eq_of_pos hm
    (StandardBirth.targetFLS m).exists_tamedField.some

/-- The literal Cassini merge, together with the completed three-orbit frame
calculation. -/
def standardSaddleDeltaModel (m : ℕ) : LocalSignedEventModel (m + 2) where
  index := .saddle
  source := StandardSaddle.sourceFLS m
  target := StandardSaddle.targetFLS m
  sourceSign := StandardSaddle.sourceSign m
  targetSign := StandardSaddle.targetSign m
  cobordism := StandardSaddle.signedCobordism m
  delta_eq := StandardSaddle.standardSaddle_positiveDelta_eq m
    (StandardSaddle.sourceFLS m).exists_tamedField.some
    (StandardSaddle.targetFLS m).exists_tamedField.some

/-- In every codimension at least two, each of the three Morse indices has a
literal signed model with a proved endpoint-delta equality. -/
def standardDeltaModel (n : ℕ) (hn : 2 ≤ n) (index : MorseIndexTwo) :
    LocalSignedEventModel n := by
  have hn1 : 1 ≤ n := hn.trans' (by norm_num)
  cases index with
  | minimum =>
      exact LocalSignedEventModel.cast (Nat.sub_add_cancel hn1)
        (standardBirthDeltaModel (n - 1) (by omega))
  | saddle =>
      exact LocalSignedEventModel.cast (Nat.sub_add_cancel hn)
        (standardSaddleDeltaModel (n - 2))
  | maximum =>
      exact LocalSignedEventModel.cast (Nat.sub_add_cancel hn1)
        (standardBirthDeltaModel (n - 1) (by omega)).reverse

@[simp] theorem standardDeltaModel_index (n : ℕ) (hn : 2 ≤ n)
    (index : MorseIndexTwo) :
    (standardDeltaModel n hn index).index = index := by
  cases index <;> simp only [standardDeltaModel,
    LocalSignedEventModel.cast_index] <;> rfl

namespace StandardMorseEventAt

/-- Select the already-verified literal delta model from the Morse index stored
in an exact event chart. -/
def deltaModel {C : FramedLevelCobordism n}
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt C center) (hn : 2 ≤ n) :
    LocalSignedEventModel n :=
  standardDeltaModel n hn M.index

@[simp] theorem deltaModel_index {C : FramedLevelCobordism n}
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt C center) (hn : 2 ≤ n) :
    (M.deltaModel hn).index = M.index :=
  standardDeltaModel_index n hn M.index

end StandardMorseEventAt

/-! ## The exact local-to-global comparison needed at one event -/

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- The induction-relevant content of one isolated event: regular slices on
the two sides, isolation of the chosen critical point, and equality of the
*complete* slice deltas.  This deliberately does not identify a complete slice
with a bare local model; unchanged exterior components may contribute a
nonzero common summand. -/
structure EventDeltaCrossing
    (C : SignedFramedLevelCobordism S₀ S₁)
    (center : EuclideanSpace ℝ (Fin (n + 2))) where
  before : ℝ
  after : ℝ
  before_lt : before < tcoord center
  lt_after : tcoord center < after
  before_regular : sliceRegular C.cobordism.G before
  after_regular : sliceRegular C.cobordism.G after
  isolates : ∀ v, v ∈ timeCritical C.cobordism.G →
    tcoord v ∈ Icc before after → v = center
  delta_eq :
    (C.sliceSign before before_regular).positiveDelta =
      (C.sliceSign after after_regular).positiveDelta

/-- Nearby regular slices on the two sides of a chosen standard event, together
with the two delta identifications supplied by framed local excision.

`isolates` is not needed for the three-line equality proof, but is included so
that the package can be consumed without strengthening by chronological finite
event induction: the closed interval contains precisely the chosen event. -/
structure EventDeltaComparison
    (C : SignedFramedLevelCobordism S₀ S₁)
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt C.cobordism center)
    (D : LocalSignedEventModel n) where
  before : ℝ
  after : ℝ
  before_lt : before < tcoord center
  lt_after : tcoord center < after
  before_regular : sliceRegular C.cobordism.G before
  after_regular : sliceRegular C.cobordism.G after
  isolates : ∀ v, v ∈ timeCritical C.cobordism.G →
    tcoord v ∈ Icc before after → v = center
  source_delta :
    (C.sliceSign before before_regular).positiveDelta =
      D.sourceSign.positiveDelta
  target_delta :
    (C.sliceSign after after_regular).positiveDelta =
      D.targetSign.positiveDelta

namespace EventDeltaComparison

/-- **One-event delta theorem.**  The explicit birth/saddle computation is the
middle equality; framed excision supplies only the two comparison equalities. -/
theorem slice_positiveDelta_eq
    (C : SignedFramedLevelCobordism S₀ S₁)
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt C.cobordism center)
    (D : LocalSignedEventModel n)
    (K : EventDeltaComparison C M D) :
    (C.sliceSign K.before K.before_regular).positiveDelta =
      (C.sliceSign K.after K.after_regular).positiveDelta := by
  calc
    (C.sliceSign K.before K.before_regular).positiveDelta =
        D.sourceSign.positiveDelta := K.source_delta
    _ = D.targetSign.positiveDelta := D.delta_eq
    _ = (C.sliceSign K.after K.after_regular).positiveDelta := K.target_delta.symm

/-- Forget the overly strong local-model identifications and retain the
complete-slice crossing used by chronological induction. -/
def toEventDeltaCrossing
    (C : SignedFramedLevelCobordism S₀ S₁)
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt C.cobordism center)
    (D : LocalSignedEventModel n)
    (K : EventDeltaComparison C M D) : EventDeltaCrossing C center where
  before := K.before
  after := K.after
  before_lt := K.before_lt
  lt_after := K.lt_after
  before_regular := K.before_regular
  after_regular := K.after_regular
  isolates := K.isolates
  delta_eq := K.slice_positiveDelta_eq C M D

end EventDeltaComparison

/-! ## Chronological access through `MorsePosition` -/

namespace MorsePosition

variable {C : SignedFramedLevelCobordism S₀ S₁}

/-- The literal model selected for the event at chronological time `t`. -/
def eventDeltaModel (P : MorsePosition C.cobordism)
    (hn : 2 ≤ n) (t : ℝ) (ht : t ∈ P.eventTimes) :
    LocalSignedEventModel n :=
  (P.eventModel t ht).deltaModel hn

@[simp] theorem eventDeltaModel_index (P : MorsePosition C.cobordism)
    (hn : 2 ≤ n) (t : ℝ) (ht : t ∈ P.eventTimes) :
    (P.eventDeltaModel hn t ht).index = (P.eventModel t ht).index :=
  (P.eventModel t ht).deltaModel_index hn

/-- A family of framed-excision comparisons, one for every listed event.  This
is the precise local input still required by finite chronological induction. -/
abbrev EventDeltaComparisons (P : MorsePosition C.cobordism) (hn : 2 ≤ n) :=
  ∀ (t : ℝ) (ht : t ∈ P.eventTimes),
    Nonempty (EventDeltaComparison C (P.eventModel t ht)
      (P.eventDeltaModel hn t ht))

/-- Complete-slice crossings, one for every event.  This is the correct input
for the finite chronological induction when exterior components are present. -/
abbrev EventDeltaCrossings (P : MorsePosition C.cobordism) :=
  ∀ (t : ℝ) (ht : t ∈ P.eventTimes),
    Nonempty (EventDeltaCrossing C (P.eventCenter t ht))

/-- Legacy model comparisons yield complete-slice crossings. -/
theorem eventDeltaCrossingsOfComparisons
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (K : P.EventDeltaComparisons hn) : P.EventDeltaCrossings := by
  intro t ht
  exact ⟨(K t ht).some.toEventDeltaCrossing C (P.eventModel t ht)
    (P.eventDeltaModel hn t ht)⟩

/-- Extract the delta equality across a particular event from an induction-ready
family of comparisons. -/
theorem slice_positiveDelta_eq_at_event
    (P : MorsePosition C.cobordism) (hn : 2 ≤ n)
    (K : P.EventDeltaComparisons hn)
    (t : ℝ) (ht : t ∈ P.eventTimes) :
    let E := (K t ht).some
    (C.sliceSign E.before E.before_regular).positiveDelta =
      (C.sliceSign E.after E.after_regular).positiveDelta := by
  dsimp
  exact (K t ht).some.slice_positiveDelta_eq C (P.eventModel t ht)
    (P.eventDeltaModel hn t ht)

end MorsePosition

end Submission
