import Mathlib
import Submission.DeltaFrameTransport
import Submission.EndpointDelta
import Submission.MorseEventSchedule

/-!
# Canonical delta transport between arbitrary regular slices

`RegularSlabEndpointDelta` identifies the two collar endpoints of a signed
cobordism.  A chronological Morse induction also needs the corresponding
statement at the intermediate regular slices separating consecutive events.
This file supplies that reusable form: on any closed interval containing no
critical time, the canonical positive delta of the two actual slice signs is
equal.
-/

noncomputable section

namespace Submission

open Set

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

namespace SignedFramedLevelCobordism

/-- Canonical positive delta is constant between any two endpoints of a
regular slab.  Unlike the collar-endpoint theorem, both sides are the genuine
dependent slice presentations at the supplied times. -/
theorem sliceSign_positiveDelta_eq_of_regularSlab
    (C : SignedFramedLevelCobordism S₀ S₁) {a b : ℝ}
    (hab : a ≤ b) (hreg : regularSlab C.cobordism.G a b) :
    (C.sliceSign a (hreg.sliceRegular ⟨le_rfl, hab⟩)).positiveDelta =
      (C.sliceSign b (hreg.sliceRegular ⟨hab, le_rfl⟩)).positiveDelta := by
  let D := C.cobordism.toLevelCobordismData
  let ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  let hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  let Xa := SlabTamedField.sliceFLSAt D a (hreg.sliceRegular ha)
  let Xb := SlabTamedField.sliceFLSAt D b (hreg.sliceRegular hb)
  let Va : TamedField Xa := Xa.exists_tamedField.some
  let Vb : TamedField Xb := Xb.exists_tamedField.some
  obtain ⟨W⟩ := exists_slabTamedField D hreg
  have htransport :
      (C.sliceSign a (hreg.sliceRegular ha)).positiveFramedDelta Va =
        (C.sliceSign b (hreg.sliceRegular hb)).positiveFramedDelta Vb :=
    C.positiveFramedDelta_eq_regularSlab W hreg ha hb Va Vb
  calc
    (C.sliceSign a (hreg.sliceRegular ha)).positiveDelta =
        (C.sliceSign a (hreg.sliceRegular ha)).positiveFramedDelta Va :=
      (C.sliceSign a (hreg.sliceRegular ha)).positiveDelta_eq Va
    _ = (C.sliceSign b (hreg.sliceRegular hb)).positiveFramedDelta Vb :=
      htransport
    _ = (C.sliceSign b (hreg.sliceRegular hb)).positiveDelta :=
      ((C.sliceSign b (hreg.sliceRegular hb)).positiveDelta_eq Vb).symm

/-- Event-schedule form: avoiding every listed event in `[a,b]` is enough to
transport canonical delta between the endpoint slices. -/
theorem sliceSign_positiveDelta_eq_of_avoid_eventTimes
    (C : SignedFramedLevelCobordism S₀ S₁)
    (P : MorsePosition C.cobordism) {a b : ℝ} (hab : a ≤ b)
    (ha : sliceRegular C.cobordism.G a)
    (hb : sliceRegular C.cobordism.G b)
    (havoid : ∀ t ∈ P.eventTimes, t ∉ Icc a b) :
    (C.sliceSign a ha).positiveDelta = (C.sliceSign b hb).positiveDelta := by
  let hreg : regularSlab C.cobordism.G a b :=
    (P.regularSlab_iff_avoid_eventTimes a b).2 havoid
  simpa only using C.sliceSign_positiveDelta_eq_of_regularSlab hab hreg

end SignedFramedLevelCobordism

end Submission
