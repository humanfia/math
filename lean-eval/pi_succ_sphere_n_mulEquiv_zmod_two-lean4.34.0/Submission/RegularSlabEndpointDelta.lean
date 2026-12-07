import Mathlib
import Submission.DeltaFrameTransport
import Submission.EndpointDelta

/-!
# Endpoint delta invariance for a cobordism without Morse events

This is the base case of the global Morse induction.  When the whole interval
is one regular slab, the constructed time flow transports orbit frames and the
endpoint identification turns the slice statement into equality of the source
and target signed invariants.
-/

noncomputable section

namespace Submission

variable {n : ℕ}
variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

namespace SignedFramedLevelCobordism

/-- If the compact middle critical locus is empty, collar regularity upgrades
to regularity of the whole cobordism interval. -/
theorem regularSlab_zero_one_of_coreCriticalPoints_eq_empty
    (C : SignedFramedLevelCobordism S₀ S₁)
    (hcrit : coreCriticalPoints C.cobordism = ∅) :
    regularSlab C.cobordism.G 0 1 := by
  intro t ht htcritical
  obtain ⟨v, hvcritical, hvt⟩ := htcritical
  by_cases hleft : t ≤ (1 / 4 : ℝ)
  · exact hvcritical.2
      ((C.cobordism.sliceRegular_of_le_quarter hleft) v hvcritical.1 hvt)
  by_cases hright : (3 / 4 : ℝ) ≤ t
  · exact hvcritical.2
      ((C.cobordism.sliceRegular_of_three_quarter_le hright) v hvcritical.1 hvt)
  · have hvcore : v ∈ coreCriticalPoints C.cobordism := by
      refine ⟨hvcritical, ?_⟩
      change tcoord v ∈ Set.Icc (1 / 4 : ℝ) (3 / 4 : ℝ)
      rw [hvt]
      exact ⟨le_of_lt (lt_of_not_ge hleft), le_of_lt (lt_of_not_ge hright)⟩
    simpa [hcrit] using hvcore

/-- A signed cobordism with no critical time between `0` and `1` preserves the
canonical positive framed invariant at its actual endpoints. -/
theorem positiveDelta_eq_of_regularSlab
    (C : SignedFramedLevelCobordism S₀ S₁)
    (hreg : regularSlab C.cobordism.G 0 1) :
    S₀.positiveDelta = S₁.positiveDelta := by
  let D := C.cobordism.toLevelCobordismData
  let h0 : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let h1 : (1 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let Xzero := SlabTamedField.sliceFLSAt D 0 (hreg.sliceRegular h0)
  let Xone := SlabTamedField.sliceFLSAt D 1 (hreg.sliceRegular h1)
  let Vzero : TamedField Xzero := Xzero.exists_tamedField.some
  let Vone : TamedField Xone := Xone.exists_tamedField.some
  obtain ⟨W⟩ := exists_slabTamedField D hreg
  have htransport :
      (C.sliceSign 0 (hreg.sliceRegular h0)).positiveFramedDelta Vzero =
        (C.sliceSign 1 (hreg.sliceRegular h1)).positiveFramedDelta Vone :=
    C.positiveFramedDelta_eq_regularSlab W hreg h0 h1 Vzero Vone
  calc
    S₀.positiveDelta =
        (C.sliceSign 0 (hreg.sliceRegular h0)).positiveDelta :=
      C.sliceSign_zero_positiveDelta.symm
    _ = (C.sliceSign 0 (hreg.sliceRegular h0)).positiveFramedDelta Vzero :=
      (C.sliceSign 0 (hreg.sliceRegular h0)).positiveDelta_eq Vzero
    _ = (C.sliceSign 1 (hreg.sliceRegular h1)).positiveFramedDelta Vone :=
      htransport
    _ = (C.sliceSign 1 (hreg.sliceRegular h1)).positiveDelta :=
      ((C.sliceSign 1 (hreg.sliceRegular h1)).positiveDelta_eq Vone).symm
    _ = S₁.positiveDelta := C.sliceSign_one_positiveDelta

/-- Base case for global Morse induction, stated using the compact critical
locus used by `LabeledMorsePosition`. -/
theorem positiveDelta_eq_of_coreCriticalPoints_eq_empty
    (C : SignedFramedLevelCobordism S₀ S₁)
    (hcrit : coreCriticalPoints C.cobordism = ∅) :
    S₀.positiveDelta = S₁.positiveDelta :=
  C.positiveDelta_eq_of_regularSlab
    (C.regularSlab_zero_one_of_coreCriticalPoints_eq_empty hcrit)

end SignedFramedLevelCobordism

end Submission
