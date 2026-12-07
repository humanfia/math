import Mathlib
import Submission.CanonicalRoundOrbitSlotPermutation
import Submission.ConcreteConfigurationSignedFramedOrbitMatching

/-!
# Canonical rematching by the actual signed/framed orbit equivalence

The ledger-induced orbit equivalence generally does not preserve the
independently chosen numerical canonical slots.  Its slot equivalence is first
converted to a self-permutation of the source slots and realized by the
adjacent-swap endpoint fold.  The usual affine translation then matches the
common numerical slots.  Their composite carries every source canonical
circle to the circle of its *actual* signed/frame-matched target orbit.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace SignedFramedOrbitEquiv

open CanonicalRoundOrbitSlotPermutation

variable {m : ℕ}
variable {X Y : FramedLevelSet (m + 2)}
variable {V : TamedField X} {W : TamedField Y}
variable {S : FiberSign X} {T : FiberSign Y}

/-- Equality of the total orbit counts supplied by the actual orbit
equivalence. -/
theorem cardEq (M : SignedFramedOrbitEquiv V W S T) :
    Fintype.card V.OrbitIndex = Fintype.card W.OrbitIndex :=
  Fintype.card_congr M.orbitEquiv

/-- The complete target-slot equivalence induced by the actual orbit map. -/
def inducedSlotEquiv (M : SignedFramedOrbitEquiv V W S T) :
    Fin (Fintype.card V.OrbitIndex) ≃
      Fin (Fintype.card W.OrbitIndex) :=
  (Fintype.equivFin V.OrbitIndex).symm.trans
    (M.orbitEquiv.trans (Fintype.equivFin W.OrbitIndex))

@[simp] theorem inducedSlotEquiv_orbitSlot
    (M : SignedFramedOrbitEquiv V W S T) (O : V.OrbitIndex) :
    M.inducedSlotEquiv (V.orbitSlot O) =
      W.orbitSlot (M.orbitEquiv O) := by
  simp [inducedSlotEquiv, TamedField.orbitSlot]

/-- Pull the target slot enumeration back to the source finite type. -/
def slotPermutation (M : SignedFramedOrbitEquiv V W S T) :
    Equiv.Perm (Fin (Fintype.card V.OrbitIndex)) :=
  M.inducedSlotEquiv.trans (finCongr M.cardEq).symm

/-- The residual affine match after the source slots have been permuted. -/
def numericSlotMatch (M : SignedFramedOrbitEquiv V W S T) :
    ConcreteConfigurationCanonicalRematching.SlotMatch V W :=
  ConcreteConfigurationCanonicalRematching.SlotMatch.ofCardEq M.cardEq

@[simp] theorem slotPermutation_orbitSlot
    (M : SignedFramedOrbitEquiv V W S T) (O : V.OrbitIndex) :
    M.slotPermutation (V.orbitSlot O) =
      (finCongr M.cardEq).symm (W.orbitSlot (M.orbitEquiv O)) := by
  simp [slotPermutation]

theorem slotPermutation_orbitSlot_val
    (M : SignedFramedOrbitEquiv V W S T) (O : V.OrbitIndex) :
    (M.slotPermutation (V.orbitSlot O)).val =
      (W.orbitSlot (M.orbitEquiv O)).val := by
  rw [M.slotPermutation_orbitSlot O]
  rfl

/-- After source relabelling, the numerical slot match is literally the
original signed/frame-preserving orbit equivalence. -/
theorem numericSlotMatch_orbitPerm
    (M : SignedFramedOrbitEquiv V W S T) (O : V.OrbitIndex) :
    M.numericSlotMatch.orbitEquiv
        (orbitPerm V M.slotPermutation O) =
      M.orbitEquiv O := by
  apply W.orbitSlot_injective
  apply Fin.ext
  calc
    (W.orbitSlot (M.numericSlotMatch.orbitEquiv
        (orbitPerm V M.slotPermutation O))).val =
        (V.orbitSlot (orbitPerm V M.slotPermutation O)).val :=
      (M.numericSlotMatch.slot_eq
        (orbitPerm V M.slotPermutation O)).symm
    _ = (M.slotPermutation (V.orbitSlot O)).val := by
      rw [orbitSlot_orbitPerm]
    _ = (W.orbitSlot (M.orbitEquiv O)).val :=
      M.slotPermutation_orbitSlot_val O

/-- First realize the true slot permutation, then apply the source-to-target
base-height translation. -/
def matchingAmbient (M : SignedFramedOrbitEquiv V W S T) (hm : 0 < m) :
    SmoothAmbientIsotopy (m + 2) :=
  (permutationAmbient X hm M.slotPermutation).followedBy
    (M.numericSlotMatch.ambient (by omega))

/-- The composite ambient endpoint follows the actual signed/frame-preserving
orbit matching, not the arbitrary numerical enumeration. -/
theorem matchingAmbient_circlePoint
    (M : SignedFramedOrbitEquiv V W S T) (hm : 0 < m)
    (O : V.OrbitIndex) (a : AddCircle (1 : ℝ)) :
    (M.matchingAmbient hm).forward 1
        (CanonicalRoundOrbit.circlePoint V (by omega) O a) =
      CanonicalRoundOrbit.circlePoint W (by omega) (M.orbitEquiv O) a := by
  rw [matchingAmbient, SmoothAmbientIsotopy.followedBy_forward,
    permutationAmbient_circlePoint,
    M.numericSlotMatch.ambient_circlePoint,
    M.numericSlotMatch_orbitPerm]

/-- Set-level component matching. -/
theorem matchingAmbient_target
    (M : SignedFramedOrbitEquiv V W S T) (hm : 0 < m)
    (O : V.OrbitIndex) :
    (M.matchingAmbient hm).forward 1 ''
        CanonicalRoundOrbit.target V (by omega) O =
      CanonicalRoundOrbit.target W (by omega) (M.orbitEquiv O) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (M.matchingAmbient_circlePoint hm O a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨CanonicalRoundOrbit.circlePoint V (by omega) O a,
      ⟨a, rfl⟩, M.matchingAmbient_circlePoint hm O a⟩

/-- The complete canonical union is matched from source to target. -/
theorem matchingAmbient_targetUnion
    (M : SignedFramedOrbitEquiv V W S T) (hm : 0 < m) :
    (M.matchingAmbient hm).forward 1 ''
        CanonicalRoundOrbit.targetUnion V (by omega) =
      CanonicalRoundOrbit.targetUnion W (by omega) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [CanonicalRoundOrbit.targetUnion] at hy ⊢
    obtain ⟨O, hyO⟩ := Set.mem_iUnion.mp hy
    apply Set.mem_iUnion.mpr
    refine ⟨M.orbitEquiv O, ?_⟩
    have himage : (M.matchingAmbient hm).forward 1 y ∈
        (M.matchingAmbient hm).forward 1 ''
          CanonicalRoundOrbit.target V (by omega) O :=
      ⟨y, hyO, rfl⟩
    rwa [M.matchingAmbient_target hm O] at himage
  · intro hx
    rw [CanonicalRoundOrbit.targetUnion] at hx
    obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
    let O : V.OrbitIndex := M.orbitEquiv.symm P
    have hxP' : x ∈ CanonicalRoundOrbit.target W (by omega)
        (M.orbitEquiv O) := by
      simpa [O] using hxP
    rw [← M.matchingAmbient_target hm O] at hxP'
    obtain ⟨y, hy, hyx⟩ := hxP'
    refine ⟨y, ?_, hyx⟩
    rw [CanonicalRoundOrbit.targetUnion]
    exact Set.mem_iUnion.mpr ⟨O, hy⟩

/-- Pulling back any presentation whose fiber is the source canonical union
produces the target canonical union. -/
theorem matchingAmbient_pullback_fiber
    (M : SignedFramedOrbitEquiv V W S T) (hm : 0 < m)
    (Z : FramedLevelSet (m + 2))
    (hZ : Z.fiber = CanonicalRoundOrbit.targetUnion V (by omega)) :
    ((M.matchingAmbient hm).pullback Z).fiber =
      CanonicalRoundOrbit.targetUnion W (by omega) := by
  rw [SmoothAmbientIsotopy.pullback_fiber, hZ,
    M.matchingAmbient_targetUnion hm]

end SignedFramedOrbitEquiv
end Submission
