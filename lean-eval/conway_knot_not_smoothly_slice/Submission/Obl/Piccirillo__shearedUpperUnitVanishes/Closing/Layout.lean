-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/Layout.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Slots

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open Submission.Obl.Piccirillo__leeBoundariesAreCycles

/-- A boundary slot belongs to the unique piece whose incidence mask contains it. -/
def slotIndex (S : Surface) (bits : Piece → ℕ) (i : ℕ) : ℕ :=
  S.pieces.findIdx fun p => (bits p).testBit i

def SlotSpec (S : Surface) (bits : Piece → ℕ) (n : ℕ) : Prop :=
  (∀ j : Fin S.pieces.length, bits (S.pieces.get j) < 2^n) ∧
  (∀ i : Fin n, slotIndex S bits i < S.pieces.length) ∧
  ∀ (i : Fin n) (j : Fin S.pieces.length),
    (bits (S.pieces.get j)).testBit i ↔ slotIndex S bits i = j.val

def SlotSpec.owner {S : Surface} {bits : Piece → ℕ} {n : ℕ} (h : SlotSpec S bits n) (i : Fin n) :
    Fin S.pieces.length := ⟨slotIndex S bits i, h.2.1 i⟩

theorem SlotSpec.assigned {S : Surface} {bits : Piece → ℕ} {n : ℕ} (h : SlotSpec S bits n)
    (i : Fin n) (j : Fin S.pieces.length) :
    (bits (S.pieces.get j)).testBit i ↔ h.owner i = j :=
  (h.2.2 i j).trans ⟨fun e => Fin.ext e, congrArg Fin.val⟩

/-- Each disk has one arc for every two ports in its boundary circle. -/
def diskExponent (circs : List ℕ) (i : Fin circs.length) := pop (circs.get i) / 2 - 1

def exponentAt (circs : List ℕ) (bits : ℕ) :=
  ∑ i : Fin circs.length, if bits.testBit i then diskExponent circs i else 0

theorem SlotSpec.fiber_exponent {S : Surface} (circs : List ℕ) {bits : Piece → ℕ}
    (h : SlotSpec S bits circs.length) (j : Fin S.pieces.length) :
    fiberSum h.owner (diskExponent circs) j = exponentAt circs (bits (S.pieces.get j)) := by
  simp only [fiberSum, exponentAt, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => if_congr (h.assigned i j).symm rfl rfl

structure Layout where
  shape : Surface
  left : List ℕ
  right : List ℕ
  input : List ℕ
  output : List ℕ

def layout (n a b r s : ℕ) : Layout :=
  ⟨surface n a b r s, circles n [a,b], circles n [r,s], circles n [a,r], circles n [b,s]⟩

def Layout.Valid (T : Layout) : Prop :=
  SlotSpec T.shape Piece.leftDots T.left.length ∧ SlotSpec T.shape Piece.rightDots T.right.length ∧
  SlotSpec T.shape Piece.inputs T.input.length ∧ SlotSpec T.shape Piece.outputs T.output.length ∧
  ∀ j : Fin T.shape.pieces.length, let p := T.shape.pieces.get j
    p.Balanced ∧ exponentAt T.left p.leftDots + exponentAt T.right p.rightDots = p.diskPower

local instance (T : Layout) : Decidable T.Valid := by
  unfold Layout.Valid SlotSpec Piece.Balanced
  infer_instance

def Layout.check (T : Layout) : Bool := decide T.Valid

theorem Layout.valid_of_check (T : Layout) (h : T.check = true) : T.Valid := by
  unfold check at h
  exact of_decide_eq_true h

def Layout.incidence (T : Layout) (h : T.Valid) : Incidence T.shape
    (Fin T.left.length) (Fin T.right.length) (Fin T.input.length) (Fin T.output.length) :=
  ⟨h.1.owner,h.2.1.owner,h.2.2.1.owner,h.2.2.2.1.owner⟩

theorem Layout.fourier (T : Layout) (h : T.Valid) (l r x y : ℕ) :
    (T.shape.entry l r x y : ℂ) =
      ∑ c : Fin T.shape.pieces.length → Bool,
        diskCharacter (c ∘ (T.incidence h).left) (fun i => l.testBit i) (diskExponent T.left) *
        diskCharacter (c ∘ (T.incidence h).right) (fun i => r.testBit i) (diskExponent T.right) *
        dualTensorCoeff (c ∘ (T.incidence h).input) (fun i => x.testBit i) *
        tensorCoeff (c ∘ (T.incidence h).output) (fun i => y.testBit i) := by
  apply T.shape.entry_eq_fourier (T.incidence h)
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact (h.2.2.2.2 j).1
  · intro j
    dsimp only [incidence]
    rw [h.1.fiber_exponent,h.2.1.fiber_exponent]
    exact (h.2.2.2.2 j).2
  · intro j
    exact fiberSum_size _ j _ (h.2.2.1.1 j) (fun i => h.2.2.1.assigned i j)
  · intro j
    exact fiberSum_size _ j _ (h.2.2.2.1.1 j) (fun i => h.2.2.2.1.assigned i j)
  · intro j
    dsimp only [incidence,Piece.signPower]
    rw [fiberSum_mask _ j _ (h.1.1 j) (fun i => h.1.assigned i j),
      fiberSum_mask _ j _ (h.2.1.1 j) (fun i => h.2.1.assigned i j),
      fiberSum_mask _ j _ (h.2.2.1.1 j) (fun i => h.2.2.1.assigned i j),
      fiberSum_mask _ j _ (h.2.2.2.1.1 j) (fun i => h.2.2.2.1.assigned i j)]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
