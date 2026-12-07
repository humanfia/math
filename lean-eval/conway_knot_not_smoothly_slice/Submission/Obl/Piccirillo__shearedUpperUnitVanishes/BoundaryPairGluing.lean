-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/BoundaryPairGluing.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.BoundaryPairGluing

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

variable (r : Bool) (i : Fin 31)

private theorem memOld (k : Slots r i) : CompanionCut.code (port (cell r i) k.val) ∈ frontier r i.castSucc :=
  of_decide_eq_true ((attaches_at_frontier r i k.val).symm.trans k.property)

def attachIndex (k : Slots r i) : Fin (layout r i).before :=
  ⟨(frontier r i.castSucc).idxOf (CompanionCut.code (port (cell r i) k.val)),List.idxOf_lt_length_iff.mpr (memOld r i k)⟩

theorem attach_key (k : Slots r i) : frontKey r i.castSucc (attachIndex r i k) = CompanionCut.code (port (cell r i) k.val) :=
  List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (memOld r i k))

theorem attach_arc (k : Slots r i) : frontArc r i.castSucc (attachIndex r i k) = port (cell r i) k.val :=
  (congrArg decode (attach_key r i k)).trans (decode_code _)

private theorem attach_after (k : Fin 4) : touched r (i.val+1) (port (cell r i) k) = true :=
  (touched_next r i _).mpr (Or.inr ⟨k,rfl⟩)

theorem casesOf (G : Layout) (x : Fin (Size G)) : (∃ k, x = old G k) ∨ ∃ k, x = corner G k :=
  Fin.addCases (motive := fun x => (∃ k, x = old G k) ∨ ∃ k, x = corner G k)
    (fun k => Or.inl ⟨k,rfl⟩) (fun k => Or.inr ⟨k,rfl⟩) x

variable (s : Resolution braid) {T : Move} (M : IsMatching (layout r i).before T.source)

def oldEnd (k : Slots r i) : OpenArc M := M.owner (attachIndex r i k)

abbrev GluedPairs := Glued (oldEnd r i M) (newSlot s r i)

private def label (k : Fin 4) : Bool := localClass (decide (braid.word[cell r i] < 0)) (s (cell r i)) k

def read (x : Fin (Size (layout r i))) : GluedPairs r i s M :=
  Fin.addCases (fun k => leftComponent _ _ (M.owner k)) (fun k => rightComponent _ _ (label r i s k)) x

theorem read_old (k : Fin (layout r i).before) :
    read r i s M (old _ k) = leftComponent _ _ (M.owner k) := Fin.addCases_left _

theorem read_corner (k : Fin 4) :
    read r i s M (corner _ k) = rightComponent _ _ (label r i s k) := Fin.addCases_right _

private theorem old_corner {j : Fin (layout r i).before} {k : Fin 4}
    (eq : key r i (old _ j) = key r i (corner _ k)) :
    read r i s M (old _ j) = read r i s M (corner _ k) := by
  rw [old_key,corner_key] at eq
  have arcs : frontArc r i.castSucc j = port (cell r i) k :=
    (congrArg decode eq).trans (decode_code _)
  let b : Slots r i := ⟨k,arcs ▸ (boundaryPoint r i.castSucc j).property⟩
  have z : j = attachIndex r i b := frontKey_inj r i.castSucc (eq.trans (attach_key r i b).symm)
  rw [read_old,read_corner,z]
  exact at_port (oldEnd r i M) (newSlot s r i) b

private theorem read_key (x y : Fin (Size (layout r i))) (h : key r i x = key r i y) :
    read r i s M x = read r i s M y := by
  rcases casesOf _ x with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
    rcases casesOf _ y with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [old_key,old_key] at h
    rw [frontKey_inj r i.castSucc h]
  · exact old_corner r i s M h
  · exact (old_corner r i s M h.symm).symm
  · rw [corner_key,corner_key] at h
    have e : port (cell r i) j = port (cell r i) k := by
      simpa only [decode_code] using congrArg decode h
    rw [port_injective _ _ _ e]

private def first (b : Bool) : Fin 4 := if b then 1 else 0

private theorem label_first (b : Bool) : label r i s (first b) = b := by
  have h : ∀ n v b, localClass n v (first b) = b := by decide +kernel
  exact h _ _ _

variable (vert : T.vertical = decide (s (cell r i) = decide (braid.word[cell r i] < 0)))

include vert in
private theorem label_mate (k : Fin 4) : label r i s (quadMate T.vertical k) = label r i s k := by
  have h : ∀ n v k, localClass n v (quadMate (decide (v = n)) k) = localClass n v k := by decide +kernel
  rw [vert]
  exact h _ _ _

private theorem pair_old (k : Fin (layout r i).before) :
    pair (layout r i) T (old _ k).val = (old _ (M.mate k)).val := ite_eq_left k.isLt

private theorem pair_corner (k : Fin 4) :
    pair (layout r i) T (corner (layout r i) k).val = (corner (layout r i) (quadMate T.vertical k)).val := by
  simp [pair,corner,quadMate]

include vert in
private def toPairs : Pieces (layout r i) T → GluedPairs r i s M :=
  Quot.lift (read r i s M) (by
    intro x y h
    rcases h with h | h
    · rcases casesOf _ x with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · have e : y = old _ (M.mate k) := Fin.ext (h.symm.trans (pair_old r i M k))
        rw [e,read_old,read_old,M.owner_mate]
      · have e : y = corner _ (quadMate T.vertical k) := Fin.ext (h.symm.trans (pair_corner r i k))
        rw [e,read_corner,read_corner,label_mate r i s vert]
    · have e : wire r i x = y := Fin.ext h
      exact read_key r i s M _ _ ((wire_key r i x).symm.trans (congrArg (key r i) e)))

private theorem old_owner (k : Fin (layout r i).before) :
    Quot.mk (Stride (layout r i) T) (old _ (M.owner k).val) = Quot.mk _ (old _ k) := by
  unfold IsMatching.owner
  split
  · rfl
  · exact (Quot.sound (r := Stride (layout r i) T) (a := old _ k) (b := old _ (M.mate k)) (Or.inl (pair_old r i M k))).symm

include vert in
private theorem corner_first (k : Fin 4) :
    Quot.mk (Stride (layout r i) T) (corner _ (first (label r i s k))) = Quot.mk _ (corner _ k) := by
  have all : ∀ n v k, first (localClass n v k) = k ∨
      first (localClass n v k) = quadMate (decide (v = n)) k := by decide +kernel
  rcases all (decide (braid.word[cell r i] < 0)) (s (cell r i)) k with h | h
  · exact congrArg (fun j => Quot.mk _ (corner (layout r i) j)) h
  · have e : first (label r i s k) = quadMate T.vertical k := by rw [vert]; exact h
    rw [e]
    exact (Quot.sound (r := Stride (layout r i) T) (a := corner _ k) (b := corner _ (quadMate T.vertical k)) (Or.inl (pair_corner r i k))).symm

include vert in
private def fromPairs : GluedPairs r i s M → Pieces (layout r i) T :=
  (compatibleLabels (oldEnd r i M) (newSlot s r i) _).symm
    ⟨(fun k => Quot.mk _ (old (layout r i) k.val),fun b => Quot.mk _ (corner _ (first b))),by
      intro k
      change Quot.mk (Stride (layout r i) T) (old _ (M.owner (attachIndex r i k)).val) =
        Quot.mk _ (corner _ (first (label r i s k.val)))
      rw [old_owner,corner_first r i s vert]
      have eq : key r i (old _ (attachIndex r i k)) = key r i (corner _ k.val) :=
        (old_key r i _).trans ((attach_key r i k).trans (corner_key r i k.val).symm)
      rcases (key_eq r i _ _).mp eq with h | h
      · exact congrArg (Quot.mk _) h
      · exact Quot.sound (Or.inr (Fin.ext_iff.mp h))⟩

include vert in
/-- The two concrete representatives of a glued key, and the paired ends
of each local arc, present precisely the raw slot relation of the ledger. -/
def pairs : Pieces (layout r i) T ≃ GluedPairs r i s M where
  toFun := toPairs r i s M vert
  invFun := fromPairs r i s M vert
  left_inv x := by
    induction x using Quot.ind with
    | _ x =>
      change fromPairs r i s M vert (read r i s M x) = _
      rcases casesOf _ x with ⟨k,rfl⟩ | ⟨k,rfl⟩
      · rw [read_old]; exact old_owner r i M k
      · rw [read_corner]; exact corner_first r i s vert k
  right_inv x := by
    induction x using Quot.ind with
    | _ x =>
      rcases x with k | k
      · change read r i s M (old _ k.val) = _
        rw [read_old,M.owner_self]; rfl
      · change read r i s M (corner _ (first k)) = _
        rw [read_corner,label_first]; rfl

theorem pairs_slot (x : Fin (Size (layout r i))) :
    pairs r i s M vert (Quot.mk _ x) = read r i s M x := rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.BoundaryPairGluing
