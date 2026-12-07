-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawDiskChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.BoundaryPairGluing
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluingSplit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskChart

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing Submission.Obl.Piccirillo__shearedUpperUnitVanishes.BoundaryPairGluing

/-- The closed circles retain their order of birth. The two ends of every
exposed arc refer to the same open summand, in the current finite matching. -/
structure Chart (s : Resolution braid) (r : Bool) (n : Fin 32) (w : ℕ) where
  closed : ℕ
  matching : IsMatching (frontier r n).length w
  parts : Parts s r n.val ≃ Fin closed ⊕ OpenArc matching
  boundary : ∀ k, parts (boundaryCircle r n s k) = .inr (matching.owner k)

variable (s : Resolution braid) (r : Bool) (i : Fin 31)

private theorem occursKey : ∀ r i x, touched r (i.val+1) (decode (key r i x)) = true := by decide +kernel

def keyPoint (x : Fin (Size (layout r i))) : Arc r (i.val+1) := ⟨decode (key r i x),occursKey r i x⟩
def keyCircle (x : Fin (Size (layout r i))) : Parts s r (i.val+1) := Quot.mk _ (keyPoint r i x)

private def includeOld (a : Arc r i.val) : Arc r (i.val+1) :=
  ⟨_,(touched_next r i a.val).mpr (Or.inl a.property)⟩

private def includeCorner (k : Fin 4) : Arc r (i.val+1) :=
  ⟨_,(touched_next r i _).mpr (Or.inr ⟨k,rfl⟩)⟩

private theorem key_old_slot (k : Fin (layout r i).before) :
    keyCircle s r i (old _ k) = Quot.mk _ (includeOld r i (boundaryPoint r i.castSucc k)) :=
  congrArg (Quot.mk _) (Subtype.ext (congrArg decode (old_key r i k)))

private theorem key_corner_slot (k : Fin 4) :
    keyCircle s r i (corner _ k) = Quot.mk _ (includeCorner r i k) :=
  congrArg (Quot.mk _) (Subtype.ext ((congrArg decode (corner_key r i k)).trans (decode_code _)))

theorem key_output (k : Fin (layout r i).after) :
    keyCircle s r i (output r i k) = boundaryCircle r i.succ s k :=
  congrArg (Quot.mk _) (Subtype.ext (congrArg decode (out_key r i k)))

variable {T : Move} (C : Chart s r i.castSucc T.source)

private theorem old_link (k : Slots r i) :
    C.parts (oldSlot s r i k) = .inr (oldEnd r i C.matching k) := by
  have ep : oldSlot s r i k = boundaryCircle r i.castSucc s (attachIndex r i k) :=
    congrArg (Quot.mk _) (Subtype.ext (attach_arc r i k).symm)
  rw [ep]
  exact C.boundary _

private def exposedParts : Glued (oldSlot s r i) (newSlot s r i) ≃
    Fin C.closed ⊕ GluedPairs r i s C.matching :=
  splitUnused C.parts (oldEnd r i C.matching) (old_link s r i C)

private theorem exposed_key (x : Fin (Size (layout r i))) :
    exposedParts s r i C (stepCircles s r i (keyCircle s r i x)) = .inr (read r i s C.matching x) := by
  rcases casesOf _ x with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [key_old_slot]
    rw [show stepCircles s r i (Quot.mk _ (includeOld r i (boundaryPoint r i.castSucc k))) = _ from
      step_old s r i (boundaryPoint r i.castSucc k)]
    refine (congrArg (Sum.map id (leftComponent (oldEnd r i C.matching) (newSlot s r i)))
      (C.boundary k)).trans ?_
    exact congrArg Sum.inr (read_old r i s C.matching k).symm
  · rw [key_corner_slot]
    rw [show stepCircles s r i (Quot.mk _ (includeCorner r i k)) = _ from step_corner s r i k]
    exact congrArg Sum.inr (read_corner r i s C.matching k).symm

variable (vert : T.vertical = decide (s (cell r i) = decide (braid.word[cell r i] < 0)))

private noncomputable def stagePieces : Parts s r (i.val+1) ≃ Fin C.closed ⊕ Pieces (layout r i) T :=
  (stepCircles s r i).trans ((exposedParts s r i C).trans
    ((Equiv.refl _).sumCongr (pairs r i s C.matching vert).symm))

private theorem stage_key (x : Fin (Size (layout r i))) :
    stagePieces s r i C vert (keyCircle s r i x) = .inr (Quot.mk _ x) := by
  change Sum.map id (pairs r i s C.matching vert).symm
    (exposedParts s r i C (stepCircles s r i (keyCircle s r i x))) = _
  rw [exposed_key,Sum.map_inr]
  apply congrArg Sum.inr
  exact (pairs r i s C.matching vert).symm_apply_eq.mpr rfl

private def reassociate (n m : ℕ) (A : Type) : Fin n ⊕ Fin m ⊕ A ≃ Fin (n+m) ⊕ A :=
  (Equiv.sumAssoc _ _ _).symm.trans (finSumFinEquiv.sumCongr (Equiv.refl _))

variable (F : ForestOK (layout r i) T) (O : OutputOK (layout r i) T)

/-- Attach the next crossing with the very forest, matching and closed-circle
index used by the finite disk reduction. Applies to arbitrary smoothing bits. -/
noncomputable def extend : Chart s r i.succ T.target where
  closed := C.closed + ClosedCount T
  matching := O.newMatch
  parts := (stagePieces s r i C vert).trans (((Equiv.refl _).sumCongr (matchingPieces F O)).trans
    (reassociate _ _ _))
  boundary k := by
    rw [← key_output s r i k]
    change reassociate _ _ _ (Sum.map id (matchingPieces F O)
      (stagePieces s r i C vert (keyCircle s r i (output r i k)))) = _
    rw [stage_key,Sum.map_inr]
    change reassociate _ _ _ (Sum.inr (matchingPieces F O (Quot.mk _ ⟨outputAt (layout r i) k.val,_⟩))) = _
    exact congrArg (fun x => reassociate C.closed (ClosedCount T) (OpenArc O.newMatch) (.inr x))
      (matching_output F O k)

private theorem empty_front (r : Bool) : IsEmpty (Fin (frontier r 0).length) := by
  rw [starting_frontier]
  exact ⟨Fin.elim0⟩

private theorem initial_match : ∀ (r : Bool), IsMatching (frontier r 0).length 0 := by decide +kernel

noncomputable def emptyChart (s : Resolution braid) (r : Bool) : Chart s r 0 0 where
  closed := 0
  matching := initial_match r
  parts := by
    change Parts s r 0 ≃ Fin 0 ⊕ OpenArc (initial_match r)
    letI : IsEmpty (Parts s r 0) := emptyParts s r
    letI : IsEmpty (OpenArc (initial_match r)) := ⟨fun x => (empty_front r).false x.val⟩
    exact Equiv.equivOfIsEmpty _ _
  boundary k := ((empty_front r).false k).elim

structure State (s : Resolution braid) (r : Bool) (n : Fin 32) where
  index : Fin (codes r n).size
  chart : Chart s r n ((codes r n).getD index.val 0)

private noncomputable def start (s : Resolution braid) (r : Bool) : State s r 0 where
  index := ⟨0,(show ∀ r, 0 < (codes r 0).size by decide +kernel) r⟩
  chart := by
    have e : (codes r 0).getD 0 0 = 0 :=
      (show ∀ r, (codes r 0).getD 0 0 = 0 by decide +kernel) r
    exact e.symm ▸ emptyChart s r

def verticalAt (s : Resolution braid) (r : Bool) (i : Fin 31) : Bool :=
  decide (s (cell r i) = decide (braid.word[cell r i] < 0))

noncomputable def advance (H : (stage r i).Valid) (old : State s r i.castSucc) : State s r i.succ where
  index := ⟨(stage r i).next old.index.val (verticalAt s r i),
    (H old.index (verticalAt s r i)).1⟩
  chart := extend s r i (T := (stage r i).transition old.index.val (verticalAt s r i)) old.chart rfl
    (H old.index (verticalAt s r i)).2.1 (H old.index (verticalAt s r i)).2.2

/-- A single induction over 31 crossings interprets the finite table for
every one of the disk's 2^31 resolutions. -/
noncomputable def scan (s : Resolution braid) (r : Bool) (H : ∀ i, (stage r i).Valid) :
    (n : Fin 32) → State s r n :=
  Fin.induction (start s r) (fun i prev => advance s r i (H i) prev)

theorem scan_next (H : ∀ i, (stage r i).Valid) :
    scan s r H i.succ = advance s r i (H i) (scan s r H i.castSucc) := by
  simp [scan,Fin.induction_succ]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskChart
