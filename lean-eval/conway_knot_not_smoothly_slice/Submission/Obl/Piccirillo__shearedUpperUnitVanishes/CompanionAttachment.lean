-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CompanionAttachment.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluingTransport

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

set_option maxRecDepth 12000

def occurs (j : Crossing braid) (a : BraidArc) : Prop := ∃ k : Fin 4, port j k = a

theorem occurs_ends {s : Resolution braid} {j : Crossing braid} {a b : BraidArc}
    (h : pairAt s j a b) : occurs j a ∧ occurs j b := by
  rcases h with ⟨_,k,rfl,rfl⟩ | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

def readCorner (j : Crossing braid) (a : BraidArc) : Fin 4 :=
  if (endpoint a false).1 = j then (endpoint a false).2 else (endpoint a true).2

theorem read_port : ∀ j k, readCorner j (port j k) = k := by decide +kernel

theorem port_read {j : Crossing braid} {a : BraidArc} (h : occurs j a) : port j (readCorner j a) = a := by
  obtain ⟨k,rfl⟩ := h
  rw [read_port]

private def top (negative k : Bool) : Fin 4 := if k = negative then 0 else 2
private def bottom (negative k : Bool) : Fin 4 := if k = negative then 3 else 1

def quadPair (negative value : Bool) (a b : Fin 4) : Prop :=
  (value = negative ∧ ∃ k, a = top negative k ∧ b = bottom negative k) ∨
  (value ≠ negative ∧ ((a = top negative false ∧ b = top negative true) ∨
    (a = bottom negative false ∧ b = bottom negative true)))

theorem pair_port (s : Resolution braid) (j : Crossing braid) (k l : Fin 4) :
    pairAt s j (port j k) (port j l) ↔ quadPair (decide (braid.word[j] < 0)) (s j) k l := by
  have h (u v : Fin 4) : port j u = port j v ↔ u = v := ⟨port_injective j u v,congrArg (port j)⟩
  simp only [pairAt, quadPair,top,bottom,upperPort,lowerPort,h]

def localClass (negative value : Bool) (x : Fin 4) : Bool :=
  if value = negative then (x == 1 || x == 2) else (x == 1 || x == 3)

private def rep (label : Bool) : Fin 4 := if label then 1 else 0

/-- The four inputs at a crossing give two arcs for either smoothing. -/
def quadClasses (negative value : Bool) : Quot (quadPair negative value) ≃ Bool where
  toFun := Quot.lift (localClass negative value) (by
    have h : ∀ n v a b, quadPair n v a b → localClass n v a = localClass n v b := by
      unfold quadPair
      decide +kernel
    exact h negative value)
  invFun c := Quot.mk _ (rep c)
  left_inv a := by
    induction a using Quot.ind with
    | _ k =>
      let t := rep (localClass negative value k)
      have h : ∀ n v k, let j := rep (localClass n v k)
        j = k ∨ quadPair n v j k ∨ quadPair n v k j := by
        unfold quadPair
        decide +kernel
      rcases h negative value k with he | hp | hp
      · exact congrArg (Quot.mk _) he
      · exact Quot.sound hp
      · exact (Quot.sound hp).symm
  right_inv c := by
    have h : ∀ n v c, localClass n v (rep c) = c := by decide +kernel
    exact h negative value c

abbrev Arc (right : Bool) (n : ℕ) := {a : BraidArc // touched right n a = true}

def step (s : Resolution braid) (right : Bool) (n : ℕ) (a b : BraidArc) : Prop :=
  ∃ j, visited right n j = true ∧ pairAt s j a b

abbrev Parts (s : Resolution braid) (right : Bool) (n : ℕ) :=
  Quot (fun a b : Arc right n => step s right n a.val b.val)

theorem step_next (s : Resolution braid) (r : Bool) (i : Fin 31) (a b : BraidArc) :
    step s r (i.val + 1) a b ↔ step s r i.val a b ∨ pairAt s (cell r i) a b := by
  constructor
  · rintro ⟨j,h,hp⟩
    rcases (visited_next r i j).mp h with h | rfl
    · exact Or.inl ⟨j,h,hp⟩
    · exact Or.inr hp
  · rintro (⟨j,h,hp⟩ | hp)
    · exact ⟨j,(visited_next r i j).mpr (Or.inl h),hp⟩
    · exact ⟨_,(visited_next r i _).mpr (Or.inr rfl),hp⟩

def addition (s : Resolution braid) (r : Bool) (i : Fin 31) : Cut (Arc r (i.val+1)) where
  onLeft a := touched r i.val a.val = true
  onRight a := occurs (cell r i) a.val
  cover a := (touched_next r i a.val).mp a.property
  leftStep a b := step s r i.val a.val b.val
  rightStep a b := pairAt s (cell r i) a.val b.val
  leftEnds := by
    rintro a b ⟨j,h,p⟩
    obtain ⟨ha,hb⟩ := occurs_ends p
    exact ⟨(touched_iff r i.val _).mpr ⟨j,h,ha⟩,(touched_iff r i.val _).mpr ⟨j,h,hb⟩⟩
  rightEnds := occurs_ends

variable (s : Resolution braid) (r : Bool) (i : Fin 31)

private def intoNew (a : Arc r i.val) : Arc r (i.val+1) :=
  ⟨a.val,(touched_next r i a.val).mpr (Or.inl a.property)⟩

private def cornerNew (k : Fin 4) : Arc r (i.val+1) :=
  ⟨port (cell r i) k,(touched_next r i _).mpr (Or.inr ⟨k,rfl⟩)⟩

def fullPart : Parts s r (i.val+1) ≃ (addition s r i).Full where
  toFun := Quot.map id (by intro a b h; exact (step_next s r i a.val b.val).mp h)
  invFun := Quot.map id (by intro a b h; exact (step_next s r i a.val b.val).mpr h)
  left_inv a := by induction a using Quot.ind with | _ => rfl
  right_inv a := by induction a using Quot.ind with | _ => rfl

def oldPart : (addition s r i).Left ≃ Parts s r i.val where
  toFun := Quot.map (fun a => ⟨a.val.val,a.property⟩) (by intro a b h; exact h)
  invFun := Quot.map (fun a => ⟨intoNew r i a,a.property⟩) (by intro a b h; exact h)
  left_inv a := by induction a using Quot.ind with | _ => rfl
  right_inv a := by induction a using Quot.ind with | _ => rfl

def cornerPart : (addition s r i).Right ≃ Quot (quadPair (decide (braid.word[cell r i] < 0)) (s (cell r i))) where
  toFun := Quot.map (fun a => readCorner (cell r i) a.val.val) (by
    intro a b h
    apply (pair_port s _ _ _).mp
    rwa [port_read a.property,port_read b.property])
  invFun := Quot.map (fun k => ⟨cornerNew r i k,k,rfl⟩) (by intro a b h; exact (pair_port s _ _ _).mpr h)
  left_inv z := by
    induction z using Quot.ind with
    | _ a =>
      apply congrArg (Quot.mk _)
      exact Subtype.ext (Subtype.ext (port_read a.property))
  right_inv z := by
    induction z using Quot.ind with
    | _ k => exact congrArg (Quot.mk _) (read_port _ k)

abbrev Slots := {k : Fin 4 // touched r i.val (port (cell r i) k) = true}

def attachingSlots : (addition s r i).Port ≃ Slots r i where
  toFun a := ⟨readCorner (cell r i) a.val.val,by
    rw [port_read a.property.2]; exact a.property.1⟩
  invFun a := ⟨cornerNew r i a.val,a.property,⟨a.val,rfl⟩⟩
  left_inv a := Subtype.ext (Subtype.ext (port_read a.property.2))
  right_inv a := Subtype.ext (read_port _ a.val)

def oldSlot (k : Slots r i) : Parts s r i.val := Quot.mk _ ⟨port (cell r i) k.val,k.property⟩

def newSlot (k : Slots r i) : Bool :=
  localClass (decide (braid.word[cell r i] < 0)) (s (cell r i)) k.val

private def renameParts : Glued (addition s r i).leftPort (addition s r i).rightPort ≃
    Glued (oldSlot s r i) (newSlot s r i) :=
  congrGlued (attachingSlots s r i) (oldPart s r i)
    ((cornerPart s r i).trans (quadClasses _ _)) (by
      intro p
      apply congrArg (Quot.mk _)
      exact Subtype.ext (port_read p.property.2).symm) (fun _ => rfl)

/-- One step of either disk scan. Disjoint components of the previous
resolution and the two arcs of the new smoothing are joined precisely at
the corners whose numbered edges are on the previous frontier. -/
noncomputable def stepCircles :
    Parts s r (i.val + 1) ≃ Glued (oldSlot s r i) (newSlot s r i) :=
  (fullPart s r i).trans ((addition s r i).gluedEquiv.trans (renameParts s r i))

theorem step_old (a : Arc r i.val) :
    stepCircles s r i (Quot.mk _ (intoNew r i a)) =
      leftComponent (oldSlot s r i) (newSlot s r i) (Quot.mk _ a) :=
  congrArg (renameParts s r i) ((addition s r i).glued_left ⟨intoNew r i a,a.property⟩)

theorem step_corner (k : Fin 4) :
    stepCircles s r i (Quot.mk _ (cornerNew r i k)) = rightComponent (oldSlot s r i) (newSlot s r i)
      (localClass (decide (braid.word[cell r i] < 0)) (s (cell r i)) k) := by
  have h := congrArg (renameParts s r i) ((addition s r i).glued_right ⟨cornerNew r i k,k,rfl⟩)
  refine h.trans ?_
  apply congrArg (rightComponent _ _)
  exact congrArg (localClass _ _) (read_port _ k)

theorem emptyParts : IsEmpty (Parts s r 0) where
  false z := by
    induction z using Quot.ind with
    | _ a => have h := a.property; simp [touched,visited] at h

private theorem leftArc (a : BraidArc) : touched false 31 a = inLeft a := touched_terminal false a
private theorem rightArc (a : BraidArc) : touched true 31 a = inRight a := touched_terminal true a

private theorem leftRel (a b : BraidArc) : step s false 31 a b ↔ (diagramCut s).leftStep a b := by
  simp only [step,visited_terminal,Bool.false_eq_true,ite_false,diagramCut]

private theorem rightRel (a b : BraidArc) : step s true 31 a b ↔ (diagramCut s).rightStep a b := by
  simp only [step,visited_terminal,ite_true,Bool.not_eq_true',diagramCut]

def leftDisk : Parts s false 31 ≃ (diagramCut s).Left where
  toFun := Quot.map (fun a => ⟨a.val,(leftArc a.val).symm.trans a.property⟩)
    (by intro a b h; exact (leftRel s _ _).mp h)
  invFun := Quot.map (fun a => ⟨a.val,(leftArc a.val).trans a.property⟩)
    (by intro a b h; exact (leftRel s _ _).mpr h)
  left_inv a := by induction a using Quot.ind with | _ => rfl
  right_inv a := by induction a using Quot.ind with | _ => rfl

def rightDisk : Parts s true 31 ≃ (diagramCut s).Right where
  toFun := Quot.map (fun a => ⟨a.val,(rightArc a.val).symm.trans a.property⟩)
    (by intro a b h; exact (rightRel s _ _).mp h)
  invFun := Quot.map (fun a => ⟨a.val,(rightArc a.val).trans a.property⟩)
    (by intro a b h; exact (rightRel s _ _).mpr h)
  left_inv a := by induction a using Quot.ind with | _ => rfl
  right_inv a := by induction a using Quot.ind with | _ => rfl

def leftSeam (k : Fin 12) : Parts s false 31 :=
  Quot.mk _ ⟨seam k,(leftArc _).trans (seam_covered k).1⟩

def rightSeam (k : Fin 12) : Parts s true 31 :=
  Quot.mk _ ⟨seam k,(rightArc _).trans (seam_covered k).2⟩

/-- Closing the two terminal scans recovers exactly the frozen resolution. -/
noncomputable def closeCircles : Circle s ≃ Glued (leftSeam s) (rightSeam s) :=
  (gluedCircles s).trans
    (congrGlued (seamEquiv s) (leftDisk s) (rightDisk s) (fun _ => rfl) (fun _ => rfl)).symm

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment
