-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CompanionCut.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.BraidPorts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

/- The crossing order and numbered quadrilaterals are those of optimal.dat,
published in this LOT tree by x0319 on o145/issue/disk-computation, 989b770. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def code (a : BraidArc) : ℕ := 2 * a.1.val + a.2.toNat

def decode (i : ℕ) : BraidArc := (⟨(i / 2) % 62, Nat.mod_lt _ (by decide)⟩, i % 2 == 1)

/-- Over-in, over-out, under-in and under-out, each the number of an incoming arc. -/
private def portData : Array (Array ℕ) := #[
  #[1, 7, 0, 2],
  #[3, 34, 2, 4],
  #[5, 35, 4, 85],
  #[6, 36, 7, 9],
  #[8, 17, 9, 11],
  #[10, 15, 11, 13],
  #[13, 20, 12, 14],
  #[15, 18, 14, 16],
  #[17, 19, 16, 38],
  #[18, 27, 19, 21],
  #[20, 25, 21, 23],
  #[23, 30, 22, 24],
  #[25, 28, 24, 26],
  #[27, 29, 26, 40],
  #[28, 33, 29, 31],
  #[30, 32, 31, 82],
  #[32, 50, 33, 68],
  #[34, 43, 35, 37],
  #[36, 42, 37, 39],
  #[38, 44, 39, 41],
  #[40, 46, 41, 48],
  #[42, 59, 43, 45],
  #[44, 57, 45, 47],
  #[46, 55, 47, 49],
  #[48, 53, 49, 51],
  #[51, 66, 50, 52],
  #[53, 64, 52, 54],
  #[55, 62, 54, 56],
  #[57, 60, 56, 58],
  #[59, 61, 58, 84],
  #[60, 77, 61, 63],
  #[62, 75, 63, 65],
  #[64, 73, 65, 67],
  #[66, 71, 67, 69],
  #[69, 83, 68, 70],
  #[71, 99, 70, 72],
  #[73, 80, 72, 74],
  #[75, 78, 74, 76],
  #[77, 79, 76, 86],
  #[78, 88, 79, 81],
  #[80, 103, 81, 101],
  #[83, 22, 82, 98],
  #[84, 93, 85, 87],
  #[86, 91, 87, 89],
  #[89, 96, 88, 90],
  #[91, 94, 90, 92],
  #[93, 95, 92, 5],
  #[94, 109, 95, 97],
  #[96, 107, 97, 105],
  #[99, 12, 98, 100],
  #[100, 102, 101, 116],
  #[103, 110, 102, 104],
  #[105, 111, 104, 106],
  #[107, 113, 106, 108],
  #[109, 115, 108, 3],
  #[111, 117, 110, 112],
  #[113, 119, 112, 114],
  #[115, 121, 114, 1],
  #[117, 10, 116, 118],
  #[119, 8, 118, 120],
  #[121, 122, 120, 123],
  #[123, 6, 122, 0]]

def port (j : Crossing braid) (k : Fin 4) : BraidArc :=
  decode ((portData.getD j.val #[]).getD k.val 0)

def upperPort (j : Crossing braid) (k : Bool) : BraidArc :=
  port j (if k = decide (braid.word[j] < 0) then 0 else 2)

def lowerPort (j : Crossing braid) (k : Bool) : BraidArc :=
  port j (if k = decide (braid.word[j] < 0) then 3 else 1)

theorem upper_correct : ∀ j k, upperPort j k = braidWires.arc (WireReader.upper j k) := by
  decide +kernel

theorem lower_correct : ∀ j k, lowerPort j k = braidWires.arc (WireReader.lower j k) := by
  decide +kernel

private def scanTable : Array (Fin 62) := #[
    60, 61, 0, 3, 57, 1, 54, 18, 17, 2, 21, 46, 47, 45, 42, 43,
    44, 48, 53, 52, 56, 55, 51, 59, 58, 50, 40, 39, 38, 37, 29, 30,
    28, 22, 31, 27, 19, 23, 20, 24, 36, 26, 32, 25, 33, 4, 35, 5,
    8, 7, 6, 49, 9, 10, 13, 12, 11, 41, 34, 15, 16, 14]

private def inverseTable : Array (Fin 62) := #[
    2, 5, 9, 3, 45, 47, 50, 49, 48, 52, 53, 56, 55, 54, 61, 59,
    60, 8, 7, 36, 38, 10, 33, 37, 39, 43, 41, 35, 32, 30, 31, 34,
    42, 44, 58, 46, 40, 29, 28, 27, 26, 57, 14, 15, 16, 13, 11, 12,
    17, 51, 25, 22, 19, 18, 6, 21, 20, 4, 24, 23, 0, 1]

/-- Order of the 62 local factors in the disk computation. -/
def scanOrder : Equiv.Perm (Crossing braid) where
  toFun j := show Fin 62 from scanTable.getD j.val 0
  invFun j := show Fin 62 from inverseTable.getD j.val 0
  left_inv := by
    change ∀ j : Fin 62, inverseTable.getD (scanTable.getD j.val 0).val 0 = j
    decide +kernel
  right_inv := by
    change ∀ j : Fin 62, scanTable.getD (inverseTable.getD j.val 0).val 0 = j
    decide +kernel

def leftCrossing (i : Fin 31) : Crossing braid := scanOrder ⟨i.val,by change i.val < 62; have := i.isLt; omega⟩
def rightCrossing (i : Fin 31) : Crossing braid := scanOrder ⟨61 - i.val,by change _ < 62; omega⟩

def firstHalf (j : Crossing braid) : Bool := (4611120732551118863 : ℕ).testBit j.val
def inLeft (a : BraidArc) : Bool := (21267646981806177799158138136915085311 : ℕ).testBit (code a)
def inRight (a : BraidArc) : Bool := (2218404493108071146337331052288 : ℕ).testBit (code a)

theorem order_side : ∀ j, firstHalf (scanOrder j) = decide (j.val < 31) := by decide +kernel

theorem left_side : ∀ i, firstHalf (leftCrossing i) = true := by decide +kernel
theorem right_side : ∀ i, firstHalf (rightCrossing i) = false := by decide +kernel

private def portList : List ℕ := [8, 9, 10, 39, 45, 58, 61, 74, 75, 77, 80, 100]

def seam (i : Fin 12) : BraidArc := decode (portList[i.val]?.getD 0)

def seamIndex (a : BraidArc) : Fin 12 :=
  ⟨(portList.idxOf (code a)) % 12,Nat.mod_lt _ (by decide)⟩

theorem seam_covered : ∀ i, inLeft (seam i) = true ∧ inRight (seam i) = true := by decide +kernel

theorem index_seam : ∀ i, seamIndex (seam i) = i := by decide +kernel

theorem seam_index : ∀ a, inLeft a = true → inRight a = true → seam (seamIndex a) = a := by
  decide +kernel

theorem covered : ∀ a, inLeft a = true ∨ inRight a = true := by decide +kernel

private theorem left_ports : ∀ j, firstHalf j = true → ∀ k,
    inLeft (upperPort j k) = true ∧ inLeft (lowerPort j k) = true := by decide +kernel

private theorem right_ports : ∀ j, firstHalf j = false → ∀ k,
    inRight (upperPort j k) = true ∧ inRight (lowerPort j k) = true := by decide +kernel

/-- The two local smoothing arcs in the recorded quadrilateral. -/
def pairAt (s : Resolution braid) (j : Crossing braid) (a b : BraidArc) : Prop :=
  (s j = decide (braid.word[j] < 0) ∧
    ∃ k, a = upperPort j k ∧ b = lowerPort j k) ∨
  (s j ≠ decide (braid.word[j] < 0) ∧
    ((a = upperPort j false ∧ b = upperPort j true) ∨
     (a = lowerPort j false ∧ b = lowerPort j true)))

private theorem contains_ends (s : Resolution braid) (j : Crossing braid) {a b : BraidArc}
    (belongs : BraidArc → Bool)
    (h : ∀ k, belongs (upperPort j k) = true ∧ belongs (lowerPort j k) = true)
    (edge : pairAt s j a b) : belongs a = true ∧ belongs b = true := by
  rcases edge with ⟨_,k,rfl,rfl⟩ | ⟨_, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact h k
  · exact ⟨(h false).1,(h true).1⟩
  · exact ⟨(h false).2,(h true).2⟩

def diagramCut (s : Resolution braid) : Cut BraidArc where
  onLeft a := inLeft a = true
  onRight a := inRight a = true
  cover := covered
  leftStep a b := ∃ j, firstHalf j = true ∧ pairAt s j a b
  rightStep a b := ∃ j, firstHalf j = false ∧ pairAt s j a b
  leftEnds := by rintro _ _ ⟨j,hj,h⟩; exact contains_ends _ _ _ (left_ports j hj) h
  rightEnds := by rintro _ _ ⟨j,hj,h⟩; exact contains_ends _ _ _ (right_ports j hj) h

def seamEquiv (s : Resolution braid) : Fin 12 ≃ (diagramCut s).Port where
  toFun i := ⟨seam i,seam_covered i⟩
  invFun a := seamIndex a.val
  left_inv := index_seam
  right_inv a := Subtype.ext (seam_index a.val a.prop.1 a.prop.2)

private theorem split_step (s : Resolution braid) (a b : BraidArc) :
    braidWires.arcStep s a b ↔ (diagramCut s).leftStep a b ∨ (diagramCut s).rightStep a b := by
  change (∃ j, _) ↔ (∃ j, firstHalf j = true ∧ pairAt s j a b) ∨
    (∃ j, firstHalf j = false ∧ pairAt s j a b)
  simp only [← upper_correct,← lower_correct]
  change (∃ j, pairAt s j a b) ↔ _
  constructor
  · rintro ⟨j,hj⟩
    cases h : firstHalf j
    · exact Or.inr ⟨j,h,hj⟩
    · exact Or.inl ⟨j,h,hj⟩
  · rintro (⟨j,_,hj⟩ | ⟨j,_,hj⟩) <;> exact ⟨j,hj⟩

private def cutEquiv (s : Resolution braid) : Quot (braidWires.arcStep s) ≃ (diagramCut s).Full where
  toFun := Quot.map id (by intro a b h; exact (split_step s a b).mp h)
  invFun := Quot.map id (by intro a b h; exact (split_step s a b).mpr h)
  left_inv a := by induction a using Quot.inductionOn with | _ a => rfl
  right_inv a := by induction a using Quot.inductionOn with | _ a => rfl

def fullCircles (s : Resolution braid) : Circle s ≃ (diagramCut s).Full :=
  (braidWires.circles s).trans (cutEquiv s)

@[simp] theorem fullCircles_node (s : Resolution braid) (p : Node braid) :
    fullCircles s (circleOf s p) = Quot.mk _ (braidWires.arc p) := rfl

noncomputable def gluedCircles (s : Resolution braid) :
    Circle s ≃ Glued (diagramCut s).leftPort (diagramCut s).rightPort :=
  (fullCircles s).trans (diagramCut s).gluedEquiv

/-- Every circle of every one of the frozen braid's resolutions is an internal
circle of a half or a component obtained by joining the twelve boundary arcs. -/
noncomputable def circles (s : Resolution braid) :
    Circle s ≃ Blocks (diagramCut s).leftPort (diagramCut s).rightPort :=
  (fullCircles s).trans (diagramCut s).circleBlocks

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
