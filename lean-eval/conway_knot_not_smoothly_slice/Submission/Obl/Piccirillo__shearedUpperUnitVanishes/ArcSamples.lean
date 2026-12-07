-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ArcSamples.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawSamples

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open ColorBundle CompanionCut CompanionFrontiers CompanionDegrees CompanionAttachment
open Submission.Lib.BraidLee
open DiskLayoutGeometry DiskWiring DiskMatchingData PackedDiskMatching
open scoped Classical
noncomputable section

def arcCircle (s : Resolution braid) (a : BraidArc) : Circle s := circleOf s (braidWires.repr a)

private theorem circle_pair {s : Resolution braid} {j : Crossing braid} {a b : BraidArc}
    (h : pairAt s j a b) : arcCircle s a = arcCircle s b := by
  apply (braidWires.circles s).injective
  simp only [arcCircle,WireReader.circles_node,braidWires.section_arc]
  apply Quot.sound (r := braidWires.arcStep s)
  refine ⟨j,?_⟩
  simpa only [pairAt,← upper_correct,← lower_correct] using h

private theorem paired : ∀ n b k, let m := quadMate (b == n) k
    quadPair n b m k ∨ quadPair n b k m := by
  unfold quadPair
  decide +kernel

def corners (s : Resolution braid) (j : Crossing braid) (k : Fin 4) : Circle s :=
  arcCircle s (port j k)

theorem corners_fit (s : Resolution braid) (j : Crossing braid) (u : Circle s → Bool) :
    Fits ((RawWord.crossing (negative j)).shape.mate (s j)) (u ∘ corners s j) := by
  intro k
  apply congrArg u
  rcases paired (negative j) (s j) k with h | h
  · exact circle_pair ((pair_port s j _ _).mpr h)
  · exact (circle_pair ((pair_port s j _ _).mpr h)).symm

def letter (s : Resolution braid) (j : Crossing braid) (u : Circle s → Bool) : Leaf :=
  ⟨negative j,s j,u ∘ corners s j⟩

def crossingSample (s : Resolution braid) (j : Crossing braid) :
    (RawWord.crossing (negative j)).Samples (s j) (corners s j) (fun u => [letter s j u]) where
  inside := Empty.elim
  read u φ e := by
    subst φ
    exact ⟨⟨⟨s j,u ∘ Empty.elim⟩,corners_fit s j u⟩,rfl,rfl⟩

def boundary (s : Resolution braid) (r : Bool) (j : Fin 32) (k : Fin (frontier r j).length) :
    Circle s := arcCircle s (frontArc r j k)

def atSlot (s : Resolution braid) (r : Bool) (i : Fin 31) (k : Fin (Size (layout r i))) : Circle s :=
  arcCircle s (decode (key r i k))

def slotColors (s : Resolution braid) (r : Bool) (i : Fin 31) (u : Circle s → Bool) :
    DiskSeamColors.Extension (layout r i) (u ∘ boundary s r i.succ) where
  val := u ∘ atSlot s r i
  property := by
    constructor
    · intro j k eq
      have a : wire r i j = k := Fin.ext eq
      subst k
      exact congrArg (fun q => u (arcCircle s (decode q))) (wire_key r i j).symm
    · intro k j eq
      have a : output r i k = j := Fin.ext eq
      subst j
      exact congrArg (fun q => u (arcCircle s (decode q))) (out_key r i k)

theorem slot_left (s : Resolution braid) (r : Bool) (i : Fin 31) (u : Circle s → Bool) :
    leftRead (slotColors s r i u) = u ∘ boundary s r i.castSucc :=
  funext fun k => congrArg (fun q => u (arcCircle s (decode q))) (old_key r i k)

theorem slot_right (s : Resolution braid) (r : Bool) (i : Fin 31) (u : Circle s → Bool) :
    rightRead (slotColors s r i u) = u ∘ corners s (cell r i) :=
  funext fun k => congrArg (fun a => u (arcCircle s a)) ((congrArg decode (corner_key r i k)).trans (decode_code _))

def prefixWord (s : Resolution braid) (r : Bool) (j : Fin 32) (u : Circle s → Bool) : List Leaf :=
  List.ofFn (fun k : Fin j.val => letter s (cell r (Scan.position j k)) u)

theorem prefix_succ (s : Resolution braid) (r : Bool) (i : Fin 31) (u : Circle s → Bool) :
    prefixWord s r i.succ u = prefixWord s r i.castSucc u ++ [letter s (cell r i) u] :=
  (List.ofFn_succ' (fun k : Fin (i.val+1) => letter s (cell r (Scan.position i.succ k)) u)).trans
    (List.concat_eq_append ..)

theorem word_split (s : Resolution braid) (u : Circle s → Bool) :
    CompanionWord.word ⟨s,u⟩ = prefixWord s false 31 u ++ prefixWord s true 31 u := by
  change (List.ofFn (CompanionWord.arcChart.leaf CompanionWord.order ⟨s,u⟩) : List Leaf) = _
  rw [List.ofFn_add (n := 31) (m := 31)]
  congr 1

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
