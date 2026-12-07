-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ScanTarget.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanMatching
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.OrientedDiskScan
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open ColorBundle DiskMatchingData PackedDiskMatching RawDiskChart
open CompanionDegrees CompanionFrontiers
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteInside

def oneTarget {B : Type} (mate : B → B) (q : ℤ) : ColorBundle B :=
  ⟨Unit,inferInstance,fun _ => mate,fun _ => 0,fun _ => q⟩

theorem unit_quantum {B : Type} (P : Pattern B) (s : P.State) :
    P.bundle.q (P.unitGen s) = P.shift s + (Fintype.card (P.Inside s) : ℤ) := by
  change P.shift s + Pattern.labelDegree (I := P.Inside s) (fun _ => false) = _
  simp [Pattern.labelDegree]

variable (r : Bool) (H : Valid r)

private theorem vertical_choice (i : Fin 31) : verticalAt negative r i = true := by
  simp [verticalAt,negative]

theorem oriented_index : ∀ j : Fin 32, (scan negative r H j).index.val = OrientedDiskScan.index r j := by
  refine Fin.induction ?_ ?_
  · cases r <;> rfl
  · intro i ih
    change (stage r i).next (scan negative r H i.castSucc).index.val (verticalAt negative r i) = _
    rw [ih,vertical_choice,OrientedDiskScan.next_index]

theorem oriented_move (i : Fin 31) : move negative r H i = OrientedDiskScan.recorded r i := by
  change (stage r i).transition (scan negative r H i.castSucc).index.val (verticalAt negative r i) = _
  rw [oriented_index,vertical_choice]
  rfl

theorem oriented_mate (j : Fin 32) :
    ((stages r H).raw j).shape.mate ((stages r H).raw j).oriented =
      SemanticDisk.packedMate (OrientedDiskScan.word r j) := by
  rw [← state_oriented,matching]
  have h := (SemanticDisk.packedMate_eq (scan negative r H j).chart.matching).symm
  refine h.trans ?_
  unfold OrientedDiskScan.word
  rw [oriented_index]

theorem oriented_quantum : ∀ j : Fin 32,
    ((stages r H).raw j).shape.bundle.q
      (((stages r H).raw j).shape.unitGen ((stages r H).raw j).oriented) = OrientedDiskScan.quantum r j := by
  refine Fin.induction ?_ ?_
  · exact (OrientedDiskScan.start r).2.symm
  · intro i ih
    rw [unit_quantum] at ih ⊢
    rw [← state_oriented r H i.succ,← state_oriented r H i.castSucc] at *
    rw [inside_count] at ih ⊢
    rw [OrientedDiskScan.quantum_step]
    change (((stages r H).raw i.castSucc).shape.shift (state negative r H i.castSucc) +
      quantumAt negative (cell r i)) + (((scan negative r H i.castSucc).chart.closed +
        ClosedCount (move negative r H i) : ℕ) : ℤ) = _
    rw [oriented_move,Nat.cast_add]
    omega

/-- The oriented output has one generator, the physical vertical boundary
matching, and exactly the marked shift stored alongside the numerical table. -/
def orientation (r : Bool) (j : Fin 32) : ColorBundle (Fin (frontier r j).length) :=
  oneTarget (SemanticDisk.packedMate (OrientedDiskScan.word r j)) (OrientedDiskScan.quantum r j)

theorem orientation_agrees (j : Fin 32) :
    ((stages r H).raw j).shape.orientation ((stages r H).raw j).oriented = orientation r j :=
  congrArg₂ oneTarget (oriented_mate r H j) (oriented_quantum r H j)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
