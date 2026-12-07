-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskAssembly.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.EmptyStage
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanClosing

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open ColorBundle DiskReplay
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

variable (r : Bool) (H : Valid r)

def extended (i : Fin 31) (t : Table) :=
  ((stages r H).charts i).assembly.paste (stageRead r i.castSucc H t)
    (RawWord.crossing ((stages r H).negative i)).marked
    (Pattern.output ((stages r H).charts i) ((stages r H).raw i.castSucc).shape
      (RawWord.crossing ((stages r H).negative i)).shape ((stages r H).raw i.castSucc).oriented
      (RawWord.crossing ((stages r H).negative i)).oriented)

/-- Stage checks are shared by the two halves. The expanded table represents
the signed tensor with the next crossing, and its unit pivots lead to the
reduced table in the same physical boundary and oriented output. -/
structure DiskReduction (reduced : Fin 32 → Table) (expanded : Fin 31 → Table) : Prop where
  start : reduced 0 = emptyDisk
  attach : ∀ i, Reduces (extended r H i (reduced i.castSucc)) (stageRead r i.succ H (expanded i))
  cancel : ∀ i, Reduces (canonical r i.succ (expanded i)) (canonical r i.succ (reduced i.succ))

theorem DiskReduction.prefixes {reduced : Fin 32 → Table} {expanded : Fin 31 → Table}
    (d : DiskReduction r H reduced expanded) : ∀ j : Fin 32,
      Reduces ((stages r H).raw j).marked (stageRead r j H (reduced j)) := by
  refine Fin.induction ?_ ?_
  · rw [d.start]
    exact empty_stage r H
  · intro i ih
    let Y := RawWord.crossing ((stages r H).negative i)
    let A := (stages r H).raw i.castSucc
    exact .trans (RawComplex.reductions ((stages r H).charts i) A.cube Y.cube A.oriented Y.oriented ih
      (.refl Y.marked)) (.trans (d.attach i) (stage_reduces r i.succ H (d.cancel i)))

variable (HL : Valid false) (HR : Valid true) (l m : Table)

def terminal := final.assembly.paste (stageRead false 31 HL l) (stageRead true 31 HR m)
  (Pattern.output final ((stages false HL).raw 31).shape ((stages true HR).raw 31).shape
    ((stages false HL).raw 31).oriented ((stages true HR).raw 31).oriented)

theorem terminal_reduction
    (lh : Reduces ((stages false HL).raw 31).marked (stageRead false 31 HL l))
    (rh : Reduces ((stages true HR).raw 31).marked (stageRead true 31 HR m)) :
    Reduces (raw HL HR).marked (terminal HL HR l m) :=
  RawComplex.reductions final _ _ _ _ lh rh

private theorem top : topDegree braid = 1 := by decide +kernel

/-- A correction in the terminal complex lifts through the whole pair of disk
reductions to a dual level-three rank witness on the frozen braid. -/
theorem rank_of_terminal (P : AllPairs)
    (lh : Reduces ((stages false HL).raw 31).marked (stageRead false 31 HL l))
    (rh : Reduces ((stages true HR).raw 31).marked (stageRead true 31 HR m))
    (primitive : ∀ T : Realization (terminal HL HR l m) exterior (target HL HR),
      T.problem.Q = 1 → T.problem.Solved) :
    0 < Submission.Lib.LeeMovieRank.rank (Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.diagram braid) true 3 := by
  obtain ⟨T,qt,transfer⟩ := (terminal_reduction HL HR l m lh rh).trace (realize HL HR P)
  exact rank_of_closed_solved HL HR P (transfer (primitive T (qt.trans top)))

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
