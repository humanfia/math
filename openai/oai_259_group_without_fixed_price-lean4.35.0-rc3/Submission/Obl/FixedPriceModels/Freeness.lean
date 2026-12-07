import Submission.Obl.FixedPriceModels.PathLimits
import Submission.Obl.FixedPriceModels.WordTrace
import Submission.Obl.FixedPriceModels.FixedExpectation

/-! # Asymptotic freeness of independent uniform permutation models -/

namespace Submission.Obl.FixedPriceModels

open Filter
open scoped BigOperators Classical

/-- Each fixed nonidentity word fixes a vanishing expected fraction of vertices. -/
theorem expected_fixedFraction_tendsto_zero (g : FreeGroup (Fin 100)) (hg : g ≠ 1) :
    Tendsto (fun n : ℕ =>
      𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g)
      atTop (nhds 0) := by
  let w := g.toWord.reverse
  have hw : FreeGroup.IsReduced w := isReduced_reverse FreeGroup.isReduced_toWord
  have hword : g.toWord ≠ [] := fun h => hg (FreeGroup.toWord_eq_nil_iff.mp h)
  have hL : 0 < w.length := by
    simpa only [w, List.length_reverse] using (List.length_pos_iff.mpr hword)
  let q (m : Fin w.length) (j : Fin (m.val + 1)) : Fin 100 × Bool :=
    w.get (Fin.castLE (Nat.succ_le_of_lt m.isLt) j)
  have hq (m : Fin w.length) : NoBacktrack (q m) :=
    noBacktrack_prefix hw m.val (Nat.succ_le_of_lt m.isLt)
  have hlim := probability_closed_trajectory_tendsto_zero hL q hq
    (fun n p x => wordTrajectory p w x)
    (fun n p x => wordTrajectory_zero p w x)
    (fun n p x m j => wordTrajectory_edges p w x m.val
      (Nat.succ_le_of_lt m.isLt) j)
  simpa only [wordTrajectory_endpoint, w, List.reverse_reverse,
    FreeGroup.mk_toWord, probability_joint_fixed_eq] using hlim

end Submission.Obl.FixedPriceModels
