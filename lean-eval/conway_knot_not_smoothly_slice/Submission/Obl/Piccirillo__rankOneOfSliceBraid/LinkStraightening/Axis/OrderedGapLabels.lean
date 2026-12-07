-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/OrderedGapLabels.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.OrderedCuts

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.OrderedCuts

open Set

/-- The labels of the gaps and their marked ends when the enumeration of
the interior points is allowed to run in either direction. -/
structure GapLabels {a b : ℝ} {C : Finset ℝ} (P : OrderedCuts a b C) {n : ℕ} (x : Fin n → ℝ) where
  gaps : Fin (n+1) ≃ Fin (C.card+1)
  neighbors : ∀ i (u v : Fin (C.card+1)), u.succ = v.castSucc → P.time u.succ = x i →
    ({u,v} : Set (Fin (C.card+1))) = {gaps i.castSucc,gaps i.succ}
  extreme : ∀ j, j = 0 ∨ j = Fin.last n → gaps j = 0 ∨ gaps j = Fin.last C.card
  interval : ∀ i j : Fin n, i.succ = j.castSucc →
    P.closedGap (gaps i.succ) = uIcc (x i) (x j)

private theorem increasing_labels {a b : ℝ} {C : Finset ℝ} (P : OrderedCuts a b C)
    {n : ℕ} (x : Fin n → ℝ) (card : C.card = n) (mem : ∀ i, x i ∈ C)
    (mono : StrictMono x) : Nonempty (GapLabels P x) := by
  subst n
  let inner (i : Fin C.card) := P.time i.castSucc.succ
  have inside (i : Fin C.card) : inner i ∈ C := by
    have pos := (P.in_interval _).1.trans_lt (P.increasing i.castSucc)
    have neg := (P.increasing i.succ).trans_le (P.in_interval _).2
    exact (P.internal_iff (show inner i ∈ Ioo a b from ⟨pos,neg⟩)).mpr ⟨i.castSucc,i.succ,rfl,rfl⟩
  have inc : StrictMono inner := fun i j ij => P.time.strictMono (show i.val+1 < j.val+1 by omega)
  have time (i : Fin C.card) : P.time i.castSucc.succ = x i :=
    congrFun ((Finset.orderEmbOfFin_unique rfl inside inc).trans
      (Finset.orderEmbOfFin_unique rfl mem mono).symm) i
  refine ⟨⟨Equiv.refl _,?_,fun _ hj => hj,?_⟩⟩
  · intro i u v adj visit
    have eu := Fin.succ_inj.mp (P.time.injective (visit.trans (time i).symm))
    have ev : v = i.succ := Fin.castSucc_inj.mp (adj.symm.trans (by rw [eu]; rfl))
    simp only [eu,ev,Equiv.refl_apply]
  · intro i j adj
    have ij : i < j := show i.val < j.val from by have := congrArg Fin.val adj; simp at this; omega
    change Icc (P.time i.succ.castSucc) (P.time i.succ.succ) = _
    rw [uIcc_of_le (mono ij).le,show P.time i.succ.castSucc = x i from time i,
      show P.time i.succ.succ = x j from (congrArg (fun v => P.time v.succ) adj).trans (time j)]

/-- The sorted gap labels also apply when the edge coordinate decreases
as the true radial parameter increases. -/
theorem gap_labels {a b : ℝ} {C : Finset ℝ} (P : OrderedCuts a b C)
    {n : ℕ} (x : Fin n → ℝ) (card : C.card = n) (mem : ∀ i, x i ∈ C)
    (ordered : StrictMono x ∨ StrictAnti x) : Nonempty (GapLabels P x) := by
  rcases ordered with mono | anti
  · exact increasing_labels P x card mem mono
  let y (i : Fin n) := x i.rev
  have mono : StrictMono y := fun _ _ lt => anti (Fin.rev_lt_rev.mpr lt)
  obtain ⟨A⟩ := increasing_labels P y card (fun i => mem i.rev) mono
  refine ⟨⟨Fin.revPerm.trans A.gaps,?_,?_,?_⟩⟩
  · intro i u v adj visit
    have h := A.neighbors i.rev u v adj (by simpa only [y,Fin.rev_rev] using visit)
    simpa only [Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_castSucc,Fin.rev_succ,
      Set.pair_comm (A.gaps i.rev.succ) (A.gaps i.rev.castSucc)] using h
  · intro j ends
    apply A.extreme
    rcases ends with rfl | rfl
    · exact Or.inr (Fin.rev_zero n)
    · exact Or.inl (Fin.rev_last n)
  · intro i j adj
    have revAdj : j.rev.succ = i.rev.castSucc := by
      simpa only [Fin.rev_castSucc,Fin.rev_succ] using congrArg Fin.rev adj.symm
    have h := A.interval j.rev i.rev revAdj
    simpa only [Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_succ,←revAdj,y,Fin.rev_rev,
      uIcc_comm (x i) (x j)] using h

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.OrderedCuts
