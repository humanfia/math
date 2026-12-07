import Submission.Lib.QuarticCertificate.Comparison
import Submission.Lib.QuarticCertificate.Trees

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_comparisons

open Submission.Lib.QuarticCertificate QueryComplexity

/-- Compare the two disqualification bits, with the fixed index tie break. -/
def compareFlags {m : ℕ} (i j : Fin m) (a b : Bool) : Bool :=
  if i = j then false else if a = b then decide (i < j) else a

/-- The bounded classical continuation after retaining both proposed addresses. -/
def comparisonTree {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (i : Fin m) (s : Fin r → Bool) (j : Fin m) (u : Fin r → Bool) :
    DecisionTree (Fintype.card (BitIndex m r l N S)) :=
  treeRead (fun b => Fintype.equivFin _ (pointerIndex i s j b)) (fun bs =>
    treeRead (fun b => Fintype.equivFin _ (pointerIndex j u i b)) (fun cs =>
      treeRead (Fin.cons (Fintype.equivFin _ (flagIndex j (decode bs)))
        (Fin.cons (Fintype.equivFin _ (flagIndex i (decode cs))) Fin.elim0))
        (fun flags => .leaf (compareFlags i j (!(flags 0)) (!(flags 1))))))

theorem comparisonTree_eval {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool)
    (i : Fin m) (s : Fin r → Bool) (j : Fin m) (u : Fin r → Bool) :
    (comparisonTree decode i s j u).eval x =
      compareLeft decode (readInput x) i s j u := by
  simp [comparisonTree, treeRead_eval, DecisionTree.eval, compareFlags,
    compareLeft, disqualifies, pointer, readInput]

theorem comparisonTree_depth {m r l N S : ℕ} (decode : (Fin l → Bool) ≃ Fin m)
    (i : Fin m) (s : Fin r → Bool) (j : Fin m) (u : Fin r → Bool) :
    (comparisonTree (N := N) (S := S) decode i s j u).depth ≤ 2 * l + 2 := by
  unfold comparisonTree
  refine (treeRead_depth _ _ (d := l + 2) ?_).trans (by omega)
  intro bs
  apply treeRead_depth (d := 2)
  intro cs
  exact treeRead_depth _ _ (d := 0) (fun flags => le_rfl)

end Submission.Obl.Quartic__addressed_comparisons
