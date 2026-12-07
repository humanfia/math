-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TypedRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TypedGrade
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ClosedEdit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk ColorBundle ColorBundle.Charts
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

/-- On an actual column the only difference between the quantum projection
and the bidegree test is a homological degree at which the row vanishes. -/
private theorem leading_value (n : ℕ) (A B : Disk) (a : BasisState) (q : ℤ) (v : ℂ)
    (bound : a.label < 2^(circleCount n A B a)) (hv : stateHom A B a ≠ 0 → v = 0) :
    (if q = stateQuantum n A B a then v else 0) = (if grade n A B a 0 q then v else 0) := by
  by_cases h : stateHom A B a = 0
  · simp only [grade_iff,bound,h,and_self,true_and]
    by_cases e : q = stateQuantum n A B a <;> simp [e,eq_comm (a := stateQuantum n A B a)]
  · simp [hv h]

variable {n : ℕ} {E : Type} (L R : Table) (φ : E → Bool)
  (X : Realization (closedDisks n E L R) φ (unitPoint L R φ))
  (recorded : ∀ p : Site L × Site R, Recorded n (L.data.vertex (siteID p.1)).matching
    (R.data.vertex (siteID p.2)).matching)

include recorded

theorem realization_q (i : Basis (n := n) L R φ) :
    X.problem.q i = stateQuantum n L.data R.data (stateOf L R i) :=
  (congrFun X.grade i).trans (quantum_stateOf L R i (recorded i.val.1))

theorem leading_closedD (p : Site L × Site R) (y : ℕ) (q : ℤ)
    (gr : grade n L.data R.data (named L R p y) 1 q = true)
    (deg : rowDegree L.data R.data (named L R p y) = true)
    (leftOne : ∀ c, dotCharacter n (L.data.vertex (siteID p.1)).matching (L.data.vertex (siteID p.1)).matching 0 c = 1)
    (rightOne : ∀ c, dotCharacter n (R.data.vertex (siteID p.2)).matching (R.data.vertex (siteID p.2)).matching 0 c = 1)
    (i : Basis (n := n) L R φ) :
    ((leading X.problem.q X.problem.q X.problem.D (diskPoint L R φ p y) i : ℚ) : ℂ) =
      colorDifferential n L.data R.data q (named L R p y) (stateOf L R i) := by
  let j := diskPoint (n := n) L R φ p y
  have hg := (grade_iff _ _ _ _ _ _).mp gr
  have target : X.problem.q j = q := by
    rw [realization_q L R φ X recorded j]
    rw [show stateOf L R j = _ from stateOf_point L R φ p y (recorded p) hg.1.2]
    exact hg.2
  have val : (X.problem.D j i : ℂ) = valueD n L.data R.data (named L R p y) (stateOf L R i) := by
    have he := congrFun (congrFun X.differential j) i
    have hc := closedD_entry L R φ p i.val.1 y (Nat.ofBits i.val.2) (recorded _) (recorded p)
    rw [diskPoint_state L R i] at hc
    exact he.trans hc
  have van : stateHom L.data R.data (stateOf L R i) ≠ 0 →
      valueD n L.data R.data (named L R p y) (stateOf L R i) = 0 := by
    intro hn
    apply valueD_hom _ _ _ _ _ deg
    rw [hg.1.1]
    omega
  rw [colorDifferential_eq _ _ _ _ _ leftOne rightOne]
  change (↑(if X.problem.q j = X.problem.q i then X.problem.D j i else 0) : ℂ) = _
  rw [apply_ite (fun r : ℚ => (r : ℂ)),Rat.cast_zero,val,target,realization_q L R φ X recorded i]
  exact leading_value n _ _ _ q _ (stateOf_bound L R i (recorded _)) van

theorem leading_closedU (dst : Recorded n L.data.oriented R.data.oriented)
    (dg : markDegree L.data = true) (eg : markDegree R.data = true)
    (i : Basis (n := n) L R φ) :
    ((leading (fun _ => X.problem.Q) X.problem.q X.problem.U () i : ℚ) : ℂ) =
      colorMark n L.data R.data X.problem.Q (stateOf L R i) := by
  have val : (X.problem.U () i : ℂ) = valueU n L.data R.data (stateOf L R i) := by
    have he := congrFun (congrFun X.evaluation ()) i
    have hc := closedU_entry L R φ i.val.1 (Nat.ofBits i.val.2) (recorded _) dst
    rw [diskPoint_state L R i] at hc
    exact he.trans hc
  rw [colorMark_eq]
  change (↑(if X.problem.Q = X.problem.q i then X.problem.U () i else 0) : ℂ) = _
  rw [apply_ite (fun r : ℚ => (r : ℂ)),Rat.cast_zero,val,realization_q L R φ X recorded i]
  exact leading_value n _ _ _ _ _ (stateOf_bound L R i (recorded _)) (valueU_hom _ _ _ _ dg eg)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
