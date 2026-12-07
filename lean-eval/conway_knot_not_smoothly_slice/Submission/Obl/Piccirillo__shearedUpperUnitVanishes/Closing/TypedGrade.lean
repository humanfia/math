-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TypedGrade.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TypedEntries

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk ColorBundle ColorBundle.Charts
noncomputable section

abbrev Basis {n : ℕ} {E : Type} (L R : Table) (φ : E → Bool) :=
  (joined (finalCharts n E) (gens n L) (gens n R)).Fiber φ

def stateOf {n : ℕ} {E : Type} (L R : Table) {φ : E → Bool} (a : Basis (n := n) L R φ) :=
  named L R a.val.1 (Nat.ofBits a.val.2)

theorem diskPoint_state {n : ℕ} {E : Type} (L R : Table) {φ : E → Bool} (a : Basis (n := n) L R φ) :
    diskPoint (n := n) L R φ a.val.1 (Nat.ofBits a.val.2) = a := by
  rcases a with ⟨⟨p,l⟩,h⟩
  apply Subtype.ext
  apply congrArg (fun y => (⟨p,y⟩ : (joined (finalCharts n E) (gens n L) (gens n R)).Gen))
  funext i
  exact (Nat.testBit_ofBits l).trans (dite_eq_left i.isLt)

theorem pop_ofBits {k : ℕ} (l : Fin k → Bool) : pop (Nat.ofBits l) = Nat.card {i // l i = true} := by
  classical
  rw [pop_eq_sum (Nat.ofBits_lt_two_pow l),Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_ofBits, dite_eq_left i.isLt]
  cases l i <;> rfl

theorem stateOf_point {n : ℕ} {E : Type} (L R : Table) (φ : E → Bool) (p : Site L × Site R) (x : ℕ)
    (spec : Recorded n (L.data.vertex (siteID p.1)).matching (R.data.vertex (siteID p.2)).matching)
    (hx : x < 2^(circleCount n L.data R.data (named L R p x))) :
    stateOf L R (diskPoint (n := n) L R φ p x) = named L R p x := by
  apply congrArg (named L R p)
  let k := (cell (finalCharts n E) (gens n L) (gens n R) p).count
  have e : k = circleCount n L.data R.data (named L R p x) := spec.count
  exact (Nat.ofBits_testBit x k).trans (Nat.mod_eq_of_lt (e.symm ▸ hx))

theorem stateOf_bound {n : ℕ} {E : Type} (L R : Table) {φ : E → Bool} (a : Basis (n := n) L R φ)
    (spec : Recorded n (L.data.vertex (siteID a.val.1.1)).matching (R.data.vertex (siteID a.val.1.2)).matching) :
    (stateOf L R a).label < 2^(circleCount n L.data R.data (stateOf L R a)) := by
  exact (Nat.ofBits_lt_two_pow a.val.2).trans_eq (congrArg (2^·) spec.count)

theorem quantum_stateOf {n : ℕ} {E : Type} (L R : Table) {φ : E → Bool} (a : Basis (n := n) L R φ)
    (spec : Recorded n (L.data.vertex (siteID a.val.1.1)).matching (R.data.vertex (siteID a.val.1.2)).matching) :
    (joined (finalCharts n E) (gens n L) (gens n R)).q a.val = stateQuantum n L.data R.data (stateOf L R a) := by
  let k := (cell (finalCharts n E) (gens n L) (gens n R) a.val.1).count
  let v := (L.data.vertex (siteID a.val.1.1)).quantum + (R.data.vertex (siteID a.val.1.2)).quantum
  have ec : k = circleCount n L.data R.data (stateOf L R a) := spec.count
  have ep : pop (stateOf L R a).label = Nat.card {i // a.val.2 i = true} := pop_ofBits a.val.2
  change v + ((k : ℤ) - 2 * _) = v + (circleCount n L.data R.data (stateOf L R a) : ℤ) - 2 * _
  rw [← ec,ep]
  ring

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
