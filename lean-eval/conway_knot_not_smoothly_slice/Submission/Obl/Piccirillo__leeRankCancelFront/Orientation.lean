import Submission.Obl.Piccirillo__leeRankCancelFront.Pair

namespace Submission.Obl.Piccirillo__leeRankCancelFront

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section
attribute [local instance] smoothCircleFintype

open Submission.Lib.LeeDigon

variable {d : Diagram} {dual : Bool} {B : Digon d}

/-- A dot on a strand preserves the simultaneous oriented face. -/
private def verticalDot (B : Digon d) (p : Node d) : Subtype (Vertical B) ≃ Subtype (Vertical B) where
  toFun a := ⟨dot p a.val,a.property⟩
  invFun a := ⟨dot p a.val,a.property⟩
  left_inv a := Subtype.ext (dot_twice p a.val)
  right_inv a := Subtype.ext (dot_twice p a.val)

private theorem flow_incident {a z : Enhancement d} {j : Crossing d}
    (h : a.1 j ≠ z.1 j) {p q : Node d} (hp : incident j p) (hq : incident j q) :
    flow d dual z (dot p a) = flow d dual z (dot q a) := by
  cases dual
  · exact (coefficient_dot_incident h hp hq).trans (coefficient_dot q a z).symm
  · exact (coefficient_dot_incident (Ne.symm h) hq hp).symm.trans (coefficient_dot q z a)

private theorem row_supported (B : Digon d) (hw : 0 < d.word.length) (o : Bool) (a : Enhancement d)
    (h : ¬ Vertical B a) : totalRows d hw o a = 0 := by
  have hn : a.1 ≠ oriented d := fun e => h ⟨congrFun e _,congrFun e _⟩
  exact ite_eq_right hn

namespace Sides

variable (Q : Sides B dual)

/-- The edge from the vertical face to the terminal face kills the coherent
column. The dots on the two incident strands agree across the saddle and
act on the orientation column with distinct eigenvalues. -/
theorem killed (hd : d.Valid) (hw : 0 < d.word.length) :
    (flow d dual).submatrix (Subtype.val : Q.End → _) (Subtype.val : Subtype (Vertical B) → _) *
      ((totalRows d hw).submatrix id (Subtype.val : Subtype (Vertical B) → _)).transpose = 0 := by
  ext b o
  let R := totalRows d hw
  let base : ℚ := ∑ v : Subtype (Vertical B), flow d dual b.val v.val * R o v.val
  let S (p : Node d) : ℚ := ∑ v : Subtype (Vertical B), flow d dual b.val (dot p v.val) * R o v.val
  have factor (p : Node d) : base = rowEigen o p.2 * S p := by
    dsimp only [base,S]
    rw [← (verticalDot B p).sum_comp (fun v => flow d dual b.val v.val * R o v.val), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change flow d dual b.val (dot p v.val) * totalRows d hw o (dot p v.val) = _
    rw [totalRows_dot]
    dsimp only [R]
    ring
  let j := Q.other
  let l : Node d := (j, leftStrand hd j)
  let r : Node d := (j, rightStrand hd j)
  have hl : incident j l := ⟨Or.inl rfl,Or.inl (leftStrand_succ hd j)⟩
  have hr : incident j r := ⟨Or.inl rfl,Or.inr rfl⟩
  have same : S l = S r := by
    apply Finset.sum_congr rfl
    intro v _
    have hm : v.val.1 j ≠ b.val.1 j := by
      rw [((Q.vertical_iff v.val).mp v.property).2, b.property.2]
      cases dual <;> decide
    rw [flow_incident hm hl hr]
  have eq := (factor l).symm.trans (factor r)
  rw [same] at eq
  have ne : rowEigen o l.2 ≠ rowEigen o r.2 := sub_ne_zero.mp (saddleScale_ne_zero hd j o)
  have hz : S r = 0 := by
    by_contra hn
    exact ne (mul_right_cancel₀ hn eq)
  change base = 0
  rw [factor r, hz, mul_zero]

/-- The graph of the correction through the invertible pivot gives a filtered
chain map. It fixes both the alternating functionals and their transposes. -/
def comparison (hd : d.Valid) (hw : 0 < d.word.length) (L : CubeLaws d) :
    Comparison (restrictModel (diagramModel d hw) (Vertical B)) (diagramModel d hw) dual where
  T := Q.toPivot.lift
  chain := by
    have h := Q.toPivot.lift_chain (flow_square L dual)
    cases dual <;> exact h
  hom z v hn := by
    rcases Q.toPivot.lift_support z v hn with rfl | ⟨b,rfl,he⟩
    · rfl
    · have h₁ := (flow_degree L he).1
      have h₂ := (flow_degree L (Q.flow_pivot_ne b)).1
      change homDegree (Q.place b) = homDegree v.val
      omega
  filt z v hn := by
    rcases Q.toPivot.lift_support z v hn with rfl | ⟨b,rfl,he⟩
    · exact le_rfl
    · change signedDegree dual (quantumDegree v.val) ≤ signedDegree dual (quantumDegree (Q.place b))
      rw [Q.quantum_place L b]
      exact (flow_degree L he).2
  rows := Q.toPivot.lift_rows (totalRows d hw) (row_supported B hw)
  cols := Q.toPivot.lift_cols (totalRows d hw) (row_supported B hw) (Q.killed hd hw)

end Sides

/-- Cancelling the digon gives the same ranks as the unshifted vertical face. -/
theorem rank_vertical (B : Digon d) (hd : d.Valid) (opp : oriented d B.second = !oriented d B.first)
    (dual : Bool) (k : ℤ) :
    rank d dual k = (restrictModel (diagramModel d (Nat.zero_lt_of_lt B.first.isLt)) (Vertical B)).rank dual k := by
  let hw := Nat.zero_lt_of_lt B.first.isLt
  let L := diagram_laws hd (List.length_pos_iff.mp hw)
  let A := diagramModel d hw
  let V := restrictModel A (Vertical B)
  rw [← diagramModel_rank hw]
  have F (b : Bool) : Comparison V A b := (Sides.of_opposite B b opp).comparison hd hw L
  apply le_antisymm
  · have h := (F (!dual)).transpose.rank_le k
    simpa only [Bool.not_not] using h
  · exact (F dual).rank_le k

end
end Submission.Obl.Piccirillo__leeRankCancelFront
