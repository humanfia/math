import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.EndPieces

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (PolyArc Independent)
open Submission.Lib.PolygonalMoves (FinitePL)

noncomputable section

def axialBands (a b : ℝ) : Set R3 := (fun t => axis (-t)) '' Icc a b ∪ axis '' Icc a b

private theorem join_caps {h : R3 ≃ₜ R3} {δ l r : ℝ} (X : TubeArc h δ l r)
    (lr : l < r) {p q : R3} {L U : Set R3} (left : PolyArc (h p) (h X.a) (h '' L))
    (right : PolyArc (h q) (h X.b) (h '' U))
    (low : ∀ x ∈ L, x 1 ≤ l) (high : ∀ x ∈ U, r ≤ x 1) :
    PolyArc (h p) (h q) (h '' ((L ∪ X.S) ∪ U)) := by
  have a := join_spatial_images h left X.physical (fun z hz hs => X.at_low lr hs
    (le_antisymm (low z hz) (X.bounds lr hs).1))
  refine join_spatial_images h a right.symm ?_
  rintro z (hz|hs) ht
  · exact (lr.not_ge ((high z ht).trans (low z hz))).elim
  · exact X.at_high lr hs (le_antisymm (X.bounds lr hs).2 (high z ht))

/-- The physical loop split at two uniform axial collars. The arcs are
presented by their source carriers so the placement and incidence assertions
can be transported through a change of ball coordinates. -/
structure RoutedArcs (h : R3 ≃ₜ R3) (δ s : ℝ) where
  A : Set R3
  B : Set R3
  inner : PolyArc (h (axis (-innerMark δ))) (h (axis (innerMark δ))) (h '' A)
  outer : PolyArc (h (axis (-outerMark δ))) (h (axis (outerMark δ))) (h '' B)
  inside : A ⊆ cutBall s
  outside : Disjoint B (cutClosed s)
  A_height : ∀ x ∈ A, |x 1| ≤ innerMark δ
  B_height : ∀ x ∈ B, 0 < x 0 ∨ outerMark δ ≤ |x 1|
  unknot : ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
    g '' (h '' ((A ∪ B) ∪ axialBands (innerMark δ) (outerMark δ))) = DiskSweep.boundaryEdges {u,v,w}

theorem routed_arcs {h : R3 ≃ₜ R3} {δ : ℝ} (col : PolarCollars h δ) (X : TubeData h δ) :
    Nonempty (RoutedArcs h δ X.s) := by
  let S := X.lower
  let N := X.upper
  have sl := X.C.low
  have sr := X.D.low
  have nl := X.C.high
  have nr := X.D.high
  have ac := X.C.box X.C.has_a
  have ad := X.D.box X.D.has_a
  have bc := X.C.box X.C.has_b
  have bd := X.D.box X.D.has_b
  have sa := X.inside _ X.C.has_a
  have sb := X.inside _ X.C.has_b
  have da := X.outside _ X.D.has_a
  have db := X.outside _ X.D.has_b
  have dp := col.positive
  have ds := col.small
  have lr := X.levels ds
  have lp := S.partition dp ds ac ad sl (sa.trans da)
  have up := N.partition dp ds bc bd nl (sb.trans db)
  have low (x : R3) (hx : x ∈ S.head X.C.a X.D.a ∪ S.outerPart X.C.a X.D.a) : x 1 ≤ X.l := by
    have cut := S.connector_side dp sl sr x (lp.symm ▸ Or.inl hx)
    change -1*X.l ≤ -1*x 1 at cut; linarith
  have high (x : R3) (hx : x ∈ N.head X.C.b X.D.b ∪ N.outerPart X.C.b X.D.b) : X.r ≤ x 1 := by
    have cut := N.connector_side dp nl nr x (up.symm ▸ Or.inl hx)
    change 1*X.r ≤ 1*x 1 at cut; linarith
  obtain ⟨la,lb⟩ := S.pieces h dp ds ac ad sl sr (sa.trans da) col.south col.south_maps
  obtain ⟨ua,ub⟩ := N.pieces h dp ds bc bd nl nr (sb.trans db) col.north col.north_maps
  let A := (S.head X.C.a X.D.a ∪ X.C.S) ∪ N.head X.C.b X.D.b
  let B := (S.outerPart X.C.a X.D.a ∪ X.D.S) ∪ N.outerPart X.C.b X.D.b
  have active : PolyArc (h (axis (S.pole*innerMark δ))) (h (axis (N.pole*innerMark δ))) (h '' A) :=
    join_caps X.C lr la ua (fun z hz => low z (Or.inl hz)) (fun z hz => high z (Or.inl hz))
  have passive : PolyArc (h (axis (S.pole*outerMark δ))) (h (axis (N.pole*outerMark δ))) (h '' B) :=
    join_caps X.D lr lb ub (fun z hz => low z (Or.inr hz)) (fun z hz => high z (Or.inr hz))
  have minus : S.pole = -1 := rfl
  have plus : N.pole = 1 := rfl
  rw [minus,plus,neg_one_mul,one_mul] at active passive
  refine ⟨⟨A,B,active,passive,?_,?_,?_,?_,?_⟩⟩
  · rintro z ((lo|cc)|hi)
    · exact S.head_in_cut dp ds ac ad sl sa da lo
    · exact ⟨thinBox_ball (X.C.box cc),X.inside z cc⟩
    · exact N.head_in_cut dp ds bc bd nl sb db hi
  · apply disjoint_left.mpr
    rintro z ((lo|dd)|hi) closed
    · exact disjoint_left.mp (S.outerPart_away dp ds ac ad sl sr da) lo closed
    · exact (X.outside z dd).not_ge closed.2
    · exact disjoint_left.mp (N.outerPart_away dp ds bc bd nl nr db) hi closed
  · rintro z ((lo|cc)|hi)
    · exact S.head_latitude dp ds sl lo
    · have b := X.C.bounds lr cc
      rw [abs_le,innerMark]
      constructor <;> linarith [X.south.1,X.north.2,b.1,b.2]
    · exact N.head_latitude dp ds nl hi
  · rintro z ((lo|dd)|hi)
    · exact S.outer_latitude dp ds ac ad sl sr lo
    · exact Or.inl (X.s_pos.trans (X.outside z dd))
    · exact N.outer_latitude dp ds bc bd nl nr hi
  · obtain ⟨_,_,g,u,v,w,pg,ind,flatten⟩ := X.rerouted col
    have whole : X.newCircuit = (A ∪ B) ∪ axialBands (innerMark δ) (outerMark δ) := by
      change (X.C.S ∪ N.connector X.C.b X.D.b) ∪ (X.D.S ∪ S.connector X.C.a X.D.a) = _
      rw [up,lp]
      simp only [A,B,axialBands,minus,plus,neg_one_mul,one_mul]
      ac_rfl
    exact ⟨g,u,v,w,pg,ind,whole ▸ flatten⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
