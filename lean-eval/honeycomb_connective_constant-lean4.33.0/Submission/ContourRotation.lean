import Submission.PolygonRotation

open LeanEval.Combinatorics.HoneycombConnectiveConstant

namespace Submission.ContourRotation

open Submission.MixedContour
open Submission.PolygonRotation
open Submission.MidEdge Submission.Observable Submission.Strip Submission.BoundaryWinding
  Submission.Geometry

lemma rightContour_cyclicHeadingTurnCount_signed {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    cyclicHeadingTurnCount (rightContourHeadingCode walk) = 12 := by
  have supported : @StrictlySupported (n + 4) (rightContourPoint width height walk)
      (⟨n + 3, by omega⟩ : Fin (n + 5)) ((1 : ℤ) : ℝ) := by
    simpa using rightContour_strictlySupported walkContained endEdgeRight
  have total := supported_polygon_cyclicHeadingTurnCount_direct 1 (Or.inl rfl)
    (rightContourPoint width height walk) (rightContourHeadingCode walk)
    (⟨n + 3, by omega⟩ : Fin (n + 5))
    (rightContour_heading_realized walk endEdgeRight)
    (rightContour_cyclicSegmentSimple walkValid walkContained endEdgeRight)
    supported
  norm_num at total ⊢
  exact total

lemma topContour_cyclicHeadingTurnCount_signed {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    cyclicHeadingTurnCount (topContourHeadingCode walk) = 12 := by
  have supported : @StrictlySupported (n + 3) (topContourPoint height walk)
      (⟨n + 2, by omega⟩ : Fin (n + 4)) ((1 : ℤ) : ℝ) := by
    simpa using topContour_strictlySupported walkContained endEdgeTop
  have total := supported_polygon_cyclicHeadingTurnCount_direct 1 (Or.inl rfl)
    (topContourPoint height walk) (topContourHeadingCode walk)
    (⟨n + 2, by omega⟩ : Fin (n + 4))
    (topContour_heading_realized walk endEdgeTop)
    (topContour_cyclicSegmentSimple walkValid walkContained endEdgeTop)
    supported
  norm_num at total ⊢
  exact total

lemma bottomContour_cyclicHeadingTurnCount_signed {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    cyclicHeadingTurnCount (bottomContourHeadingCode walk) = -12 := by
  have supported : @StrictlySupported (n + 3) (bottomContourPoint height walk)
      (⟨n + 2, by omega⟩ : Fin (n + 4)) (((-1 : ℤ)) : ℝ) := by
    simpa using bottomContour_strictlySupported walkContained endEdgeBottom
  have total := supported_polygon_cyclicHeadingTurnCount_direct (-1) (Or.inr rfl)
    (bottomContourPoint height walk) (bottomContourHeadingCode walk)
    (⟨n + 2, by omega⟩ : Fin (n + 4))
    (bottomContour_heading_realized walk endEdgeBottom)
    (bottomContour_cyclicSegmentSimple walkValid walkContained endEdgeBottom)
    supported
  norm_num at total ⊢
  exact total

lemma leftContour_cyclicHeadingTurnCount_signed_above {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (capHeading : SegmentHasHeading
      (Submission.EmbeddedArc.scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge))
      (Submission.EmbeddedArc.scaledEdgeMidpoint distinguishedStartEdge) 9) :
    cyclicHeadingTurnCount (leftContourHeadingCode walk 9) = 12 := by
  have supported : @StrictlySupported (n + 2) (leftContourPoint walk)
      (Fin.last (n + 2)) ((1 : ℤ) : ℝ) := by
    simpa using leftContour_strictlySupported_above walkContained endEdgeLeft capHeading
  have total := supported_polygon_cyclicHeadingTurnCount_direct 1 (Or.inl rfl)
    (leftContourPoint walk) (leftContourHeadingCode walk 9) (Fin.last (n + 2))
    (leftContour_heading_realized walk 9 capHeading)
    (leftContour_cyclicSegmentSimple walkValid walkContained endEdgeLeft) supported
  norm_num at total ⊢
  exact total

lemma leftContour_cyclicHeadingTurnCount_signed_below {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge))
    (capHeading : SegmentHasHeading
      (Submission.EmbeddedArc.scaledEdgeMidpoint (walk.endEdge distinguishedStartEdge))
      (Submission.EmbeddedArc.scaledEdgeMidpoint distinguishedStartEdge) 3) :
    cyclicHeadingTurnCount (leftContourHeadingCode walk 3) = -12 := by
  have supported : @StrictlySupported (n + 2) (leftContourPoint walk)
      (Fin.last (n + 2)) (((-1 : ℤ)) : ℝ) := by
    simpa using leftContour_strictlySupported_below walkContained endEdgeLeft capHeading
  have total := supported_polygon_cyclicHeadingTurnCount_direct (-1) (Or.inr rfl)
    (leftContourPoint walk) (leftContourHeadingCode walk 3) (Fin.last (n + 2))
    (leftContour_heading_realized walk 3 capHeading)
    (leftContour_cyclicSegmentSimple walkValid walkContained endEdgeLeft) supported
  norm_num at total ⊢
  exact total

theorem rightBoundaryWinding_exact {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeRight : IsRightBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    midEdgeWinding distinguishedStartEdge walk = 0 := by
  have closed := rightContour_cyclicHeadingTurnCount_signed walkValid walkContained endEdgeRight
  have split := rightCyclicHeadingTurnCount_eq walkContained endEdgeRight
  rw [closed] at split
  have heading : midEdgeHeadingTurnCount distinguishedStartEdge walk = 0 := by omega
  have doubled := midEdgeHeadingTurnCount_eq_twice
    (startEdge := distinguishedStartEdge) (walk := walk) walkValid
  have turns : midEdgeTurnCount distinguishedStartEdge walk = 0 := by omega
  exact rightBoundaryWinding_exact_of_turnCount_bounds walkValid walkContained endEdgeRight
    (by omega) (by omega)

theorem topBoundaryWinding_exact {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeTop : IsTopBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    midEdgeWinding distinguishedStartEdge walk = 2 * Real.pi / 3 := by
  have closed := topContour_cyclicHeadingTurnCount_signed walkValid walkContained endEdgeTop
  have split := topCyclicHeadingTurnCount_eq walkContained endEdgeTop
  rw [closed] at split
  have heading : midEdgeHeadingTurnCount distinguishedStartEdge walk = 4 := by omega
  have doubled := midEdgeHeadingTurnCount_eq_twice
    (startEdge := distinguishedStartEdge) (walk := walk) walkValid
  have turns : midEdgeTurnCount distinguishedStartEdge walk = 2 := by omega
  exact topBoundaryWinding_exact_of_turnCount_bounds walkValid walkContained endEdgeTop
    (by omega) (by omega)

theorem bottomBoundaryWinding_exact {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeBottom : IsBottomBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    midEdgeWinding distinguishedStartEdge walk = -(2 * Real.pi / 3) := by
  have closed := bottomContour_cyclicHeadingTurnCount_signed walkValid walkContained endEdgeBottom
  have split := bottomCyclicHeadingTurnCount_eq walkContained endEdgeBottom
  rw [closed] at split
  have heading : midEdgeHeadingTurnCount distinguishedStartEdge walk = -4 := by omega
  have doubled := midEdgeHeadingTurnCount_eq_twice
    (startEdge := distinguishedStartEdge) (walk := walk) walkValid
  have turns : midEdgeTurnCount distinguishedStartEdge walk = -2 := by omega
  exact bottomBoundaryWinding_exact_of_turnCount_bounds walkValid walkContained endEdgeBottom
    (by omega) (by omega)

theorem leftBoundaryWinding_exact {n width height : ℕ}
    {walk : MidEdgeWalkData n} (walkValid : IsValidMidEdgeWalk distinguishedStartEdge walk)
    (walkContained : WalkContainedIn (finiteStrip width height) distinguishedStartEdge walk)
    (endEdgeLeft : IsLeftBoundaryEdge width height (walk.endEdge distinguishedStartEdge)) :
    midEdgeWinding distinguishedStartEdge walk = Real.pi ∨
      midEdgeWinding distinguishedStartEdge walk = -Real.pi := by
  rcases leftCap_heading endEdgeLeft walkValid.2.2.2 with capHeading | capHeading
  · have closed := leftContour_cyclicHeadingTurnCount_signed_above
      walkValid walkContained endEdgeLeft capHeading
    have split := leftCyclicHeadingTurnCount_eq (capCode := (9 : Fin 12))
      walkContained endEdgeLeft (Or.inl rfl)
    rw [closed] at split
    have heading : midEdgeHeadingTurnCount distinguishedStartEdge walk = 6 := by
      have split' : 12 = midEdgeHeadingTurnCount distinguishedStartEdge walk + 6 := by
        simpa [distinguishedStartEdge, originEdge, origin] using split
      omega
    have doubled := midEdgeHeadingTurnCount_eq_twice
      (startEdge := distinguishedStartEdge) (walk := walk) walkValid
    have turns : midEdgeTurnCount distinguishedStartEdge walk = 3 := by omega
    exact leftBoundaryWinding_exact_of_turnCount_bounds walkValid walkContained endEdgeLeft
      (by omega) (by omega)
  · have closed := leftContour_cyclicHeadingTurnCount_signed_below
      walkValid walkContained endEdgeLeft capHeading
    have split := leftCyclicHeadingTurnCount_eq (capCode := (3 : Fin 12))
      walkContained endEdgeLeft (Or.inr rfl)
    rw [closed] at split
    have heading : midEdgeHeadingTurnCount distinguishedStartEdge walk = -6 := by
      have split' : -12 = midEdgeHeadingTurnCount distinguishedStartEdge walk + (-6) := by
        simpa [distinguishedStartEdge, originEdge, origin] using split
      omega
    have doubled := midEdgeHeadingTurnCount_eq_twice
      (startEdge := distinguishedStartEdge) (walk := walk) walkValid
    have turns : midEdgeTurnCount distinguishedStartEdge walk = -3 := by omega
    exact leftBoundaryWinding_exact_of_turnCount_bounds walkValid walkContained endEdgeLeft
      (by omega) (by omega)

end Submission.ContourRotation
