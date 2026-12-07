import Submission.SectorEdgeGap
import Submission.SectorOppositeBranch
import Submission.SectorOuterBranch
import Submission.SectorTurningBranch

namespace Submission.SectorEndpointClassification

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (k : SectorIndex)
  (hsector :
    F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
  (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

private abbrev CurveSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (x : Plane) : Prop :=
  x ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

include hsector hembedded in
/-- The two complementary gaps between any tangent-key ordered pair of
cycle edges have matching endpoint labels. -/
theorem cycle_gap_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edFirst edSecond :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (AFirst :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edFirst)
    (ASecond :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edSecond)
    (hvFirst : v ∈ edFirst.1.toFinset)
    (hvSecond : v ∈ edSecond.1.toFinset)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v)
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edFirst) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edSecond))) :
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edFirst v AFirst) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edSecond v ASecond)) ∧
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edSecond v ASecond) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edFirst v AFirst)) := by
  by_cases hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v
  · by_cases hSecondLeft :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple edSecond v
    · exact
        Submission.SectorEdgeGap.commonLeft_gap_relations
          S F hsupport hsimple k hsector hembedded T e v
            edFirst edSecond AFirst ASecond
            hFirstLeft hSecondLeft hkey hballModel
    · have hcontra :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector edSecond edFirst v
            hSecondLeft hFirstLeft
      exact False.elim ((not_lt_of_ge hkey.le) hcontra)
  · by_cases hSecondLeft :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple edSecond v
    · exact
        Submission.SectorEdgeGap.oppositeDirection_gap_relations
          S F hsupport hsimple k hsector hembedded T e v
            edFirst edSecond AFirst ASecond hvFirst hvSecond
            hFirstLeft hSecondLeft hballModel
    · exact
        Submission.SectorEdgeGap.commonRight_gap_relations
          S F hsupport hsimple k hsector hembedded T e v
            edFirst edSecond AFirst ASecond hvFirst hvSecond
            hFirstLeft hSecondLeft hkey hballModel

include hsector hembedded in
/-- A third branch has the label of the gap following the first of two
cycle germs exactly when its tangent germ lies strictly between them. -/
theorem branch_sample_classification
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edFirst edSecond ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (AFirst :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edFirst)
    (ASecond :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edSecond)
    (sample : Plane)
    (hvFirst : v ∈ edFirst.1.toFinset)
    (hvSecond : v ∈ edSecond.1.toFinset)
    (hv : v ∈ ed.1.toFinset)
    (hEdFirst : ed ≠ edFirst)
    (hEdSecond : ed ≠ edSecond)
    (hkey :
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v)
    (hsample :
      ∀ u,
        let c :=
          Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed
        u ∈
            Set.Ioo
              (k.sweepCoord c.1.2.1)
              (k.sweepCoord c.1.2.2) →
          (CurveSide S F hsupport hsimple T e sample ↔
            CurveSide S F hsupport hsimple T e
              (k.pointOfCoords u (k.circleGraph c.1.1 u))))
    (hballModel :
      ∃ ε > 0,
        ∀ x ∈ Metric.ball (v.1 : Plane) ε,
          (x ∈
                Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e) ↔
            x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edFirst) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edSecond))) :
    ((CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edFirst v AFirst)) ↔
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v ∈
        Set.Ioo
          (Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edFirst v)
          (Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edSecond v)) := by
  let firstKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple edFirst v
  let secondKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple edSecond v
  let branchKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple ed v
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.edgeFollowingSample
        S F hsupport hsimple k T e edFirst v AFirst)
  have hBranchFirst : branchKey ≠ firstKey := by
    intro hEq
    apply hEdFirst
    exact
      Submission.SectorRotation.edgeGermKey_injective
        S F hsupport hsimple k hsector ed edFirst v hv hvFirst
          (by simpa [branchKey, firstKey] using hEq)
  have hBranchSecond : branchKey ≠ secondKey := by
    intro hEq
    apply hEdSecond
    exact
      Submission.SectorRotation.edgeGermKey_injective
        S F hsupport hsimple k hsector ed edSecond v hv hvSecond
          (by simpa [branchKey, secondKey] using hEq)
  have hPrecedingFirstNot :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edFirst v AFirst) ↔
        ¬middle := by
    simpa [middle, CurveSide] using
      Submission.SectorDartSides.edgePreceding_iff_edgeFollowing_not
        S F hsupport hsimple k T e edFirst v AFirst
  by_cases hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v
  · by_cases hSecondLeft :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple edSecond v
    · have hgap :=
        Submission.SectorEdgeGap.commonLeft_gap_relations
          S F hsupport hsimple k hsector hembedded T e v
            edFirst edSecond AFirst ASecond
            hFirstLeft hSecondLeft hkey hballModel
      by_cases hLeft :
          Submission.SectorRotation.IsLeft
            S F hsupport hsimple ed v
      · have hrel :=
          Submission.SectorTurningBranch.commonLeft_outgoing_three_edge_relations
              S F hsupport hsimple k hsector hembedded T e v
                edFirst edSecond ed sample AFirst ASecond
                hEdFirst hEdSecond hFirstLeft hSecondLeft hLeft
                hsample hkey hballModel
        rcases lt_or_gt_of_ne hBranchFirst with hBefore | hAfterFirst
        · have hnot :
              ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
            have hout :=
              (hrel.1
                (by simpa [branchKey, firstKey] using hBefore)).trans
                  hPrecedingFirstNot
            tauto
          exact iff_of_false
            (by simpa [middle] using hnot)
            (fun h => (not_lt_of_ge hBefore.le) h.1)
        · rcases lt_or_gt_of_ne hBranchSecond with
            hBeforeSecond | hAfterSecond
          · exact iff_of_true
              (by
                simpa [middle, branchKey, firstKey, secondKey] using
                  hrel.2.1
                    (by simpa [branchKey, firstKey] using hAfterFirst)
                    (by simpa [branchKey, secondKey] using hBeforeSecond))
              ⟨hAfterFirst, hBeforeSecond⟩
          · have hnot :
                ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
              have hout :
                  CurveSide S F hsupport hsimple T e sample ↔ ¬middle :=
                (hrel.2.2
                  (by simpa [branchKey, secondKey] using hAfterSecond)).trans
                  (hgap.2.trans hPrecedingFirstNot)
              tauto
            exact iff_of_false
              (by simpa [middle] using hnot)
              (fun h => (not_lt_of_ge hAfterSecond.le) h.2)
      · have hbefore :
            branchKey < firstKey := by
          simpa [branchKey, firstKey] using
            Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
              S F hsupport hsimple k hsector ed edFirst v
                hLeft hFirstLeft
        have hrel :=
          Submission.SectorOuterBranch.commonLeft_incoming_three_edge_outer
              S F hsupport hsimple k hsector hembedded T e v
                edFirst edSecond ed sample AFirst hv
                hFirstLeft hSecondLeft hLeft hsample hkey hballModel
        have hnot :
            ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
          have hout := hrel.trans hPrecedingFirstNot
          tauto
        exact iff_of_false
          (by simpa [middle] using hnot)
          (fun h => (not_lt_of_ge hbefore.le) h.1)
    · have hcontra :
          secondKey < firstKey := by
        simpa [secondKey, firstKey] using
          Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
            S F hsupport hsimple k hsector edSecond edFirst v
              hSecondLeft hFirstLeft
      exact False.elim ((not_lt_of_ge hkey.le) hcontra)
  · by_cases hSecondLeft :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple edSecond v
    · have hgap :=
        Submission.SectorEdgeGap.oppositeDirection_gap_relations
          S F hsupport hsimple k hsector hembedded T e v
            edFirst edSecond AFirst ASecond hvFirst hvSecond
            hFirstLeft hSecondLeft hballModel
      by_cases hLeft :
          Submission.SectorRotation.IsLeft
            S F hsupport hsimple ed v
      · have hFirstBefore :
            firstKey < branchKey := by
          simpa [firstKey, branchKey] using
            Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
              S F hsupport hsimple k hsector edFirst ed v
                hFirstLeft hLeft
        have hrel :=
          Submission.SectorOppositeBranch.outgoing_three_edge_relations
            S F hsupport hsimple k hsector hembedded T e v
              edFirst edSecond ed sample ASecond
              hvFirst hvSecond hEdSecond
              hFirstLeft hSecondLeft hLeft hsample hballModel
        rcases lt_or_gt_of_ne hBranchSecond with
          hBeforeSecond | hAfterSecond
        · exact iff_of_true
            (by
              simpa [middle] using
                (hrel.1
                  (by simpa [branchKey, secondKey] using hBeforeSecond)).trans
                    hgap.1.symm)
            ⟨hFirstBefore, hBeforeSecond⟩
        · have hnot :
              ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
            have hout :
                CurveSide S F hsupport hsimple T e sample ↔ ¬middle :=
              (hrel.2
                (by simpa [branchKey, secondKey] using hAfterSecond)).trans
                (hgap.2.trans hPrecedingFirstNot)
            tauto
          exact iff_of_false
            (by simpa [middle] using hnot)
            (fun h => (not_lt_of_ge hAfterSecond.le) h.2)
      · have hBranchBeforeSecond :
            branchKey < secondKey := by
          simpa [branchKey, secondKey] using
            Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
              S F hsupport hsimple k hsector ed edSecond v
                hLeft hSecondLeft
        have hrel :=
          Submission.SectorOppositeBranch.incoming_three_edge_relations
            S F hsupport hsimple k hsector hembedded T e v
              edFirst edSecond ed sample AFirst
              hvFirst hvSecond hv hEdFirst
              hFirstLeft hSecondLeft hLeft hsample hballModel
        rcases lt_or_gt_of_ne hBranchFirst with hBefore | hAfter
        · have hnot :
              ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
            have hout :=
              (hrel.1
                (by simpa [branchKey, firstKey] using hBefore)).trans
                hPrecedingFirstNot
            tauto
          exact iff_of_false
            (by simpa [middle] using hnot)
            (fun h => (not_lt_of_ge hBefore.le) h.1)
        · exact iff_of_true
            (by
              simpa [middle] using
                hrel.2 (by simpa [branchKey, firstKey] using hAfter))
            ⟨hAfter, hBranchBeforeSecond⟩
    · have hgap :=
        Submission.SectorEdgeGap.commonRight_gap_relations
          S F hsupport hsimple k hsector hembedded T e v
            edFirst edSecond AFirst ASecond
            hvFirst hvSecond hFirstLeft hSecondLeft hkey hballModel
      by_cases hLeft :
          Submission.SectorRotation.IsLeft
            S F hsupport hsimple ed v
      · have hafter :
            secondKey < branchKey := by
          simpa [secondKey, branchKey] using
            Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
              S F hsupport hsimple k hsector edSecond ed v
                hSecondLeft hLeft
        have hrel :=
          Submission.SectorOuterBranch.commonRight_outgoing_three_edge_outer
              S F hsupport hsimple k hsector hembedded T e v
                edFirst edSecond ed sample ASecond hvFirst hvSecond
                hFirstLeft hSecondLeft hLeft hsample hkey hballModel
        have hnot :
            ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
          have hout :
              CurveSide S F hsupport hsimple T e sample ↔ ¬middle :=
            hrel.trans (hgap.2.trans hPrecedingFirstNot)
          tauto
        exact iff_of_false
          (by simpa [middle] using hnot)
          (fun h => (not_lt_of_ge hafter.le) h.2)
      · have hrel :=
          Submission.SectorTurningBranch.commonRight_incoming_three_edge_relations
              S F hsupport hsimple k hsector hembedded T e v
                edFirst edSecond ed sample AFirst ASecond
                hvFirst hvSecond hv hEdFirst hEdSecond
                hFirstLeft hSecondLeft hLeft hsample hkey hballModel
        rcases lt_or_gt_of_ne hBranchFirst with hBefore | hAfterFirst
        · have hnot :
              ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
            have hout :=
              (hrel.1
                (by simpa [branchKey, firstKey] using hBefore)).trans
                  hPrecedingFirstNot
            tauto
          exact iff_of_false
            (by simpa [middle] using hnot)
            (fun h => (not_lt_of_ge hBefore.le) h.1)
        · rcases lt_or_gt_of_ne hBranchSecond with
            hBeforeSecond | hAfterSecond
          · exact iff_of_true
              (by
                simpa [middle] using
                  hrel.2.1
                    (by simpa [branchKey, firstKey] using hAfterFirst)
                    (by simpa [branchKey, secondKey] using hBeforeSecond))
              ⟨hAfterFirst, hBeforeSecond⟩
          · have hnot :
                ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
              have hout :
                  CurveSide S F hsupport hsimple T e sample ↔ ¬middle :=
                (hrel.2.2
                  (by simpa [branchKey, secondKey] using hAfterSecond)).trans
                  (hgap.2.trans hPrecedingFirstNot)
              tauto
            exact iff_of_false
              (by simpa [middle] using hnot)
              (fun h => (not_lt_of_ge hAfterSecond.le) h.2)

end Submission.SectorEndpointClassification
