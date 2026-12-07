import Submission.SectorNonTreeTurning
import Submission.SectorTurningRotation
import Submission.SectorOppositeRotation

namespace Submission.SectorNonTreeClassification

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

/-- A second non-tree germ is on the middle side at an opposite-direction
curve vertex exactly when its tangent key lies between the two walk
germs. -/
theorem opposite_sample_classification
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S) (hvf : v ∈ f.1.toFinset)
    (dLeft dRight : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hdLeft :
      dLeft.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdRight :
      dRight.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dLeft) v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dRight) v)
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
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dLeft)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dRight)))) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    let qKey :=
      Submission.SectorRotation.edgeGermKey
        S F hsupport hsimple ff v
    let sample :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple ff Submission.DrawingPaths.oneThird
    let middle : Prop :=
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dLeft hdLeft)
    ((CurveSide S F hsupport hsimple T e sample ↔ middle) ↔
      qKey ∈ Set.Ioo (key dLeft) (key dRight)) := by
  dsimp only
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let ff :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T f
  let qKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple ff v
  let sample :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple ff Submission.DrawingPaths.oneThird
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dLeft hdLeft)
  have hgap :=
    Submission.SectorVertexTransport.oppositeDirection_gap_relations
      S F hsupport hsimple k hsector hembedded T
        e v dLeft dRight hdLeftFst hdRightFst
        hdLeft hdRight hLeftDir hRightDir hballModel
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dLeft hdLeft
  have hqLeftNe : qKey ≠ key dLeft := by
    simpa [qKey, key, ff] using
      Submission.SectorEndpointOrder.nonTreeGermKey_ne_dartGermKey
        S F hsupport hsimple k hsector T f v hvf dLeft hdLeftFst
  have hqRightNe : qKey ≠ key dRight := by
    simpa [qKey, key, ff] using
      Submission.SectorEndpointOrder.nonTreeGermKey_ne_dartGermKey
        S F hsupport hsimple k hsector T f v hvf dRight hdRightFst
  by_cases hqDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple ff v
  · have hleftQ : key dLeft < qKey := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T dLeft) ff v hLeftDir hqDir
      simpa [key, qKey, Submission.SectorRotation.dartGermKey,
        hdLeftFst] using h
    rcases lt_or_gt_of_ne hqRightNe with hqRight | hrightQ
    · have hrel :=
        (Submission.SectorNonTreeOpposite.outgoing_nonTree_relations
          S F hsupport hsimple k hsector hembedded T
            e f hef v hvf dLeft dRight
            hdLeftFst hdRightFst hdLeft hdRight
            hLeftDir hRightDir hqDir hballModel).1
          (by simpa [qKey, key, ff] using hqRight)
      have hmiddle :
          CurveSide S F hsupport hsimple T e sample ↔ middle := by
        simpa [sample, middle, ff] using hrel.trans hgap.1.symm
      exact iff_of_true hmiddle ⟨hleftQ, hqRight⟩
    · have hrel :=
        (Submission.SectorNonTreeOpposite.outgoing_nonTree_relations
          S F hsupport hsimple k hsector hembedded T
            e f hef v hvf dLeft dRight
            hdLeftFst hdRightFst hdLeft hdRight
            hLeftDir hRightDir hqDir hballModel).2
          (by simpa [qKey, key, ff] using hrightQ)
      have hnot :
          ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
        have hout :
            CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
          simpa [sample, middle, ff] using
            hrel.trans (hgap.2.trans hopposite)
        tauto
      exact
        iff_of_false hnot
          (fun h => (not_lt_of_ge hrightQ.le) h.2)
  · have hqRight : qKey < key dRight := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector ff
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T dRight) v hqDir hRightDir
      simpa [key, qKey, Submission.SectorRotation.dartGermKey,
        hdRightFst] using h
    rcases lt_or_gt_of_ne hqLeftNe with hqLeft | hleftQ
    · have hrel :=
        (Submission.SectorNonTreeOpposite.incoming_nonTree_relations
          S F hsupport hsimple k hsector hembedded T
            e f hef v hvf dLeft dRight
            hdLeftFst hdRightFst hdLeft hdRight
            hLeftDir hRightDir hqDir hballModel).1
          (by simpa [qKey, key, ff] using hqLeft)
      have hnot :
          ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
        have hout :
            CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
          simpa [sample, middle, ff] using hrel.trans hopposite
        tauto
      exact
        iff_of_false hnot
          (fun h => (not_lt_of_ge hqLeft.le) h.1)
    · have hrel :=
        (Submission.SectorNonTreeOpposite.incoming_nonTree_relations
          S F hsupport hsimple k hsector hembedded T
            e f hef v hvf dLeft dRight
            hdLeftFst hdRightFst hdLeft hdRight
            hLeftDir hRightDir hqDir hballModel).2
          (by simpa [qKey, key, ff] using hleftQ)
      have hmiddle :
          CurveSide S F hsupport hsimple T e sample ↔ middle := by
        simpa [sample, middle, ff] using hrel
      exact iff_of_true hmiddle ⟨hleftQ, hqRight⟩

/-- Common-left analogue of `opposite_sample_classification`. -/
theorem commonLeft_sample_classification
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S) (hvf : v ∈ f.1.toFinset)
    (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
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
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dFirst)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    let qKey :=
      Submission.SectorRotation.edgeGermKey
        S F hsupport hsimple ff v
    let sample :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple ff Submission.DrawingPaths.oneThird
    let middle : Prop :=
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dFirst hdFirst)
    ((CurveSide S F hsupport hsimple T e sample ↔ middle) ↔
      qKey ∈ Set.Ioo (key dFirst) (key dSecond)) := by
  dsimp only
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let ff :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T f
  let qKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple ff v
  let sample :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple ff Submission.DrawingPaths.oneThird
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst)
  have hgap :=
    Submission.SectorVertexTransport.commonLeft_gap_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond hdFirstFst hdSecondFst
        hdFirst hdSecond hFirstLeft hSecondLeft hkey hballModel
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  have hqFirstNe : qKey ≠ key dFirst := by
    simpa [qKey, key, ff] using
      Submission.SectorEndpointOrder.nonTreeGermKey_ne_dartGermKey
        S F hsupport hsimple k hsector T f v hvf dFirst hdFirstFst
  have hqSecondNe : qKey ≠ key dSecond := by
    simpa [qKey, key, ff] using
      Submission.SectorEndpointOrder.nonTreeGermKey_ne_dartGermKey
        S F hsupport hsimple k hsector T f v hvf dSecond hdSecondFst
  by_cases hqLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple ff v
  · rcases lt_or_gt_of_ne hqFirstNe with hqFirst | hfirstQ
    · have hrel :=
        (Submission.SectorNonTreeTurning.commonLeft_outgoing_nonTree_relations
            S F hsupport hsimple k hsector hembedded T
              e f hef v dFirst dSecond
              hdFirstFst hdSecondFst hdFirst hdSecond
              hFirstLeft hSecondLeft hqLeft hkey hballModel).1
          (by simpa [qKey, key, ff] using hqFirst)
      have hnot :
          ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
        have hout :
            CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
          simpa [sample, middle, ff] using hrel.trans hopposite
        tauto
      exact
        iff_of_false hnot
          (fun h => (not_lt_of_ge hqFirst.le) h.1)
    · rcases lt_or_gt_of_ne hqSecondNe with hqSecond | hsecondQ
      · have hrel :=
          (Submission.SectorNonTreeTurning.commonLeft_outgoing_nonTree_relations
              S F hsupport hsimple k hsector hembedded T
                e f hef v dFirst dSecond
                hdFirstFst hdSecondFst hdFirst hdSecond
                hFirstLeft hSecondLeft hqLeft hkey hballModel).2.1
            (by simpa [qKey, key, ff] using hfirstQ)
            (by simpa [qKey, key, ff] using hqSecond)
        exact
          iff_of_true
            (by simpa [sample, middle, ff] using hrel)
            ⟨hfirstQ, hqSecond⟩
      · have hrel :=
          (Submission.SectorNonTreeTurning.commonLeft_outgoing_nonTree_relations
              S F hsupport hsimple k hsector hembedded T
                e f hef v dFirst dSecond
                hdFirstFst hdSecondFst hdFirst hdSecond
                hFirstLeft hSecondLeft hqLeft hkey hballModel).2.2
            (by simpa [qKey, key, ff] using hsecondQ)
        have hnot :
            ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
          have hout :
              CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
            simpa [sample, middle, ff] using
              hrel.trans (hgap.2.trans hopposite)
          tauto
        exact
          iff_of_false hnot
            (fun h => (not_lt_of_ge hsecondQ.le) h.2)
  · have hqFirst : qKey < key dFirst := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector ff
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T dFirst) v hqLeft hFirstLeft
      simpa [key, qKey, Submission.SectorRotation.dartGermKey,
        hdFirstFst] using h
    have hrel :=
      Submission.SectorNonTreeTurning.commonLeft_incoming_nonTree_outer
        S F hsupport hsimple k hsector hembedded T
          e f hef v hvf dFirst dSecond
          hdFirstFst hdSecondFst hdFirst hdSecond
          hFirstLeft hSecondLeft hqLeft hkey hballModel
    have hnot :
        ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
      have hout :
          CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
        simpa [sample, middle, ff] using hrel.trans hopposite
      tauto
    exact
      iff_of_false hnot
        (fun h => (not_lt_of_ge hqFirst.le) h.1)

/-- Common-right analogue of `opposite_sample_classification`. -/
theorem commonRight_sample_classification
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S) (hvf : v ∈ f.1.toFinset)
    (dFirst dSecond : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) v)
    (hkey :
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond)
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
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dFirst)) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple
                        (Submission.RestrictedDrawing.dartRestrictedEdge
                          S F hsupport T dSecond)))) :
    let key :=
      Submission.SectorRotation.dartGermKey
        S F hsupport hsimple T
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    let qKey :=
      Submission.SectorRotation.edgeGermKey
        S F hsupport hsimple ff v
    let sample :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple ff Submission.DrawingPaths.oneThird
    let middle : Prop :=
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dFirst hdFirst)
    ((CurveSide S F hsupport hsimple T e sample ↔ middle) ↔
      qKey ∈ Set.Ioo (key dFirst) (key dSecond)) := by
  dsimp only
  let key :=
    Submission.SectorRotation.dartGermKey
      S F hsupport hsimple T
  let ff :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T f
  let qKey :=
    Submission.SectorRotation.edgeGermKey
      S F hsupport hsimple ff v
  let sample :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple ff Submission.DrawingPaths.oneThird
  let middle : Prop :=
    CurveSide S F hsupport hsimple T e
      (Submission.SectorDartSides.followingSample
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst)
  have hgap :=
    Submission.SectorVertexTransport.commonRight_gap_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond hdFirstFst hdSecondFst
        hdFirst hdSecond hFirstRight hSecondRight hkey hballModel
  have hopposite :=
    Submission.SectorDartSides.preceding_iff_following_not
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  have hqFirstNe : qKey ≠ key dFirst := by
    simpa [qKey, key, ff] using
      Submission.SectorEndpointOrder.nonTreeGermKey_ne_dartGermKey
        S F hsupport hsimple k hsector T f v hvf dFirst hdFirstFst
  have hqSecondNe : qKey ≠ key dSecond := by
    simpa [qKey, key, ff] using
      Submission.SectorEndpointOrder.nonTreeGermKey_ne_dartGermKey
        S F hsupport hsimple k hsector T f v hvf dSecond hdSecondFst
  by_cases hqLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple ff v
  · have hsecondQ : key dSecond < qKey := by
      have h :=
        Submission.SectorRotation.edgeGermKey_lt_of_not_left_of_left
          S F hsupport hsimple k hsector
            (Submission.RestrictedDrawing.dartRestrictedEdge
              S F hsupport T dSecond) ff v hSecondRight hqLeft
      simpa [key, qKey, Submission.SectorRotation.dartGermKey,
        hdSecondFst] using h
    have hrel :=
      Submission.SectorNonTreeTurning.commonRight_outgoing_nonTree_outer
        S F hsupport hsimple k hsector hembedded T
          e f hef v dFirst dSecond
          hdFirstFst hdSecondFst hdFirst hdSecond
          hFirstRight hSecondRight hqLeft hkey hballModel
    have hnot :
        ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
      have hout :
          CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
        simpa [sample, middle, ff] using
          hrel.trans (hgap.2.trans hopposite)
      tauto
    exact
      iff_of_false hnot
        (fun h => (not_lt_of_ge hsecondQ.le) h.2)
  · rcases lt_or_gt_of_ne hqFirstNe with hqFirst | hfirstQ
    · have hrel :=
        (Submission.SectorNonTreeTurning.commonRight_incoming_nonTree_relations
            S F hsupport hsimple k hsector hembedded T
              e f hef v hvf dFirst dSecond
              hdFirstFst hdSecondFst hdFirst hdSecond
              hFirstRight hSecondRight hqLeft hkey hballModel).1
          (by simpa [qKey, key, ff] using hqFirst)
      have hnot :
          ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
        have hout :
            CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
          simpa [sample, middle, ff] using hrel.trans hopposite
        tauto
      exact
        iff_of_false hnot
          (fun h => (not_lt_of_ge hqFirst.le) h.1)
    · rcases lt_or_gt_of_ne hqSecondNe with hqSecond | hsecondQ
      · have hrel :=
          (Submission.SectorNonTreeTurning.commonRight_incoming_nonTree_relations
              S F hsupport hsimple k hsector hembedded T
                e f hef v hvf dFirst dSecond
                hdFirstFst hdSecondFst hdFirst hdSecond
                hFirstRight hSecondRight hqLeft hkey hballModel).2.1
            (by simpa [qKey, key, ff] using hfirstQ)
            (by simpa [qKey, key, ff] using hqSecond)
        exact
          iff_of_true
            (by simpa [sample, middle, ff] using hrel)
            ⟨hfirstQ, hqSecond⟩
      · have hrel :=
          (Submission.SectorNonTreeTurning.commonRight_incoming_nonTree_relations
              S F hsupport hsimple k hsector hembedded T
                e f hef v hvf dFirst dSecond
                hdFirstFst hdSecondFst hdFirst hdSecond
                hFirstRight hSecondRight hqLeft hkey hballModel).2.2
            (by simpa [qKey, key, ff] using hsecondQ)
        have hnot :
            ¬(CurveSide S F hsupport hsimple T e sample ↔ middle) := by
          have hout :
              CurveSide S F hsupport hsimple T e sample ↔ ¬middle := by
            simpa [sample, middle, ff] using
              hrel.trans (hgap.2.trans hopposite)
          tauto
        exact
          iff_of_false hnot
            (fun h => (not_lt_of_ge hsecondQ.le) h.2)

end Submission.SectorNonTreeClassification
