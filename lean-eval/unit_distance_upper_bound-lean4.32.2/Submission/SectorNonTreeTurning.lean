import Submission.SectorNonTreeOpposite
import Submission.SectorOuterBranch

namespace Submission.SectorNonTreeTurning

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

private lemma nonTreeEdge_ne_dartRestrictedEdge
    (f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) :
    Submission.SectorCorners.nonTreeEdge S F hsupport T f ≠
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d := by
  intro hEq
  have hEdge : f.1 = d.edge :=
    congrArg Subtype.val hEq
  exact (Finset.mem_sdiff.1 f.2).2 <| by
    rw [hEdge]
    exact SimpleGraph.mem_edgeFinset.2 d.edge_mem

include hsector hembedded in
private lemma oneThird_transport
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f) :
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    ∀ u,
      let c :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ff
      u ∈
          Set.Ioo
            (k.sweepCoord c.1.2.1)
            (k.sweepCoord c.1.2.2) →
        (CurveSide S F hsupport hsimple T e
              (Submission.RestrictedDrawing.restrictedEdgePath
                S F hsupport hsimple ff
                  Submission.DrawingPaths.oneThird) ↔
          CurveSide S F hsupport hsimple T e
            (k.pointOfCoords u (k.circleGraph c.1.1 u))) := by
  dsimp only
  intro u hu
  simpa [CurveSide] using
    Submission.SectorNonTreeTransport.oneThird_iff_graphPoint
      S F hsupport hsimple k hsector hembedded T
        e f hef u hu

/-- Three-region classification of an outgoing non-tree germ at a
common-left turning vertex. -/
theorem commonLeft_outgoing_nonTree_relations
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S)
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
    (hLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge
            S F hsupport T f) v)
    (hFirstSecond :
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
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    let sample :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple ff Submission.DrawingPaths.oneThird
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v →
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond))) := by
  dsimp only
  simpa [Submission.SectorRotation.dartGermKey,
      Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.precedingSample,
      Submission.SectorDartSides.followingSample,
      hdFirstFst, hdSecondFst] using
    Submission.SectorTurningBranch.commonLeft_outgoing_edge_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond
        (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
              Submission.DrawingPaths.oneThird)
        hdFirstFst hdSecondFst hdFirst hdSecond
        (nonTreeEdge_ne_dartRestrictedEdge S F hsupport T f dFirst)
        (nonTreeEdge_ne_dartRestrictedEdge S F hsupport T f dSecond)
        hFirstLeft hSecondLeft hLeft
        (oneThird_transport
          S F hsupport hsimple k hsector hembedded T e f hef)
        hFirstSecond hballModel

/-- Three-region classification of an incoming non-tree germ at a
common-right turning vertex. -/
theorem commonRight_incoming_nonTree_relations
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
    (hRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge
            S F hsupport T f) v)
    (hFirstSecond :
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
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    let sample :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple ff Submission.DrawingPaths.oneThird
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v →
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ff v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond))) := by
  dsimp only
  simpa [Submission.SectorRotation.dartGermKey,
      Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.precedingSample,
      Submission.SectorDartSides.followingSample,
      hdFirstFst, hdSecondFst] using
    Submission.SectorTurningBranch.commonRight_incoming_edge_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond
        (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
              Submission.DrawingPaths.oneThird)
        hdFirstFst hdSecondFst hdFirst hdSecond
        (by
          simpa [Submission.SectorCorners.nonTreeEdge] using hvf)
        (nonTreeEdge_ne_dartRestrictedEdge S F hsupport T f dFirst)
        (nonTreeEdge_ne_dartRestrictedEdge S F hsupport T f dSecond)
        hFirstRight hSecondRight hRight
        (oneThird_transport
          S F hsupport hsimple k hsector hembedded T e f hef)
        hFirstSecond hballModel

/-- An incoming non-tree germ lies in the outer gap at a common-left
turning vertex. -/
theorem commonLeft_incoming_nonTree_outer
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
    (hRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge
            S F hsupport T f) v)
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
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    CurveSide S F hsupport hsimple T e
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ff Submission.DrawingPaths.oneThird) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) := by
  dsimp only
  apply
    Submission.SectorOuterBranch.commonLeft_incoming_edge_outer
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond
        (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
              Submission.DrawingPaths.oneThird)
        hdFirstFst hdSecondFst hdFirst hdSecond
        (by
          simpa [Submission.SectorCorners.nonTreeEdge] using hvf)
        hFirstLeft hSecondLeft hRight
        (oneThird_transport
          S F hsupport hsimple k hsector hembedded T e f hef)
        hkey hballModel

/-- An outgoing non-tree germ lies in the outer gap at a common-right
turning vertex. -/
theorem commonRight_outgoing_nonTree_outer
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S)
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
    (hLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge
            S F hsupport T f) v)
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
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    CurveSide S F hsupport hsimple T e
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ff Submission.DrawingPaths.oneThird) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) := by
  dsimp only
  apply
    Submission.SectorOuterBranch.commonRight_outgoing_edge_outer
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond
        (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge S F hsupport T f)
              Submission.DrawingPaths.oneThird)
        hdFirstFst hdSecondFst hdFirst hdSecond
        hFirstRight hSecondRight hLeft
        (oneThird_transport
          S F hsupport hsimple k hsector hembedded T e f hef)
        hkey hballModel

end Submission.SectorNonTreeTurning
