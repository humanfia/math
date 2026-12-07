import Submission.SectorCycleVertex
import Submission.SectorDartSides

namespace Submission.SectorVertexTransport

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

/-- The four canonical gap representatives supplied by an outgoing
two-branch chart agree with the fixed transverse samples on the two walk
edges. -/
theorem commonLeft_sample_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (dFirst dSecond : T.graph.Dart)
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
            S F hsupport T dFirst) dFirst.fst)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) dSecond.fst)
    (D :
      Submission.SectorCycleVertex.CommonLeftSamples
        S F hsupport hsimple k T e dFirst dSecond) :
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.between) ∧
      (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.between) ∧
      (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.below) ∧
      (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.above) := by
  let AFirst :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  let ASecond :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dSecond hdSecond
  have hFirstFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.between_sweep]
            exact D.first_sweep_mem)
          D.samples.between_upper_mem
    simpa [Submission.SectorDartSides.followingSample,
      hFirstLeft, AFirst] using h
  have hSecondPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.between_sweep]
            exact D.second_sweep_mem)
          D.samples.between_lower_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hSecondLeft, ASecond] using h
  have hSecondFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.below := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.below_sweep]
            exact D.second_sweep_mem)
          D.samples.below_mem
    simpa [Submission.SectorDartSides.followingSample,
      hSecondLeft, ASecond] using h
  have hFirstPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.above := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.above_sweep]
            exact D.first_sweep_mem)
          D.samples.above_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hFirstLeft, AFirst] using h
  exact
    ⟨hFirstFollowing, hSecondPreceding,
      hSecondFollowing, hFirstPreceding⟩

/-- At two outgoing walk branches, the two graph-band constructions identify
both tangent-order gaps: the middle gap and the outer wraparound gap. -/
theorem commonLeft_gap_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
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
    (CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dFirst hdFirst) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.precedingSample
          S F hsupport hsimple k hsector hembedded T
            e dSecond hdSecond)) ∧
    (CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dSecond hdSecond) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.precedingSample
          S F hsupport hsimple k hsector hembedded T
            e dFirst hdFirst)) := by
  let D :=
    Classical.choice <|
      Submission.SectorCycleVertex.commonLeftSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
          dFirst dSecond hdFirstFst hdSecondFst
          hFirstLeft hSecondLeft hkey hballModel
  let AFirst :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  let ASecond :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dSecond hdSecond
  have hFirstLeft' :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) dFirst.fst := by
    simpa [hdFirstFst] using hFirstLeft
  have hSecondLeft' :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) dSecond.fst := by
    simpa [hdSecondFst] using hSecondLeft
  have hFirstFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.between_sweep]
            exact D.first_sweep_mem)
          D.samples.between_upper_mem
    simpa [Submission.SectorDartSides.followingSample,
      hFirstLeft', AFirst] using h
  have hSecondPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.between_sweep]
            exact D.second_sweep_mem)
          D.samples.between_lower_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hSecondLeft', ASecond] using h
  have hSecondFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.below := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.below_sweep]
            exact D.second_sweep_mem)
          D.samples.below_mem
    simpa [Submission.SectorDartSides.followingSample,
      hSecondLeft', ASecond] using h
  have hFirstPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.above := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.above_sweep]
            exact D.first_sweep_mem)
          D.samples.above_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hFirstLeft', AFirst] using h
  constructor
  · exact hFirstFollowing.trans hSecondPreceding.symm
  · exact
      hSecondFollowing.trans
        (D.samples.outer_same.trans hFirstPreceding.symm)

/-- The incoming chart analogue of `commonLeft_sample_relations`. -/
theorem commonRight_sample_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (dFirst dSecond : T.graph.Dart)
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
            S F hsupport T dFirst) dFirst.fst)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) dSecond.fst)
    (D :
      Submission.SectorCycleVertex.CommonRightSamples
        S F hsupport hsimple k T e dFirst dSecond) :
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.between) ∧
      (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.between) ∧
      (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.above) ∧
      (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.below) := by
  let AFirst :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  let ASecond :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dSecond hdSecond
  have hFirstFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.between_sweep]
            exact D.first_sweep_mem)
          D.samples.between_lower_mem
    simpa [Submission.SectorDartSides.followingSample,
      hFirstRight, AFirst] using h
  have hSecondPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.between_sweep]
            exact D.second_sweep_mem)
          D.samples.between_upper_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hSecondRight, ASecond] using h
  have hSecondFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.above := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.above_sweep]
            exact D.second_sweep_mem)
          D.samples.above_mem
    simpa [Submission.SectorDartSides.followingSample,
      hSecondRight, ASecond] using h
  have hFirstPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.below := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.below_sweep]
            exact D.first_sweep_mem)
          D.samples.below_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hFirstRight, AFirst] using h
  exact
    ⟨hFirstFollowing, hSecondPreceding,
      hSecondFollowing, hFirstPreceding⟩

/-- The incoming analogue of `commonLeft_gap_relations`. -/
theorem commonRight_gap_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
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
    (CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dFirst hdFirst) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.precedingSample
          S F hsupport hsimple k hsector hembedded T
            e dSecond hdSecond)) ∧
    (CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dSecond hdSecond) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.precedingSample
          S F hsupport hsimple k hsector hembedded T
            e dFirst hdFirst)) := by
  let D :=
    Classical.choice <|
      Submission.SectorCycleVertex.commonRightSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
          dFirst dSecond hdFirstFst hdSecondFst
          hFirstRight hSecondRight hkey hballModel
  let AFirst :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dFirst hdFirst
  let ASecond :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dSecond hdSecond
  have hFirstRight' :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dFirst) dFirst.fst := by
    simpa [hdFirstFst] using hFirstRight
  have hSecondRight' :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T dSecond) dSecond.fst := by
    simpa [hdSecondFst] using hSecondRight
  have hFirstFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.between_sweep]
            exact D.first_sweep_mem)
          D.samples.between_lower_mem
    simpa [Submission.SectorDartSides.followingSample,
      hFirstRight', AFirst] using h
  have hSecondPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.between := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.between_sweep]
            exact D.second_sweep_mem)
          D.samples.between_upper_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hSecondRight', ASecond] using h
  have hSecondFollowing :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) ↔
        CurveSide S F hsupport hsimple T e D.samples.above := by
    have h :=
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dSecond hdSecond ASecond
          D.samples.width_pos D.samples.upper_model
          (by
            rw [D.samples.above_sweep]
            exact D.second_sweep_mem)
          D.samples.above_mem
    simpa [Submission.SectorDartSides.followingSample,
      hSecondRight', ASecond] using h
  have hFirstPreceding :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) ↔
        CurveSide S F hsupport hsimple T e D.samples.below := by
    have h :=
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dFirst hdFirst AFirst
          D.samples.width_pos D.samples.lower_model
          (by
            rw [D.samples.below_sweep]
            exact D.first_sweep_mem)
          D.samples.below_mem
    simpa [Submission.SectorDartSides.precedingSample,
      hFirstRight', AFirst] using h
  constructor
  · exact hFirstFollowing.trans hSecondPreceding.symm
  · exact
      hSecondFollowing.trans
        (D.samples.outer_same.symm.trans hFirstPreceding.symm)

/-- For one incoming and one outgoing walk branch, the joined graph chart
identifies the upper and lower tangent-order gaps on the two sides of the
vertex. -/
theorem oppositeDirection_gap_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight : T.graph.Dart)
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
    (CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dLeft hdLeft) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.precedingSample
          S F hsupport hsimple k hsector hembedded T
            e dRight hdRight)) ∧
    (CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.followingSample
          S F hsupport hsimple k hsector hembedded T
            e dRight hdRight) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.precedingSample
          S F hsupport hsimple k hsector hembedded T
            e dLeft hdLeft)) := by
  let D :=
    Classical.choice <|
      Submission.SectorCycleVertex.joinedSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
          dLeft dRight hdLeftFst hdRightFst
          hLeftDir hRightDir hballModel
  let edLeft :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dLeft
  let edRight :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dRight
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let u₀ := k.sweepCoord (v.1 : Plane)
  let gLeft := k.circleGraph a.1.1
  let gRight := k.circleGraph b.1.1
  let g :=
    Submission.SectorJoinedGraph.joinAt u₀ gLeft gRight
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hLeftDir' :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft dLeft.fst := by
    simpa [edLeft, hdLeftFst] using hLeftDir
  have hRightDir' :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight dRight.fst := by
    simpa [edRight, hdRightFst] using hRightDir
  have hvLeftMem : v ∈ edLeft.1.toFinset := by
    simp [edLeft, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdLeftFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hvLeft :
      (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edLeft v hvLeftMem hLeftDir
  have hvRight :
      (v.1 : Plane) = b.1.2.1 := by
    simpa [b, Submission.SectorRotation.IsLeft] using hRightDir
  have hlocalLeft :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gLeft (Set.Ioo D.leftBound u₀)
              (Set.Ioo (-D.width) D.width),
        (x ∈ Set.range r ↔
          k.crossCoord x = gLeft (k.sweepCoord x)) := by
    intro x hx
    have hxJoined :
        x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo D.leftBound D.rightBound)
              (Set.Ioo (-D.width) D.width) := by
      constructor
      · exact ⟨hx.1.1, hx.1.2.trans D.vertex_lt_right⟩
      · simpa [g, Submission.SectorJoinedGraph.joinAt,
          hx.1.2.le] using hx.2
    have hm := D.model x (by
      simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight, r]
        using hxJoined)
    simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight, r,
      Submission.SectorJoinedGraph.joinAt, hx.1.2.le] using hm
  have hlocalRight :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k gRight (Set.Ioo u₀ D.rightBound)
              (Set.Ioo (-D.width) D.width),
        (x ∈ Set.range r ↔
          k.crossCoord x = gRight (k.sweepCoord x)) := by
    intro x hx
    have hxJoined :
        x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo D.leftBound D.rightBound)
              (Set.Ioo (-D.width) D.width) := by
      constructor
      · exact ⟨D.left_lt_vertex.trans hx.1.1, hx.1.2⟩
      · simpa [g, Submission.SectorJoinedGraph.joinAt,
          not_le_of_gt hx.1.1] using hx.2
    have hm := D.model x (by
      simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight, r]
        using hxJoined)
    simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight, r,
      Submission.SectorJoinedGraph.joinAt,
      not_le_of_gt hx.1.1] using hm
  let uLeft := (D.leftBound + u₀) / 2
  let uRight := (u₀ + D.rightBound) / 2
  have huLeft : uLeft ∈ Set.Ioo D.leftBound u₀ := by
    dsimp [uLeft]
    constructor <;> linarith [D.left_lt_vertex]
  have huRight : uRight ∈ Set.Ioo u₀ D.rightBound := by
    dsimp [uRight]
    constructor <;> linarith [D.vertex_lt_right]
  have huLeftArc :
      uLeft ∈
        Set.Ioo (k.sweepCoord a.1.2.1)
          (k.sweepCoord a.1.2.2) := by
    constructor
    · exact D.left_endpoint_lt_bound.trans huLeft.1
    · simpa [u₀, hvLeft] using huLeft.2
  have huRightArc :
      uRight ∈
        Set.Ioo (k.sweepCoord b.1.2.1)
          (k.sweepCoord b.1.2.2) := by
    constructor
    · simpa [u₀, hvRight] using huRight.1
    · exact huRight.2.trans D.bound_lt_right_endpoint
  let xLeftUpper : Plane :=
    k.pointOfCoords uLeft (gLeft uLeft + D.width / 2)
  let xLeftLower : Plane :=
    k.pointOfCoords uLeft (gLeft uLeft - D.width / 2)
  let xRightUpper : Plane :=
    k.pointOfCoords uRight (gRight uRight + D.width / 2)
  let xRightLower : Plane :=
    k.pointOfCoords uRight (gRight uRight - D.width / 2)
  have hxLeftUpper :
      xLeftUpper ∈
        Submission.SectorLocalSides.graphBand
          k gLeft (Set.Ioo D.leftBound u₀)
            (Set.Ioo 0 D.width) := by
    constructor
    · simpa [xLeftUpper] using huLeft
    · simp only [xLeftUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith [D.width_pos]
  have hxLeftLower :
      xLeftLower ∈
        Submission.SectorLocalSides.graphBand
          k gLeft (Set.Ioo D.leftBound u₀)
            (Set.Ioo (-D.width) 0) := by
    constructor
    · simpa [xLeftLower] using huLeft
    · simp only [xLeftLower, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith [D.width_pos]
  have hxRightUpper :
      xRightUpper ∈
        Submission.SectorLocalSides.graphBand
          k gRight (Set.Ioo u₀ D.rightBound)
            (Set.Ioo 0 D.width) := by
    constructor
    · simpa [xRightUpper] using huRight
    · simp only [xRightUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith [D.width_pos]
  have hxRightLower :
      xRightLower ∈
        Submission.SectorLocalSides.graphBand
          k gRight (Set.Ioo u₀ D.rightBound)
            (Set.Ioo (-D.width) 0) := by
    constructor
    · simpa [xRightLower] using huRight
    · simp only [xRightLower, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      constructor <;> linarith [D.width_pos]
  have hxLeftUpperJoined :
      xLeftUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo 0 D.width) := by
    constructor
    · simpa [xLeftUpper] using
        (show uLeft ∈ Set.Ioo D.leftBound D.rightBound from
          ⟨huLeft.1, huLeft.2.trans D.vertex_lt_right⟩)
    · simpa [xLeftUpper, g,
        Submission.SectorJoinedGraph.joinAt, huLeft.2.le]
        using hxLeftUpper.2
  have hxLeftLowerJoined :
      xLeftLower ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo (-D.width) 0) := by
    constructor
    · simpa [xLeftLower] using
        (show uLeft ∈ Set.Ioo D.leftBound D.rightBound from
          ⟨huLeft.1, huLeft.2.trans D.vertex_lt_right⟩)
    · simpa [xLeftLower, g,
        Submission.SectorJoinedGraph.joinAt, huLeft.2.le]
        using hxLeftLower.2
  have hxRightUpperJoined :
      xRightUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo 0 D.width) := by
    constructor
    · simpa [xRightUpper] using
        (show uRight ∈ Set.Ioo D.leftBound D.rightBound from
          ⟨D.left_lt_vertex.trans huRight.1, huRight.2⟩)
    · simpa [xRightUpper, g,
        Submission.SectorJoinedGraph.joinAt,
        not_le_of_gt huRight.1]
        using hxRightUpper.2
  have hxRightLowerJoined :
      xRightLower ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo (-D.width) 0) := by
    constructor
    · simpa [xRightLower] using
        (show uRight ∈ Set.Ioo D.leftBound D.rightBound from
          ⟨D.left_lt_vertex.trans huRight.1, huRight.2⟩)
    · simpa [xRightLower, g,
        Submission.SectorJoinedGraph.joinAt,
        not_le_of_gt huRight.1]
        using hxRightLower.2
  have hUpperOff :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo 0 D.width) ⊆
        (Set.range r)ᶜ := by
    exact
      Submission.SectorLocalSides.upperBand_subset_compl
        k g r
          (by
            simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight, r]
              using D.model)
          D.width_pos
  have hLowerOff :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo (-D.width) 0) ⊆
        (Set.range r)ᶜ := by
    exact
      Submission.SectorLocalSides.lowerBand_subset_compl
        k g r
          (by
            simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight, r]
              using D.model)
          D.width_pos
  have hJoinedUpper (x : Plane)
      (hx :
        x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo D.leftBound D.rightBound)
              (Set.Ioo 0 D.width)) :
      CurveSide S F hsupport hsimple T e D.upper ↔
        CurveSide S F hsupport hsimple T e x := by
    exact
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_continuous
              S F hsupport hsimple T e)
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_injective
              S F hsupport hsimple T hembedded e)
        (Submission.SectorLocalSides.isPreconnected_graphBand
          k
            (by
              simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight]
                using D.joined_continuous)
            isPreconnected_Ioo isPreconnected_Ioo)
        hUpperOff
        (by
          simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight]
            using D.upper_mem)
        hx
  have hJoinedLower (x : Plane)
      (hx :
        x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo D.leftBound D.rightBound)
              (Set.Ioo (-D.width) 0)) :
      CurveSide S F hsupport hsimple T e D.lower ↔
        CurveSide S F hsupport hsimple T e x := by
    exact
      Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
        r
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_continuous
              S F hsupport hsimple T e)
        (by
          simpa [r] using
            Submission.FundamentalWalk.jordanCurve_injective
              S F hsupport hsimple T hembedded e)
        (Submission.SectorLocalSides.isPreconnected_graphBand
          k
            (by
              simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight]
                using D.joined_continuous)
            isPreconnected_Ioo isPreconnected_Ioo)
        hLowerOff
        (by
          simpa [g, gLeft, gRight, u₀, a, b, edLeft, edRight]
            using D.lower_mem)
        hx
  let ALeft :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e dLeft hdLeft
  let ARight :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T e dRight hdRight
  have hLeftUpper :
      CurveSide S F hsupport hsimple T e ALeft.upper ↔
        CurveSide S F hsupport hsimple T e xLeftUpper := by
    exact
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dLeft hdLeft ALeft D.width_pos
          (by simpa [gLeft, a, edLeft, r] using hlocalLeft)
          (by simpa [xLeftUpper, a, edLeft] using huLeftArc)
          (by simpa [gLeft, a, edLeft] using hxLeftUpper)
  have hLeftLower :
      CurveSide S F hsupport hsimple T e ALeft.lower ↔
        CurveSide S F hsupport hsimple T e xLeftLower := by
    exact
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dLeft hdLeft ALeft D.width_pos
          (by simpa [gLeft, a, edLeft, r] using hlocalLeft)
          (by simpa [xLeftLower, a, edLeft] using huLeftArc)
          (by simpa [gLeft, a, edLeft] using hxLeftLower)
  have hRightUpper :
      CurveSide S F hsupport hsimple T e ARight.upper ↔
        CurveSide S F hsupport hsimple T e xRightUpper := by
    exact
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e dRight hdRight ARight D.width_pos
          (by simpa [gRight, b, edRight, r] using hlocalRight)
          (by simpa [xRightUpper, b, edRight] using huRightArc)
          (by simpa [gRight, b, edRight] using hxRightUpper)
  have hRightLower :
      CurveSide S F hsupport hsimple T e ARight.lower ↔
        CurveSide S F hsupport hsimple T e xRightLower := by
    exact
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e dRight hdRight ARight D.width_pos
          (by simpa [gRight, b, edRight, r] using hlocalRight)
          (by simpa [xRightLower, b, edRight] using huRightArc)
          (by simpa [gRight, b, edRight] using hxRightLower)
  have hUpper :
      CurveSide S F hsupport hsimple T e ALeft.upper ↔
        CurveSide S F hsupport hsimple T e ARight.upper := by
    exact
      hLeftUpper.trans <|
        (hJoinedUpper xLeftUpper hxLeftUpperJoined).symm.trans <|
          (hJoinedUpper xRightUpper hxRightUpperJoined).trans
            hRightUpper.symm
  have hLower :
      CurveSide S F hsupport hsimple T e ARight.lower ↔
        CurveSide S F hsupport hsimple T e ALeft.lower := by
    exact
      hRightLower.trans <|
        (hJoinedLower xRightLower hxRightLowerJoined).symm.trans <|
          (hJoinedLower xLeftLower hxLeftLowerJoined).trans
            hLeftLower.symm
  constructor
  · simpa [Submission.SectorDartSides.followingSample,
      Submission.SectorDartSides.precedingSample,
      hLeftDir', hRightDir', ALeft, ARight, edLeft, edRight] using hUpper
  · simpa [Submission.SectorDartSides.followingSample,
      Submission.SectorDartSides.precedingSample,
      hLeftDir', hRightDir', ALeft, ARight, edLeft, edRight] using hLower

end Submission.SectorVertexTransport
