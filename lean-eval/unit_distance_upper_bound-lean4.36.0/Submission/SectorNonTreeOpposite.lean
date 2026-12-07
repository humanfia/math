import Submission.SectorNonTreeTransport
import Submission.SectorOppositeBranch

namespace Submission.SectorNonTreeOpposite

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

/-- With one incoming and one outgoing walk branch, an incoming non-tree
germ has the same two key-controlled side relations as an incoming hanging
forest branch. -/
theorem incoming_nonTree_relations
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
    (_hdRight :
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
    (hDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge
            S F hsupport T f) v)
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
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge
              S F hsupport T f) v <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dLeft →
      (CurveSide S F hsupport hsimple T e
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T f)
              Submission.DrawingPaths.oneThird) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dLeft hdLeft))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dLeft <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge
              S F hsupport T f) v →
      (CurveSide S F hsupport hsimple T e
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T f)
              Submission.DrawingPaths.oneThird) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dLeft hdLeft))) := by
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
  let ff :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T f
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ff
  let u₀ := k.sweepCoord (v.1 : Plane)
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
  have hvLeftMem : v ∈ edLeft.1.toFinset := by
    simp [edLeft, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdLeftFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hvMem : v ∈ ff.1.toFinset := by
    simpa [ff, Submission.SectorCorners.nonTreeEdge] using hvf
  have hvA : (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edLeft v hvLeftMem hLeftDir
  have hvC : (v.1 : Plane) = c.1.2.2 := by
    simpa [c] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple ff v hvMem hDir
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edLeft
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ff
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ff
  have haDist : dist (v.1 : Plane) a.1.1 = 1 := by
    rw [hvA]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P a.2)).2.2
  have hcDist : dist (v.1 : Plane) c.1.1 = 1 := by
    rw [hvC]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P c.2)).2.2
  have haValue :
      k.circleGraph a.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord haDist
        (by simpa [hvA] using haSector.2)
  have hcValue :
      k.circleGraph c.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hcDist
        (by simpa [hvC] using hcSector.2)
  obtain ⟨u, huChart, huThird, huSmall⟩ :=
    Submission.SectorOppositeBranch.exists_close_graph_point_left
      (k.continuous_circleGraph a.1.1)
      (k.continuous_circleGraph c.1.1)
      D.left_lt_vertex
      (by simpa [u₀, hvC] using hcSweep)
      D.width_pos (hcValue.trans haValue.symm)
  have huLeftArc :
      u ∈
        Set.Ioo
          (k.sweepCoord a.1.2.1)
          (k.sweepCoord a.1.2.2) := by
    exact
      ⟨D.left_endpoint_lt_bound.trans huChart.1,
        by simpa [u₀, hvA] using huChart.2⟩
  have huThirdArc :
      u ∈
        Set.Ioo
          (k.sweepCoord c.1.2.1)
          (k.sweepCoord c.1.2.2) := by
    exact
      ⟨huThird.1, by simpa [u₀, hvC] using huThird.2⟩
  have hlocalLeft :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo D.leftBound u₀)
            (Set.Ioo (-D.width) D.width),
        (x ∈ Set.range r ↔
          k.crossCoord x =
            k.circleGraph a.1.1 (k.sweepCoord x)) := by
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
      simpa [g, u₀, a, b, edLeft, edRight, r] using hxJoined)
    simpa [g, u₀, a, b, edLeft, edRight, r,
      Submission.SectorJoinedGraph.joinAt, hx.1.2.le] using hm
  let x : Plane :=
    k.pointOfCoords u (k.circleGraph c.1.1 u)
  have hBranchPoint :
      CurveSide S F hsupport hsimple T e
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ff
              Submission.DrawingPaths.oneThird) ↔
        CurveSide S F hsupport hsimple T e x := by
    simpa [CurveSide, x, c, ff, r] using
      Submission.SectorNonTreeTransport.oneThird_iff_graphPoint
        S F hsupport hsimple k hsector hembedded T
          e f hef u (by simpa [c, ff] using huThirdArc)
  have hLeftDir' :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft dLeft.fst := by
    simpa [edLeft, hdLeftFst] using hLeftDir
  let A :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dLeft hdLeft
  have hEdLeft : ff ≠ edLeft := by
    intro hEq
    have hEdge : f.1 = dLeft.edge :=
      congrArg Subtype.val hEq
    exact (Finset.mem_sdiff.1 f.2).2 <| by
      rw [hEdge]
      exact SimpleGraph.mem_edgeFinset.2 dLeft.edge_mem
  have huOverlap :
      u ∈ Submission.SectorSweep.OpenSweepOverlap c.1 a.1 k := by
    exact
      ⟨max_lt huThirdArc.1 huLeftArc.1,
        lt_min huThirdArc.2 huLeftArc.2⟩
  constructor
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ff v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edLeft v := by
      simpa [Submission.SectorRotation.dartGermKey,
        ff, edLeft, hdLeftFst] using hKey
    have hGraph :
        k.circleGraph c.1.1 u <
          k.circleGraph a.1.1 u := by
      simpa [a, c, ff, edLeft] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvMem hvLeftMem hDir hLeftDir
              hEdLeft hEdgeKey u
              (by simpa [a, c, ff, edLeft] using huOverlap)
    have hxLower :
        x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo D.leftBound u₀)
            (Set.Ioo (-D.width) 0) := by
      constructor
      · simpa [x] using huChart
      · simp only [x, k.sweepCoord_pointOfCoords,
          k.crossCoord_pointOfCoords]
        exact ⟨huSmall.1, sub_neg.mpr hGraph⟩
    have hFixed :
        CurveSide S F hsupport hsimple T e A.lower ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
          S F hsupport hsimple k hsector hembedded T
            e dLeft hdLeft A D.width_pos hlocalLeft
            (by simpa [x, a, edLeft] using huLeftArc)
            hxLower
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.precedingSample,
          hLeftDir', edLeft, A] using hFixed.symm
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edLeft v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ff v := by
      simpa [Submission.SectorRotation.dartGermKey,
        ff, edLeft, hdLeftFst] using hKey
    have hGraph :
        k.circleGraph a.1.1 u <
          k.circleGraph c.1.1 u := by
      simpa [a, c, ff, edLeft] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvLeftMem hvMem hLeftDir hDir
              hEdLeft.symm hEdgeKey u
              (by
                simpa [a, c, ff, edLeft, max_comm, min_comm] using
                  huOverlap)
    have hxUpper :
        x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph a.1.1)
            (Set.Ioo D.leftBound u₀)
            (Set.Ioo 0 D.width) := by
      constructor
      · simpa [x] using huChart
      · simp only [x, k.sweepCoord_pointOfCoords,
          k.crossCoord_pointOfCoords]
        exact ⟨sub_pos.mpr hGraph, huSmall.2⟩
    have hFixed :
        CurveSide S F hsupport hsimple T e A.upper ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
          S F hsupport hsimple k hsector hembedded T
            e dLeft hdLeft A D.width_pos hlocalLeft
            (by simpa [x, a, edLeft] using huLeftArc)
            hxUpper
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.followingSample,
          hLeftDir', edLeft, A] using hFixed.symm

/-- Outgoing-germ analogue of `incoming_nonTree_relations`. -/
theorem outgoing_nonTree_relations
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (v : ↥S) (_hvf : v ∈ f.1.toFinset)
    (dLeft dRight : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (_hdLeft :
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
    (hDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.SectorCorners.nonTreeEdge
            S F hsupport T f) v)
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
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge
              S F hsupport T f) v <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dRight →
      (CurveSide S F hsupport hsimple T e
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T f)
              Submission.DrawingPaths.oneThird) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dRight hdRight))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dRight <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple
            (Submission.SectorCorners.nonTreeEdge
              S F hsupport T f) v →
      (CurveSide S F hsupport hsimple T e
            (Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple
                (Submission.SectorCorners.nonTreeEdge
                  S F hsupport T f)
              Submission.DrawingPaths.oneThird) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dRight hdRight))) := by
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
  let ff :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T f
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ff
  let u₀ := k.sweepCoord (v.1 : Plane)
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
  have hvRight : (v.1 : Plane) = b.1.2.1 := by
    simpa [b, Submission.SectorRotation.IsLeft] using hRightDir
  have hvC : (v.1 : Plane) = c.1.2.1 := by
    simpa [c, Submission.SectorRotation.IsLeft] using hDir
  have hbSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edRight
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ff
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ff
  have hbDist : dist (v.1 : Plane) b.1.1 = 1 := by
    rw [hvRight]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P b.2)).2.2
  have hcDist : dist (v.1 : Plane) c.1.1 = 1 := by
    rw [hvC]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P c.2)).2.2
  have hbValue :
      k.circleGraph b.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hbDist
        (by simpa [hvRight] using hbSector.1)
  have hcValue :
      k.circleGraph c.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hcDist
        (by simpa [hvC] using hcSector.1)
  obtain ⟨u, huChart, huThird, huSmall⟩ :=
    Submission.SectorOppositeBranch.exists_close_graph_point_right
      (k.continuous_circleGraph b.1.1)
      (k.continuous_circleGraph c.1.1)
      D.vertex_lt_right
      (by simpa [u₀, hvC] using hcSweep)
      D.width_pos (hcValue.trans hbValue.symm)
  have huRightArc :
      u ∈
        Set.Ioo
          (k.sweepCoord b.1.2.1)
          (k.sweepCoord b.1.2.2) := by
    exact
      ⟨by simpa [u₀, hvRight] using huChart.1,
        huChart.2.trans D.bound_lt_right_endpoint⟩
  have huThirdArc :
      u ∈
        Set.Ioo
          (k.sweepCoord c.1.2.1)
          (k.sweepCoord c.1.2.2) := by
    exact
      ⟨by simpa [u₀, hvC] using huThird.1, huThird.2⟩
  have hlocalRight :
      ∀ x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph b.1.1)
            (Set.Ioo u₀ D.rightBound)
            (Set.Ioo (-D.width) D.width),
        (x ∈ Set.range r ↔
          k.crossCoord x =
            k.circleGraph b.1.1 (k.sweepCoord x)) := by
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
      simpa [g, u₀, a, b, edLeft, edRight, r] using hxJoined)
    simpa [g, u₀, a, b, edLeft, edRight, r,
      Submission.SectorJoinedGraph.joinAt, not_le_of_gt hx.1.1] using hm
  let x : Plane :=
    k.pointOfCoords u (k.circleGraph c.1.1 u)
  have hBranchPoint :
      CurveSide S F hsupport hsimple T e
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ff
              Submission.DrawingPaths.oneThird) ↔
        CurveSide S F hsupport hsimple T e x := by
    simpa [CurveSide, x, c, ff, r] using
      Submission.SectorNonTreeTransport.oneThird_iff_graphPoint
        S F hsupport hsimple k hsector hembedded T
          e f hef u (by simpa [c, ff] using huThirdArc)
  have hRightDir' :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight dRight.fst := by
    simpa [edRight, hdRightFst] using hRightDir
  let A :=
    Submission.SectorDartSides.walkEdgeSideSamples
      S F hsupport hsimple k hsector hembedded T
        e dRight hdRight
  have hEdRight : ff ≠ edRight := by
    intro hEq
    have hEdge : f.1 = dRight.edge :=
      congrArg Subtype.val hEq
    exact (Finset.mem_sdiff.1 f.2).2 <| by
      rw [hEdge]
      exact SimpleGraph.mem_edgeFinset.2 dRight.edge_mem
  have huOverlap :
      u ∈ Submission.SectorSweep.OpenSweepOverlap c.1 b.1 k := by
    exact
      ⟨max_lt huThirdArc.1 huRightArc.1,
        lt_min huThirdArc.2 huRightArc.2⟩
  constructor
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ff v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edRight v := by
      simpa [Submission.SectorRotation.dartGermKey,
        ff, edRight, hdRightFst] using hKey
    have hGraph :
        k.circleGraph b.1.1 u <
          k.circleGraph c.1.1 u := by
      simpa [b, c, ff, edRight] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hDir hRightDir hEdRight hEdgeKey u
              (by simpa [b, c, ff, edRight] using huOverlap)
    have hxUpper :
        x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph b.1.1)
            (Set.Ioo u₀ D.rightBound)
            (Set.Ioo 0 D.width) := by
      constructor
      · simpa [x] using huChart
      · simp only [x, k.sweepCoord_pointOfCoords,
          k.crossCoord_pointOfCoords]
        exact ⟨sub_pos.mpr hGraph, huSmall.2⟩
    have hFixed :
        CurveSide S F hsupport hsimple T e A.upper ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
          S F hsupport hsimple k hsector hembedded T
            e dRight hdRight A D.width_pos hlocalRight
            (by simpa [x, b, edRight] using huRightArc)
            hxUpper
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.precedingSample,
          hRightDir', edRight, A] using hFixed.symm
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edRight v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ff v := by
      simpa [Submission.SectorRotation.dartGermKey,
        ff, edRight, hdRightFst] using hKey
    have hGraph :
        k.circleGraph c.1.1 u <
          k.circleGraph b.1.1 u := by
      simpa [b, c, ff, edRight] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hRightDir hDir hEdRight.symm hEdgeKey u
              (by
                simpa [b, c, ff, edRight, max_comm, min_comm] using
                  huOverlap)
    have hxLower :
        x ∈
          Submission.SectorLocalSides.graphBand
            k (k.circleGraph b.1.1)
            (Set.Ioo u₀ D.rightBound)
            (Set.Ioo (-D.width) 0) := by
      constructor
      · simpa [x] using huChart
      · simp only [x, k.sweepCoord_pointOfCoords,
          k.crossCoord_pointOfCoords]
        exact ⟨huSmall.1, sub_neg.mpr hGraph⟩
    have hFixed :
        CurveSide S F hsupport hsimple T e A.lower ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
          S F hsupport hsimple k hsector hembedded T
            e dRight hdRight A D.width_pos hlocalRight
            (by simpa [x, b, edRight] using huRightArc)
            hxLower
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.followingSample,
          hRightDir', edRight, A] using hFixed.symm

end Submission.SectorNonTreeOpposite
