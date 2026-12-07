import Submission.SectorCycleVertex
import Submission.SectorDartSides
import Submission.SectorEdgePropagation

namespace Submission.SectorEdgeGap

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
/-- The two local gaps determined by two outgoing cycle edges have the
same labels at either end of each gap. -/
theorem commonLeft_gap_relations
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
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edSecond v)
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
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  obtain ⟨D, _, _, _, _, _⟩ :=
    Submission.SectorCycleVertex.commonLeftEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        edFirst edSecond hFirstLeft hSecondLeft hkey
        (k.sweepCoord (v.1 : Plane) + 1) (by linarith)
        ε hε hlocalBall
  have hrelations :
      (CurveSide S F hsupport hsimple T e AFirst.lower ↔
          CurveSide S F hsupport hsimple T e D.samples.between) ∧
        (CurveSide S F hsupport hsimple T e ASecond.upper ↔
          CurveSide S F hsupport hsimple T e D.samples.between) ∧
        (CurveSide S F hsupport hsimple T e ASecond.lower ↔
          CurveSide S F hsupport hsimple T e D.samples.below) ∧
        (CurveSide S F hsupport hsimple T e AFirst.upper ↔
          CurveSide S F hsupport hsimple T e D.samples.above) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edFirst
            AFirst.chartWidth_pos D.samples.width_pos
            AFirst.local_model D.samples.upper_model
            AFirst.lower_sweep_mem
            (by
              rw [D.samples.between_sweep]
              exact D.first_sweep_mem)
            (Or.inr ⟨AFirst.lower_mem,
              D.samples.between_upper_mem⟩)
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edSecond
            ASecond.chartWidth_pos D.samples.width_pos
            ASecond.local_model D.samples.lower_model
            ASecond.upper_sweep_mem
            (by
              rw [D.samples.between_sweep]
              exact D.second_sweep_mem)
            (Or.inl ⟨ASecond.upper_mem,
              D.samples.between_lower_mem⟩)
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edSecond
            ASecond.chartWidth_pos D.samples.width_pos
            ASecond.local_model D.samples.lower_model
            ASecond.lower_sweep_mem
            (by
              rw [D.samples.below_sweep]
              exact D.second_sweep_mem)
            (Or.inr ⟨ASecond.lower_mem, D.samples.below_mem⟩)
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edFirst
            AFirst.chartWidth_pos D.samples.width_pos
            AFirst.local_model D.samples.upper_model
            AFirst.upper_sweep_mem
            (by
              rw [D.samples.above_sweep]
              exact D.first_sweep_mem)
            (Or.inl ⟨AFirst.upper_mem, D.samples.above_mem⟩)
  constructor
  · simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.edgePrecedingSample,
      hFirstLeft, hSecondLeft] using
        hrelations.1.trans hrelations.2.1.symm
  · simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.edgePrecedingSample,
      hFirstLeft, hSecondLeft] using
        hrelations.2.2.1.trans
          (D.samples.outer_same.trans hrelations.2.2.2.symm)

include hsector hembedded in
/-- The corresponding two-gap relation for two incoming cycle edges. -/
theorem commonRight_gap_relations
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
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edSecond v)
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
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  obtain ⟨D, _, _, _, _, _⟩ :=
    Submission.SectorCycleVertex.commonRightEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        edFirst edSecond hvFirst hvSecond hFirstRight hSecondRight hkey
        (k.sweepCoord (v.1 : Plane) - 1) (by linarith)
        ε hε hlocalBall
  have hrelations :
      (CurveSide S F hsupport hsimple T e AFirst.upper ↔
          CurveSide S F hsupport hsimple T e D.samples.between) ∧
        (CurveSide S F hsupport hsimple T e ASecond.lower ↔
          CurveSide S F hsupport hsimple T e D.samples.between) ∧
        (CurveSide S F hsupport hsimple T e ASecond.upper ↔
          CurveSide S F hsupport hsimple T e D.samples.above) ∧
        (CurveSide S F hsupport hsimple T e AFirst.lower ↔
          CurveSide S F hsupport hsimple T e D.samples.below) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edFirst
            AFirst.chartWidth_pos D.samples.width_pos
            AFirst.local_model D.samples.lower_model
            AFirst.upper_sweep_mem
            (by
              rw [D.samples.between_sweep]
              exact D.first_sweep_mem)
            (Or.inl ⟨AFirst.upper_mem,
              D.samples.between_lower_mem⟩)
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edSecond
            ASecond.chartWidth_pos D.samples.width_pos
            ASecond.local_model D.samples.upper_model
            ASecond.lower_sweep_mem
            (by
              rw [D.samples.between_sweep]
              exact D.second_sweep_mem)
            (Or.inr ⟨ASecond.lower_mem,
              D.samples.between_upper_mem⟩)
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edSecond
            ASecond.chartWidth_pos D.samples.width_pos
            ASecond.local_model D.samples.upper_model
            ASecond.upper_sweep_mem
            (by
              rw [D.samples.above_sweep]
              exact D.second_sweep_mem)
            (Or.inl ⟨ASecond.upper_mem, D.samples.above_mem⟩)
    · exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edFirst
            AFirst.chartWidth_pos D.samples.width_pos
            AFirst.local_model D.samples.lower_model
            AFirst.lower_sweep_mem
            (by
              rw [D.samples.below_sweep]
              exact D.first_sweep_mem)
            (Or.inr ⟨AFirst.lower_mem, D.samples.below_mem⟩)
  constructor
  · simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.edgePrecedingSample,
      hFirstRight, hSecondRight] using
        hrelations.1.trans hrelations.2.1.symm
  · simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.edgePrecedingSample,
      hFirstRight, hSecondRight] using
      hrelations.2.2.1.trans
          (D.samples.outer_same.symm.trans hrelations.2.2.2.symm)

include hsector hembedded in
/-- The two local gaps determined by oppositely directed cycle edges have
the same labels at either end of each gap. -/
theorem oppositeDirection_gap_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (edLeft edRight :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (ALeft :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edLeft)
    (ARight :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edRight)
    (hvLeft : v ∈ edLeft.1.toFinset)
    (hvRight : v ∈ edRight.1.toFinset)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight v)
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
                      S F hsupport hsimple edLeft) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edRight))) :
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edLeft v ALeft) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edRight v ARight)) ∧
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edRight v ARight) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edLeft v ALeft)) := by
  let D :=
    Classical.choice <|
      Submission.SectorCycleVertex.joinedEdgeSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
          edLeft edRight hvLeft hvRight
          hLeftDir hRightDir hballModel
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
  have hvLeftPoint :
      (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edLeft v hvLeft hLeftDir
  have hvRightPoint :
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
      simpa [g, gLeft, gRight, u₀, a, b, r] using hxJoined)
    simpa [g, gLeft, gRight, u₀, a, b, r,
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
      simpa [g, gLeft, gRight, u₀, a, b, r] using hxJoined)
    simpa [g, gLeft, gRight, u₀, a, b, r,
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
    · simpa [u₀, hvLeftPoint] using huLeft.2
  have huRightArc :
      uRight ∈
        Set.Ioo (k.sweepCoord b.1.2.1)
          (k.sweepCoord b.1.2.2) := by
    constructor
    · simpa [u₀, hvRightPoint] using huRight.1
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
          (by simpa [g, gLeft, gRight, u₀, a, b, r] using D.model)
          D.width_pos
  have hLowerOff :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo D.leftBound D.rightBound)
            (Set.Ioo (-D.width) 0) ⊆
        (Set.range r)ᶜ := by
    exact
      Submission.SectorLocalSides.lowerBand_subset_compl
        k g r
          (by simpa [g, gLeft, gRight, u₀, a, b, r] using D.model)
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
              simpa [g, gLeft, gRight, u₀, a, b]
                using D.joined_continuous)
            isPreconnected_Ioo isPreconnected_Ioo)
        hUpperOff
        (by simpa [g, gLeft, gRight, u₀, a, b] using D.upper_mem)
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
              simpa [g, gLeft, gRight, u₀, a, b]
                using D.joined_continuous)
            isPreconnected_Ioo isPreconnected_Ioo)
        hLowerOff
        (by simpa [g, gLeft, gRight, u₀, a, b] using D.lower_mem)
        hx
  have hLeftUpper :
      CurveSide S F hsupport hsimple T e ALeft.upper ↔
        CurveSide S F hsupport hsimple T e xLeftUpper := by
    exact
      Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
          S F hsupport hsimple k hsector hembedded T e edLeft
          ALeft.chartWidth_pos D.width_pos
          ALeft.local_model hlocalLeft
          ALeft.upper_sweep_mem
          (by simpa [xLeftUpper, a] using huLeftArc)
          (Or.inl ⟨ALeft.upper_mem, hxLeftUpper⟩)
  have hLeftLower :
      CurveSide S F hsupport hsimple T e ALeft.lower ↔
        CurveSide S F hsupport hsimple T e xLeftLower := by
    exact
      Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
          S F hsupport hsimple k hsector hembedded T e edLeft
          ALeft.chartWidth_pos D.width_pos
          ALeft.local_model hlocalLeft
          ALeft.lower_sweep_mem
          (by simpa [xLeftLower, a] using huLeftArc)
          (Or.inr ⟨ALeft.lower_mem, hxLeftLower⟩)
  have hRightUpper :
      CurveSide S F hsupport hsimple T e ARight.upper ↔
        CurveSide S F hsupport hsimple T e xRightUpper := by
    exact
      Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
          S F hsupport hsimple k hsector hembedded T e edRight
          ARight.chartWidth_pos D.width_pos
          ARight.local_model hlocalRight
          ARight.upper_sweep_mem
          (by simpa [xRightUpper, b] using huRightArc)
          (Or.inl ⟨ARight.upper_mem, hxRightUpper⟩)
  have hRightLower :
      CurveSide S F hsupport hsimple T e ARight.lower ↔
        CurveSide S F hsupport hsimple T e xRightLower := by
    exact
      Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
          S F hsupport hsimple k hsector hembedded T e edRight
          ARight.chartWidth_pos D.width_pos
          ARight.local_model hlocalRight
          ARight.lower_sweep_mem
          (by simpa [xRightLower, b] using huRightArc)
          (Or.inr ⟨ARight.lower_mem, hxRightLower⟩)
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
  · simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.edgePrecedingSample,
      hLeftDir, hRightDir] using hUpper
  · simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.edgePrecedingSample,
      hLeftDir, hRightDir] using hLower

end Submission.SectorEdgeGap
