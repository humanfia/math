import Submission.SectorBranchTransport
import Submission.SectorVertexTransport

namespace Submission.SectorOppositeBranch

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

/-- Two continuous graphs with the same value provide a shared coordinate
arbitrarily close to that value from the left, while their transverse
separation is smaller than any prescribed positive width. -/
lemma exists_close_graph_point_left
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {lG lH u₀ width : ℝ}
    (hlG : lG < u₀) (hlH : lH < u₀)
    (hwidth : 0 < width) (hvalue : h u₀ = g u₀) :
    ∃ u : ℝ,
      u ∈ Set.Ioo lG u₀ ∧
      u ∈ Set.Ioo lH u₀ ∧
      h u - g u ∈ Set.Ioo (-width) width := by
  let diff : ℝ → ℝ := fun u => h u - g u
  have hdiff : Continuous diff := hh.sub hg
  have hu₀ :
      u₀ ∈ diff ⁻¹' Set.Ioo (-width) width := by
    change diff u₀ ∈ Set.Ioo (-width) width
    simp [diff, hvalue, hwidth]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1
      (isOpen_Ioo.preimage hdiff) u₀ hu₀
  let lower := max lG (max lH (u₀ - δ))
  have hlower : lower < u₀ := by
    exact max_lt hlG (max_lt hlH (by linarith))
  let u := (lower + u₀) / 2
  have huLower : lower < u := by
    dsimp [u]
    linarith
  have huUpper : u < u₀ := by
    dsimp [u]
    linarith
  have huBall : u ∈ Metric.ball u₀ δ := by
    rw [Real.ball_eq_Ioo]
    have hδLower : u₀ - δ ≤ lower :=
      le_max_of_le_right (le_max_right _ _)
    constructor <;> linarith
  refine
    ⟨u,
      ⟨(le_max_left _ _).trans_lt huLower, huUpper⟩,
      ⟨(le_max_of_le_right (le_max_left _ _)).trans_lt huLower,
        huUpper⟩, ?_⟩
  simpa [diff] using hball huBall

/-- Right-hand version of `exists_close_graph_point_left`. -/
lemma exists_close_graph_point_right
    {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {u₀ rG rH width : ℝ}
    (hrG : u₀ < rG) (hrH : u₀ < rH)
    (hwidth : 0 < width) (hvalue : h u₀ = g u₀) :
    ∃ u : ℝ,
      u ∈ Set.Ioo u₀ rG ∧
      u ∈ Set.Ioo u₀ rH ∧
      h u - g u ∈ Set.Ioo (-width) width := by
  let diff : ℝ → ℝ := fun u => h u - g u
  have hdiff : Continuous diff := hh.sub hg
  have hu₀ :
      u₀ ∈ diff ⁻¹' Set.Ioo (-width) width := by
    change diff u₀ ∈ Set.Ioo (-width) width
    simp [diff, hvalue, hwidth]
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1
      (isOpen_Ioo.preimage hdiff) u₀ hu₀
  let upper := min rG (min rH (u₀ + δ))
  have hupper : u₀ < upper := by
    exact lt_min hrG (lt_min hrH (by linarith))
  let u := (u₀ + upper) / 2
  have huLower : u₀ < u := by
    dsimp [u]
    linarith
  have huUpper : u < upper := by
    dsimp [u]
    linarith
  have huBall : u ∈ Metric.ball u₀ δ := by
    rw [Real.ball_eq_Ioo]
    have hUpperδ : upper ≤ u₀ + δ :=
      (min_le_right _ _).trans (min_le_right _ _)
    constructor <;> linarith
  refine
    ⟨u,
      ⟨huLower, huUpper.trans_le (min_le_left _ _)⟩,
      ⟨huLower,
        huUpper.trans_le
          ((min_le_right _ _).trans (min_le_left _ _))⟩, ?_⟩
  simpa [diff] using hball huBall

include hsector hembedded in
/-- With one incoming and one outgoing cycle branch, an additional
incoming third branch is on the lower outer side before the incoming
cycle germ and on the upper middle side after it. -/
theorem incoming_three_edge_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (edLeft edRight ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (ALeft :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edLeft)
    (hvLeftMem : v ∈ edLeft.1.toFinset)
    (hvRightMem : v ∈ edRight.1.toFinset)
    (hvMem : v ∈ ed.1.toFinset)
    (hEdLeft : ed ≠ edLeft)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight v)
    (hDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple ed v)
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
                      S F hsupport hsimple edLeft) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edRight))) :
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edLeft v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edLeft v ALeft))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edLeft v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edLeft v ALeft))) := by
  let D :=
    Classical.choice <|
      Submission.SectorCycleVertex.joinedEdgeSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
          edLeft edRight hvLeftMem hvRightMem
          hLeftDir hRightDir hballModel
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let u₀ := k.sweepCoord (v.1 : Plane)
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph a.1.1) (k.circleGraph b.1.1)
  have hvA : (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edLeft v hvLeftMem hLeftDir
  have hvC : (v.1 : Plane) = c.1.2.2 := by
    simpa [c] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple ed v hvMem hDir
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edLeft
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ed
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
    exists_close_graph_point_left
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
      simpa [g, u₀, a, b, r] using hxJoined)
    simpa [g, u₀, a, b, r,
      Submission.SectorJoinedGraph.joinAt, hx.1.2.le] using hm
  let x : Plane :=
    k.pointOfCoords u (k.circleGraph c.1.1 u)
  have hBranchPoint :
      CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e x := by
    simpa [x, c] using
      hsample u (by simpa [c] using huThirdArc)
  have huOverlap :
      u ∈ Submission.SectorSweep.OpenSweepOverlap c.1 a.1 k := by
    exact
      ⟨max_lt huThirdArc.1 huLeftArc.1,
        lt_min huThirdArc.2 huLeftArc.2⟩
  constructor
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edLeft v := by
      exact hKey
    have hGraph :
        k.circleGraph c.1.1 u <
          k.circleGraph a.1.1 u := by
      simpa [a, c] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvMem hvLeftMem hDir hLeftDir
              hEdLeft hEdgeKey u
              (by simpa [a, c] using huOverlap)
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
        CurveSide S F hsupport hsimple T e ALeft.lower ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edLeft
            ALeft.chartWidth_pos D.width_pos
            ALeft.local_model hlocalLeft
            ALeft.lower_sweep_mem
            (by
              simpa only [x, k.sweepCoord_pointOfCoords, a] using
                huLeftArc)
            (Or.inr ⟨ALeft.lower_mem, hxLower⟩)
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.edgePrecedingSample,
          hLeftDir] using hFixed.symm
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edLeft v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v := by
      exact hKey
    have hGraph :
        k.circleGraph a.1.1 u <
          k.circleGraph c.1.1 u := by
      simpa [a, c] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvLeftMem hvMem hLeftDir hDir
              hEdLeft.symm hEdgeKey u
              (by
                simpa [a, c, max_comm, min_comm] using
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
        CurveSide S F hsupport hsimple T e ALeft.upper ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edLeft
            ALeft.chartWidth_pos D.width_pos
            ALeft.local_model hlocalLeft
            ALeft.upper_sweep_mem
            (by
              simpa only [x, k.sweepCoord_pointOfCoords, a] using
                huLeftArc)
            (Or.inl ⟨ALeft.upper_mem, hxUpper⟩)
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.edgeFollowingSample,
          hLeftDir] using hFixed.symm

/-- Forest-dart specialization of `incoming_three_edge_relations`. -/
theorem incoming_branch_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight d : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hdFst : d.fst = v)
    (hdLeft :
      dLeft.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (_hdRight :
      dRight.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hd :
      d.edge ∉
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
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) v)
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
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dLeft →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dLeft hdLeft))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dLeft <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dLeft hdLeft))) := by
  let edLeft :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dLeft
  let edRight :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dRight
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hEdLeft : ed ≠ edLeft := by
    intro hEq
    apply hd
    have hEdge : d.edge = dLeft.edge :=
      congrArg Subtype.val hEq
    exact hEdge.symm ▸ hdLeft
  have hsample :
      ∀ u,
        let c :=
          Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed
        u ∈
            Set.Ioo
              (k.sweepCoord c.1.2.1)
              (k.sweepCoord c.1.2.2) →
          (CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T d) ↔
            CurveSide S F hsupport hsimple T e
              (k.pointOfCoords u (k.circleGraph c.1.1 u))) := by
    intro u
    dsimp only
    intro hu
    simpa [ed] using
      Submission.SectorBranchTransport.branchSample_iff_graphPoint
        S F hsupport hsimple k hsector hembedded T
          e d hd u (by simpa [ed] using hu)
  have h :=
    incoming_three_edge_relations
      S F hsupport hsimple k hsector hembedded T e v
        edLeft edRight ed
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d)
        (Submission.SectorDartSides.walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e dLeft hdLeft)
        (by
          simp [edLeft, Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdLeftFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        (by
          simp [edRight, Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdRightFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        (by
          simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        hEdLeft hLeftDir hRightDir hDir hsample hballModel
  simpa [ed, edLeft, Submission.SectorRotation.dartGermKey,
    Submission.SectorDartSides.precedingSample,
    Submission.SectorDartSides.followingSample,
    Submission.SectorDartSides.edgePrecedingSample,
    Submission.SectorDartSides.edgeFollowingSample,
    hdFst, hdLeftFst] using h

include hsector hembedded in
/-- The outgoing analogue of `incoming_three_edge_relations`. -/
theorem outgoing_three_edge_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (edLeft edRight ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (ARight :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edRight)
    (hvLeftMem : v ∈ edLeft.1.toFinset)
    (hvRightMem : v ∈ edRight.1.toFinset)
    (hEdRight : ed ≠ edRight)
    (hLeftDir :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edLeft v)
    (hRightDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edRight v)
    (hDir :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple ed v)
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
                      S F hsupport hsimple edLeft) ∨
              x ∈
                  Set.range
                    (Submission.RestrictedDrawing.restrictedEdgePath
                      S F hsupport hsimple edRight))) :
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edRight v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edRight v ARight))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edRight v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edRight v ARight))) := by
  let D :=
    Classical.choice <|
      Submission.SectorCycleVertex.joinedEdgeSamples_nonempty
        S F hsupport hsimple k hsector T hembedded e v
          edLeft edRight hvLeftMem hvRightMem
          hLeftDir hRightDir hballModel
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edLeft
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edRight
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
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
      S F hsupport hsimple k hsector ed
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ed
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
    exists_close_graph_point_right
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
      simpa [g, u₀, a, b, r] using hxJoined)
    simpa [g, u₀, a, b, r,
      Submission.SectorJoinedGraph.joinAt, not_le_of_gt hx.1.1] using hm
  let x : Plane :=
    k.pointOfCoords u (k.circleGraph c.1.1 u)
  have hBranchPoint :
      CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e x := by
    simpa [x, c] using
      hsample u (by simpa [c] using huThirdArc)
  have huOverlap :
      u ∈ Submission.SectorSweep.OpenSweepOverlap c.1 b.1 k := by
    exact
      ⟨max_lt huThirdArc.1 huRightArc.1,
        lt_min huThirdArc.2 huRightArc.2⟩
  constructor
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edRight v := by
      exact hKey
    have hGraph :
        k.circleGraph b.1.1 u <
          k.circleGraph c.1.1 u := by
      simpa [b, c] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hDir hRightDir hEdRight hEdgeKey u
              (by simpa [b, c] using huOverlap)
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
        CurveSide S F hsupport hsimple T e ARight.upper ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edRight
            ARight.chartWidth_pos D.width_pos
            ARight.local_model hlocalRight
            ARight.upper_sweep_mem
            (by
              simpa only [x, k.sweepCoord_pointOfCoords, b] using
                huRightArc)
            (Or.inl ⟨ARight.upper_mem, hxUpper⟩)
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.edgePrecedingSample,
          hRightDir] using hFixed.symm
  · intro hKey
    have hEdgeKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edRight v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v := by
      exact hKey
    have hGraph :
        k.circleGraph c.1.1 u <
          k.circleGraph b.1.1 u := by
      simpa [b, c] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hRightDir hDir hEdRight.symm hEdgeKey u
              (by
                simpa [b, c, max_comm, min_comm] using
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
        CurveSide S F hsupport hsimple T e ARight.lower ↔
          CurveSide S F hsupport hsimple T e x := by
      exact
        Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
            S F hsupport hsimple k hsector hembedded T e edRight
            ARight.chartWidth_pos D.width_pos
            ARight.local_model hlocalRight
            ARight.lower_sweep_mem
            (by
              simpa only [x, k.sweepCoord_pointOfCoords, b] using
                huRightArc)
            (Or.inr ⟨ARight.lower_mem, hxLower⟩)
    exact
      hBranchPoint.trans <| by
        simpa [Submission.SectorDartSides.edgeFollowingSample,
          hRightDir] using hFixed.symm

/-- Forest-dart specialization of `outgoing_three_edge_relations`. -/
theorem outgoing_branch_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dLeft dRight d : T.graph.Dart)
    (hdLeftFst : dLeft.fst = v)
    (hdRightFst : dRight.fst = v)
    (hdFst : d.fst = v)
    (_hdLeft :
      dLeft.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdRight :
      dRight.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hd :
      d.edge ∉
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
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) v)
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
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dRight →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dRight hdRight))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dRight <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dRight hdRight))) := by
  let edLeft :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dLeft
  let edRight :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T dRight
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hEdRight : ed ≠ edRight := by
    intro hEq
    apply hd
    have hEdge : d.edge = dRight.edge :=
      congrArg Subtype.val hEq
    exact hEdge.symm ▸ hdRight
  have hsample :
      ∀ u,
        let c :=
          Submission.SectorRotation.edgeWitness
            S F hsupport hsimple ed
        u ∈
            Set.Ioo
              (k.sweepCoord c.1.2.1)
              (k.sweepCoord c.1.2.2) →
          (CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.branchSample
                  S F hsupport hsimple T d) ↔
            CurveSide S F hsupport hsimple T e
              (k.pointOfCoords u (k.circleGraph c.1.1 u))) := by
    intro u
    dsimp only
    intro hu
    simpa [ed] using
      Submission.SectorBranchTransport.branchSample_iff_graphPoint
        S F hsupport hsimple k hsector hembedded T
          e d hd u (by simpa [ed] using hu)
  have h :=
    outgoing_three_edge_relations
      S F hsupport hsimple k hsector hembedded T e v
        edLeft edRight ed
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d)
        (Submission.SectorDartSides.walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e dRight hdRight)
        (by
          simp [edLeft, Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdLeftFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        (by
          simp [edRight, Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdRightFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        hEdRight hLeftDir hRightDir hDir hsample hballModel
  simpa [ed, edRight, Submission.SectorRotation.dartGermKey,
    Submission.SectorDartSides.precedingSample,
    Submission.SectorDartSides.followingSample,
    Submission.SectorDartSides.edgePrecedingSample,
    Submission.SectorDartSides.edgeFollowingSample,
    hdFst, hdRightFst] using h

end Submission.SectorOppositeBranch
