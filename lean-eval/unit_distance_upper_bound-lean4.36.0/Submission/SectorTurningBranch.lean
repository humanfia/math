import Submission.SectorBranchTransport
import Submission.SectorVertexTransport

namespace Submission.SectorTurningBranch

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

set_option maxHeartbeats 1000000 in
include hsector hembedded in
/-- At a turning vertex whose two walk branches point to the right, a
hanging outgoing branch lies in the upper outer, middle, or lower outer
Jordan gap according to its tangent key. -/
theorem commonLeft_outgoing_three_edge_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (edFirst edSecond ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (AFirst :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edFirst)
    (ASecond :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edSecond)
    (hEdFirst : ed ≠ edFirst)
    (hEdSecond : ed ≠ edSecond)
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edSecond v)
    (hLeft :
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
    (hFirstSecond :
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
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edSecond v ASecond))) := by
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edSecond
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let uBase := k.sweepCoord (v.1 : Plane)
  let rightBound :=
    min (k.sweepCoord a.1.2.2) (k.sweepCoord b.1.2.2)
  have hvA : (v.1 : Plane) = a.1.2.1 := by
    simpa [a, Submission.SectorRotation.IsLeft] using
      hFirstLeft
  have hvB : (v.1 : Plane) = b.1.2.1 := by
    simpa [b, Submission.SectorRotation.IsLeft] using
      hSecondLeft
  have hvC : (v.1 : Plane) = c.1.2.1 := by
    simpa [c, Submission.SectorRotation.IsLeft] using hLeft
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ed
  have hcDist : dist (v.1 : Plane) c.1.1 = 1 := by
    rw [hvC]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P c.2)).2.2
  have hcValue :
      k.circleGraph c.1.1 uBase =
        k.crossCoord (v.1 : Plane) := by
    simpa [uBase] using
      k.circleGraph_sweepCoord_eq_crossCoord hcDist
        (by simpa [hvC] using hcSector.1)
  have hvCoords :
      k.pointOfCoords uBase (k.circleGraph c.1.1 uBase) =
        (v.1 : Plane) := by
    calc
      k.pointOfCoords uBase (k.circleGraph c.1.1 uBase) =
          k.pointOfCoords
            (k.sweepCoord (v.1 : Plane))
            (k.crossCoord (v.1 : Plane)) := by
        rw [hcValue]
      _ = (v.1 : Plane) :=
        k.pointOfCoords_sweepCoord_crossCoord _
  obtain ⟨aC, haC, bC, hbC, hboxC⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k (k.continuous_circleGraph c.1.1) uBase hε
  have hboxC' :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph c.1.1)
          (Set.Ioo (uBase - aC) (uBase + aC))
          (Set.Ioo (-bC) bC) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxC
  let rightExtra :=
    min (uBase + aC) (k.sweepCoord c.1.2.2)
  have huBaseExtra : uBase < rightExtra := by
    apply lt_min
    · linarith
    · simpa [uBase, hvC] using hcSweep
  obtain
      ⟨D, hDExtra, hlocalTwo,
        hBelowBall, hBetweenBall, hAboveBall⟩ :=
    Submission.SectorCycleVertex.commonLeftEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        edFirst edSecond
        hFirstLeft hSecondLeft hFirstSecond
        rightExtra huBaseExtra ε hε hlocalBall
  have huBaseD : uBase < D.coord := by
    simpa [uBase, hvA, a] using D.first_sweep_mem.1
  have hDInitial :
      D.coord ∈ Set.Ioo (uBase - aC) (uBase + aC) := by
    constructor
    · linarith
    · exact hDExtra.trans_le (min_le_left _ _)
  have hDThirdSweep :
      D.coord ∈
        Set.Ioo
          (k.sweepCoord c.1.2.1)
          (k.sweepCoord c.1.2.2) := by
    constructor
    · simpa [uBase, hvC] using huBaseD
    · exact hDExtra.trans_le (min_le_right _ _)
  let x : Plane :=
    k.pointOfCoords D.coord (k.circleGraph c.1.1 D.coord)
  have hxBall : x ∈ Metric.ball (v.1 : Plane) ε := by
    apply hboxC'
    constructor
    · simpa [x] using hDInitial
    · simp only [x, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords, sub_self]
      exact ⟨by linarith, hbC⟩
  have huLocal :
      D.coord ∈ Set.Ioo uBase rightBound := by
    constructor
    · exact huBaseD
    · apply lt_min
      · simpa [rightBound, a] using D.first_sweep_mem.2
      · simpa [rightBound, b] using D.second_sweep_mem.2
  have hlocalTwo' :
      ∀ y ∈ Metric.ball (v.1 : Plane) ε,
        k.sweepCoord y ∈ Set.Ioo uBase rightBound →
        (y ∈ Set.range r ↔
          k.crossCoord y =
              k.circleGraph b.1.1 (k.sweepCoord y) ∨
            k.crossCoord y =
              k.circleGraph a.1.1 (k.sweepCoord y)) := by
    simpa [r, uBase, rightBound, a, b] using
      hlocalTwo
  have hBranchPoint :
      CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e x := by
    simpa [x, c] using
      hsample D.coord (by simpa [c] using hDThirdSweep)
  have hWalkRelations :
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
  have hAboveCoords :
      k.pointOfCoords D.coord (k.crossCoord D.samples.above) =
        D.samples.above := by
    calc
      k.pointOfCoords D.coord (k.crossCoord D.samples.above) =
          k.pointOfCoords
            (k.sweepCoord D.samples.above)
            (k.crossCoord D.samples.above) := by
        rw [D.samples.above_sweep]
      _ = D.samples.above :=
        k.pointOfCoords_sweepCoord_crossCoord _
  have hBetweenCoords :
      k.pointOfCoords D.coord (k.crossCoord D.samples.between) =
        D.samples.between := by
    calc
      k.pointOfCoords D.coord (k.crossCoord D.samples.between) =
          k.pointOfCoords
            (k.sweepCoord D.samples.between)
            (k.crossCoord D.samples.between) := by
        rw [D.samples.between_sweep]
      _ = D.samples.between :=
        k.pointOfCoords_sweepCoord_crossCoord _
  have hBelowCoords :
      k.pointOfCoords D.coord (k.crossCoord D.samples.below) =
        D.samples.below := by
    calc
      k.pointOfCoords D.coord (k.crossCoord D.samples.below) =
          k.pointOfCoords
            (k.sweepCoord D.samples.below)
            (k.crossCoord D.samples.below) := by
        rw [D.samples.below_sweep]
      _ = D.samples.below :=
        k.pointOfCoords_sweepCoord_crossCoord _
  have hAboveGraph :
      k.circleGraph a.1.1 D.coord <
        k.crossCoord D.samples.above := by
    have h := D.samples.above_mem.2.1
    rw [D.samples.above_sweep] at h
    exact sub_pos.mp h
  have hBelowGraph :
      k.crossCoord D.samples.below <
        k.circleGraph b.1.1 D.coord := by
    have h := D.samples.below_mem.2.2
    rw [D.samples.below_sweep] at h
    exact sub_neg.mp h
  have hBetweenLower :
      k.circleGraph b.1.1 D.coord <
        k.crossCoord D.samples.between := by
    have h := D.samples.between_lower_mem.2.1
    rw [D.samples.between_sweep] at h
    exact sub_pos.mp h
  have hBetweenUpper :
      k.crossCoord D.samples.between <
        k.circleGraph a.1.1 D.coord := by
    have h := D.samples.between_upper_mem.2.2
    rw [D.samples.between_sweep] at h
    exact sub_neg.mp h
  have huOverlapFirst :
      D.coord ∈
        Submission.SectorSweep.OpenSweepOverlap c.1 a.1 k := by
    exact
      ⟨max_lt hDThirdSweep.1 D.first_sweep_mem.1,
        lt_min hDThirdSweep.2 D.first_sweep_mem.2⟩
  have huOverlapSecond :
      D.coord ∈
        Submission.SectorSweep.OpenSweepOverlap c.1 b.1 k := by
    exact
      ⟨max_lt hDThirdSweep.1 D.second_sweep_mem.1,
        lt_min hDThirdSweep.2 D.second_sweep_mem.2⟩
  constructor
  · intro hDFirst
    have hKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edFirst v := by
      exact hDFirst
    have hGraph :
        k.circleGraph a.1.1 D.coord <
          k.circleGraph c.1.1 D.coord := by
      simpa [a, c] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hLeft hFirstLeft hEdFirst hKey D.coord
              (by simpa [a, c] using huOverlapFirst)
    have hSame :
        CurveSide S F hsupport hsimple T e x ↔
          CurveSide S F hsupport hsimple T e D.samples.above := by
      have h :=
        Submission.SectorLocalSides.boundedSide_iff_of_same_vertical_two_graph_region
            (gLower := fun u => k.circleGraph b.1.1 u)
            (gUpper := fun u => k.circleGraph a.1.1 u)
            (center := (v.1 : Plane)) (ε := ε)
            (lBound := uBase) (uBound := rightBound)
            (u := D.coord)
            (z₁ := k.circleGraph c.1.1 D.coord)
            (z₂ := k.crossCoord D.samples.above)
            k r
            (by
              simpa [r] using
                Submission.FundamentalWalk.jordanCurve_continuous
                  S F hsupport hsimple T e)
            hxBall (by simpa only [hAboveCoords] using hAboveBall)
            huLocal hlocalTwo'
            (hBetweenLower.trans hBetweenUpper)
            (Or.inr <| Or.inr ⟨hGraph, hAboveGraph⟩)
      rw [hAboveCoords] at h
      simpa [CurveSide, x, r] using h
    simpa [Submission.SectorDartSides.edgePrecedingSample,
      hFirstLeft] using
        hBranchPoint.trans
          (hSame.trans hWalkRelations.2.2.2.symm)
  constructor
  · intro hFirstD hDSecond
    have hKeyFirst :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edFirst v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v := by
      exact hFirstD
    have hKeySecond :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edSecond v := by
      exact hDSecond
    have hGraphUpper :
        k.circleGraph c.1.1 D.coord <
          k.circleGraph a.1.1 D.coord := by
      simpa [a, c] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hFirstLeft hLeft hEdFirst.symm hKeyFirst D.coord
              (by
                simpa [a, c, max_comm, min_comm] using
                  huOverlapFirst)
    have hGraphLower :
        k.circleGraph b.1.1 D.coord <
          k.circleGraph c.1.1 D.coord := by
      simpa [b, c] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hLeft hSecondLeft hEdSecond hKeySecond D.coord
              (by simpa [b, c] using huOverlapSecond)
    have hSame :
        CurveSide S F hsupport hsimple T e x ↔
          CurveSide S F hsupport hsimple T e D.samples.between := by
      have h :=
        Submission.SectorLocalSides.boundedSide_iff_of_same_vertical_two_graph_region
            (gLower := fun u => k.circleGraph b.1.1 u)
            (gUpper := fun u => k.circleGraph a.1.1 u)
            (center := (v.1 : Plane)) (ε := ε)
            (lBound := uBase) (uBound := rightBound)
            (u := D.coord)
            (z₁ := k.circleGraph c.1.1 D.coord)
            (z₂ := k.crossCoord D.samples.between)
            k r
            (by
              simpa [r] using
                Submission.FundamentalWalk.jordanCurve_continuous
                  S F hsupport hsimple T e)
            hxBall (by simpa only [hBetweenCoords] using hBetweenBall)
            huLocal hlocalTwo'
            (hBetweenLower.trans hBetweenUpper)
            (Or.inr <| Or.inl
              ⟨hGraphLower, hGraphUpper,
                hBetweenLower, hBetweenUpper⟩)
      rw [hBetweenCoords] at h
      simpa [CurveSide, x, r] using h
    simpa [Submission.SectorDartSides.edgeFollowingSample,
      hFirstLeft] using
        hBranchPoint.trans (hSame.trans hWalkRelations.1.symm)
  · intro hSecondD
    have hKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edSecond v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v := by
      exact hSecondD
    have hGraph :
        k.circleGraph c.1.1 D.coord <
          k.circleGraph b.1.1 D.coord := by
      simpa [b, c] using
        Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
            S F hsupport hsimple k hsector hembedded
              v hSecondLeft hLeft hEdSecond.symm hKey D.coord
              (by
                simpa [b, c, max_comm, min_comm] using
                  huOverlapSecond)
    have hSame :
        CurveSide S F hsupport hsimple T e x ↔
          CurveSide S F hsupport hsimple T e D.samples.below := by
      have h :=
        Submission.SectorLocalSides.boundedSide_iff_of_same_vertical_two_graph_region
            (gLower := fun u => k.circleGraph b.1.1 u)
            (gUpper := fun u => k.circleGraph a.1.1 u)
            (center := (v.1 : Plane)) (ε := ε)
            (lBound := uBase) (uBound := rightBound)
            (u := D.coord)
            (z₁ := k.circleGraph c.1.1 D.coord)
            (z₂ := k.crossCoord D.samples.below)
            k r
            (by
              simpa [r] using
                Submission.FundamentalWalk.jordanCurve_continuous
                  S F hsupport hsimple T e)
            hxBall (by simpa only [hBelowCoords] using hBelowBall)
            huLocal hlocalTwo'
            (hBetweenLower.trans hBetweenUpper)
            (Or.inl ⟨hGraph, hBelowGraph⟩)
      rw [hBelowCoords] at h
      simpa [CurveSide, x, r] using h
    simpa [Submission.SectorDartSides.edgeFollowingSample,
      hSecondLeft] using
        hBranchPoint.trans
          (hSame.trans hWalkRelations.2.2.1.symm)

/-- Walk-edge specialization of the three-edge common-left relation. -/
theorem commonLeft_outgoing_edge_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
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
    (hEdFirst :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst)
    (hEdSecond :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond)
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
    let edFirst :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dFirst
    let edSecond :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dSecond
    let AFirst :=
      Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dFirst hdFirst
    let ASecond :=
      Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dSecond hdSecond
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edSecond v ASecond))) :=
  commonLeft_outgoing_three_edge_relations
    S F hsupport hsimple k hsector hembedded T e v
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dFirst)
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dSecond)
      ed sample
      (Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dFirst hdFirst)
      (Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dSecond hdSecond)
      hEdFirst hEdSecond hFirstLeft hSecondLeft hLeft hsample
      (by
        simpa [Submission.SectorRotation.dartGermKey,
          hdFirstFst, hdSecondFst] using hFirstSecond)
      hballModel

/-- Forest-dart specialization of
`commonLeft_outgoing_edge_relations`. -/
theorem commonLeft_outgoing_branch_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond d : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFst : d.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hd :
      d.edge ∉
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
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) v)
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
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d →
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dSecond hdSecond))) := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hEdFirst :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst := by
    intro hEq
    apply hd
    have hEdge : d.edge = dFirst.edge :=
      congrArg Subtype.val hEq
    simpa [hEdge] using hdFirst
  have hEdSecond :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond := by
    intro hEq
    apply hd
    have hEdge : d.edge = dSecond.edge :=
      congrArg Subtype.val hEq
    simpa [hEdge] using hdSecond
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
    commonLeft_outgoing_edge_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond ed
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d)
        hdFirstFst hdSecondFst hdFirst hdSecond
        hEdFirst hEdSecond hFirstLeft hSecondLeft hLeft
        hsample hFirstSecond hballModel
  simpa [ed, Submission.SectorRotation.dartGermKey,
    Submission.SectorDartSides.precedingSample,
    Submission.SectorDartSides.followingSample,
    Submission.SectorDartSides.edgePrecedingSample,
    Submission.SectorDartSides.edgeFollowingSample,
    hdFst, hdFirstFst, hdSecondFst] using h

set_option maxHeartbeats 1000000 in
include hsector hembedded in
/-- The incoming analogue of `commonLeft_outgoing_branch_relations`. -/
theorem commonRight_incoming_three_edge_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (edFirst edSecond ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (AFirst :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edFirst)
    (ASecond :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edSecond)
    (hvFirst : v ∈ edFirst.1.toFinset)
    (hvSecond : v ∈ edSecond.1.toFinset)
    (hvEdge : v ∈ ed.1.toFinset)
    (hEdFirst : ed ≠ edFirst)
    (hEdSecond : ed ≠ edSecond)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edSecond v)
    (hRight :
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
    (hFirstSecond :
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
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edSecond v ASecond))) := by
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edSecond
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let uBase := k.sweepCoord (v.1 : Plane)
  let leftBound :=
    max (k.sweepCoord a.1.2.1) (k.sweepCoord b.1.2.1)
  have hvA : (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edFirst v hvFirst hFirstRight
  have hvB : (v.1 : Plane) = b.1.2.2 := by
    simpa [b] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edSecond v hvSecond hSecondRight
  have hvC : (v.1 : Plane) = c.1.2.2 := by
    simpa [c] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple ed v hvEdge hRight
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ed
  have hcDist : dist (v.1 : Plane) c.1.1 = 1 := by
    rw [hvC]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P c.2)).2.2
  have hcValue :
      k.circleGraph c.1.1 uBase =
        k.crossCoord (v.1 : Plane) := by
    simpa [uBase] using
      k.circleGraph_sweepCoord_eq_crossCoord hcDist
        (by simpa [hvC] using hcSector.2)
  have hvCoords :
      k.pointOfCoords uBase (k.circleGraph c.1.1 uBase) =
        (v.1 : Plane) := by
    calc
      k.pointOfCoords uBase (k.circleGraph c.1.1 uBase) =
          k.pointOfCoords
            (k.sweepCoord (v.1 : Plane))
            (k.crossCoord (v.1 : Plane)) := by
        rw [hcValue]
      _ = (v.1 : Plane) :=
        k.pointOfCoords_sweepCoord_crossCoord _
  obtain ⟨aC, haC, bC, hbC, hboxC⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k (k.continuous_circleGraph c.1.1) uBase hε
  have hboxC' :
      Submission.SectorLocalSides.graphBand
          k (k.circleGraph c.1.1)
          (Set.Ioo (uBase - aC) (uBase + aC))
          (Set.Ioo (-bC) bC) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxC
  let leftExtra :=
    max (uBase - aC) (k.sweepCoord c.1.2.1)
  have hExtraUBase : leftExtra < uBase := by
    apply max_lt
    · linarith
    · simpa [uBase, hvC] using hcSweep
  obtain
      ⟨D, hDExtra, hlocalTwo,
        hBelowBall, hBetweenBall, hAboveBall⟩ :=
    Submission.SectorCycleVertex.commonRightEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        edFirst edSecond hvFirst hvSecond
        hFirstRight hSecondRight hFirstSecond
        leftExtra hExtraUBase ε hε hlocalBall
  have hDUBase : D.coord < uBase := by
    simpa [uBase, hvA, a] using D.first_sweep_mem.2
  have hDInitial :
      D.coord ∈ Set.Ioo (uBase - aC) (uBase + aC) := by
    constructor
    · exact (le_max_left _ _).trans_lt hDExtra
    · linarith
  have hDThirdSweep :
      D.coord ∈
        Set.Ioo
          (k.sweepCoord c.1.2.1)
          (k.sweepCoord c.1.2.2) := by
    constructor
    · exact (le_max_right _ _).trans_lt hDExtra
    · simpa [uBase, hvC] using hDUBase
  let x : Plane :=
    k.pointOfCoords D.coord (k.circleGraph c.1.1 D.coord)
  have hxBall : x ∈ Metric.ball (v.1 : Plane) ε := by
    apply hboxC'
    constructor
    · simpa [x] using hDInitial
    · simp only [x, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords, sub_self]
      exact ⟨by linarith, hbC⟩
  have huLocal :
      D.coord ∈ Set.Ioo leftBound uBase := by
    constructor
    · apply max_lt
      · simpa [leftBound, a] using D.first_sweep_mem.1
      · simpa [leftBound, b] using D.second_sweep_mem.1
    · exact hDUBase
  have hlocalTwo' :
      ∀ y ∈ Metric.ball (v.1 : Plane) ε,
        k.sweepCoord y ∈ Set.Ioo leftBound uBase →
        (y ∈ Set.range r ↔
          k.crossCoord y =
              k.circleGraph a.1.1 (k.sweepCoord y) ∨
            k.crossCoord y =
              k.circleGraph b.1.1 (k.sweepCoord y)) := by
    simpa [r, uBase, leftBound, a, b] using
      hlocalTwo
  have hBranchPoint :
      CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e x := by
    simpa [x, c] using
      hsample D.coord (by simpa [c] using hDThirdSweep)
  have hWalkRelations :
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
  have hAboveCoords :
      k.pointOfCoords D.coord (k.crossCoord D.samples.above) =
        D.samples.above := by
    calc
      k.pointOfCoords D.coord (k.crossCoord D.samples.above) =
          k.pointOfCoords
            (k.sweepCoord D.samples.above)
            (k.crossCoord D.samples.above) := by
        rw [D.samples.above_sweep]
      _ = D.samples.above :=
        k.pointOfCoords_sweepCoord_crossCoord _
  have hBetweenCoords :
      k.pointOfCoords D.coord (k.crossCoord D.samples.between) =
        D.samples.between := by
    calc
      k.pointOfCoords D.coord (k.crossCoord D.samples.between) =
          k.pointOfCoords
            (k.sweepCoord D.samples.between)
            (k.crossCoord D.samples.between) := by
        rw [D.samples.between_sweep]
      _ = D.samples.between :=
        k.pointOfCoords_sweepCoord_crossCoord _
  have hBelowCoords :
      k.pointOfCoords D.coord (k.crossCoord D.samples.below) =
        D.samples.below := by
    calc
      k.pointOfCoords D.coord (k.crossCoord D.samples.below) =
          k.pointOfCoords
            (k.sweepCoord D.samples.below)
            (k.crossCoord D.samples.below) := by
        rw [D.samples.below_sweep]
      _ = D.samples.below :=
        k.pointOfCoords_sweepCoord_crossCoord _
  have hAboveGraph :
      k.circleGraph b.1.1 D.coord <
        k.crossCoord D.samples.above := by
    have h := D.samples.above_mem.2.1
    rw [D.samples.above_sweep] at h
    exact sub_pos.mp h
  have hBelowGraph :
      k.crossCoord D.samples.below <
        k.circleGraph a.1.1 D.coord := by
    have h := D.samples.below_mem.2.2
    rw [D.samples.below_sweep] at h
    exact sub_neg.mp h
  have hBetweenLower :
      k.circleGraph a.1.1 D.coord <
        k.crossCoord D.samples.between := by
    have h := D.samples.between_lower_mem.2.1
    rw [D.samples.between_sweep] at h
    exact sub_pos.mp h
  have hBetweenUpper :
      k.crossCoord D.samples.between <
        k.circleGraph b.1.1 D.coord := by
    have h := D.samples.between_upper_mem.2.2
    rw [D.samples.between_sweep] at h
    exact sub_neg.mp h
  have huOverlapFirst :
      D.coord ∈
        Submission.SectorSweep.OpenSweepOverlap c.1 a.1 k := by
    exact
      ⟨max_lt hDThirdSweep.1 D.first_sweep_mem.1,
        lt_min hDThirdSweep.2 D.first_sweep_mem.2⟩
  have huOverlapSecond :
      D.coord ∈
        Submission.SectorSweep.OpenSweepOverlap c.1 b.1 k := by
    exact
      ⟨max_lt hDThirdSweep.1 D.second_sweep_mem.1,
        lt_min hDThirdSweep.2 D.second_sweep_mem.2⟩
  constructor
  · intro hDFirst
    have hKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edFirst v := by
      exact hDFirst
    have hGraph :
        k.circleGraph c.1.1 D.coord <
          k.circleGraph a.1.1 D.coord := by
      simpa [a, c] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvEdge hvFirst hRight hFirstRight
              hEdFirst hKey D.coord
              (by simpa [a, c] using huOverlapFirst)
    have hSame :
        CurveSide S F hsupport hsimple T e x ↔
          CurveSide S F hsupport hsimple T e D.samples.below := by
      have h :=
        Submission.SectorLocalSides.boundedSide_iff_of_same_vertical_two_graph_region
            (gLower := fun u => k.circleGraph a.1.1 u)
            (gUpper := fun u => k.circleGraph b.1.1 u)
            (center := (v.1 : Plane)) (ε := ε)
            (lBound := leftBound) (uBound := uBase)
            (u := D.coord)
            (z₁ := k.circleGraph c.1.1 D.coord)
            (z₂ := k.crossCoord D.samples.below)
            k r
            (by
              simpa [r] using
                Submission.FundamentalWalk.jordanCurve_continuous
                  S F hsupport hsimple T e)
            hxBall (by simpa only [hBelowCoords] using hBelowBall)
            huLocal hlocalTwo'
            (hBetweenLower.trans hBetweenUpper)
            (Or.inl ⟨hGraph, hBelowGraph⟩)
      rw [hBelowCoords] at h
      simpa [CurveSide, x, r] using h
    simpa [Submission.SectorDartSides.edgePrecedingSample,
      hFirstRight] using
        hBranchPoint.trans <|
          hSame.trans hWalkRelations.2.2.2.symm
  constructor
  · intro hFirstD hDSecond
    have hKeyFirst :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edFirst v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v := by
      exact hFirstD
    have hKeySecond :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edSecond v := by
      exact hDSecond
    have hGraphLower :
        k.circleGraph a.1.1 D.coord <
          k.circleGraph c.1.1 D.coord := by
      simpa [a, c] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvFirst hvEdge hFirstRight hRight
              hEdFirst.symm hKeyFirst D.coord
              (by
                simpa [a, c, max_comm, min_comm] using
                  huOverlapFirst)
    have hGraphUpper :
        k.circleGraph c.1.1 D.coord <
          k.circleGraph b.1.1 D.coord := by
      simpa [b, c] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvEdge hvSecond hRight hSecondRight
              hEdSecond hKeySecond D.coord
              (by simpa [b, c] using huOverlapSecond)
    have hSame :
        CurveSide S F hsupport hsimple T e x ↔
          CurveSide S F hsupport hsimple T e D.samples.between := by
      have h :=
        Submission.SectorLocalSides.boundedSide_iff_of_same_vertical_two_graph_region
            (gLower := fun u => k.circleGraph a.1.1 u)
            (gUpper := fun u => k.circleGraph b.1.1 u)
            (center := (v.1 : Plane)) (ε := ε)
            (lBound := leftBound) (uBound := uBase)
            (u := D.coord)
            (z₁ := k.circleGraph c.1.1 D.coord)
            (z₂ := k.crossCoord D.samples.between)
            k r
            (by
              simpa [r] using
                Submission.FundamentalWalk.jordanCurve_continuous
                  S F hsupport hsimple T e)
            hxBall (by simpa only [hBetweenCoords] using hBetweenBall)
            huLocal hlocalTwo'
            (hBetweenLower.trans hBetweenUpper)
            (Or.inr <| Or.inl
              ⟨hGraphLower, hGraphUpper,
                hBetweenLower, hBetweenUpper⟩)
      rw [hBetweenCoords] at h
      simpa [CurveSide, x, r] using h
    simpa [Submission.SectorDartSides.edgeFollowingSample,
      hFirstRight] using
        hBranchPoint.trans <|
          hSame.trans hWalkRelations.1.symm
  · intro hSecondD
    have hKey :
        Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple edSecond v <
          Submission.SectorRotation.edgeGermKey
            S F hsupport hsimple ed v := by
      exact hSecondD
    have hGraph :
        k.circleGraph b.1.1 D.coord <
          k.circleGraph c.1.1 D.coord := by
      simpa [b, c] using
        Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
            S F hsupport hsimple k hsector hembedded
              v hvSecond hvEdge hSecondRight hRight
              hEdSecond.symm hKey D.coord
              (by
                simpa [b, c, max_comm, min_comm] using
                  huOverlapSecond)
    have hSame :
        CurveSide S F hsupport hsimple T e x ↔
          CurveSide S F hsupport hsimple T e D.samples.above := by
      have h :=
        Submission.SectorLocalSides.boundedSide_iff_of_same_vertical_two_graph_region
            (gLower := fun u => k.circleGraph a.1.1 u)
            (gUpper := fun u => k.circleGraph b.1.1 u)
            (center := (v.1 : Plane)) (ε := ε)
            (lBound := leftBound) (uBound := uBase)
            (u := D.coord)
            (z₁ := k.circleGraph c.1.1 D.coord)
            (z₂ := k.crossCoord D.samples.above)
            k r
            (by
              simpa [r] using
                Submission.FundamentalWalk.jordanCurve_continuous
                  S F hsupport hsimple T e)
            hxBall (by simpa only [hAboveCoords] using hAboveBall)
            huLocal hlocalTwo'
            (hBetweenLower.trans hBetweenUpper)
            (Or.inr <| Or.inr ⟨hGraph, hAboveGraph⟩)
      rw [hAboveCoords] at h
      simpa [CurveSide, x, r] using h
    simpa [Submission.SectorDartSides.edgeFollowingSample,
      hSecondRight] using
        hBranchPoint.trans <|
          hSame.trans hWalkRelations.2.2.1.symm

/-- Walk-edge specialization of the three-edge common-right relation. -/
theorem commonRight_incoming_edge_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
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
    (hvEdge : v ∈ ed.1.toFinset)
    (hEdFirst :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst)
    (hEdSecond :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond)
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
    let edFirst :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dFirst
    let edSecond :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dSecond
    let AFirst :=
      Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dFirst hdFirst
    let ASecond :=
      Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dSecond hdSecond
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edFirst v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edFirst v AFirst))) ∧
    (Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple edSecond v <
        Submission.SectorRotation.edgeGermKey
          S F hsupport hsimple ed v →
      (CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edSecond v ASecond))) :=
  commonRight_incoming_three_edge_relations
    S F hsupport hsimple k hsector hembedded T e v
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dFirst)
      (Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T dSecond)
      ed sample
      (Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dFirst hdFirst)
      (Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e dSecond hdSecond)
      (by
        simp [Submission.RestrictedDrawing.dartRestrictedEdge,
          SimpleGraph.Dart.edge, Sym2.mem_iff, hdFirstFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
      (by
        simp [Submission.RestrictedDrawing.dartRestrictedEdge,
          SimpleGraph.Dart.edge, Sym2.mem_iff, hdSecondFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
      hvEdge hEdFirst hEdSecond hFirstRight hSecondRight hRight hsample
      (by
        simpa [Submission.SectorRotation.dartGermKey,
          hdFirstFst, hdSecondFst] using hFirstSecond)
      hballModel

/-- Forest-dart specialization of
`commonRight_incoming_edge_relations`. -/
theorem commonRight_incoming_branch_relations
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond d : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (hdFst : d.fst = v)
    (hdFirst :
      dFirst.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hd :
      d.edge ∉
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
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) v)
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
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.precedingSample
              S F hsupport hsimple k hsector hembedded T
                e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dFirst <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d →
      Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dFirst hdFirst))) ∧
    (Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T dSecond <
        Submission.SectorRotation.dartGermKey
          S F hsupport hsimple T d →
      (CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.branchSample
              S F hsupport hsimple T d) ↔
        CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.followingSample
              S F hsupport hsimple k hsector hembedded T
                e dSecond hdSecond))) := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hvEdge : v ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
  have hEdFirst :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst := by
    intro hEq
    apply hd
    have hEdge : d.edge = dFirst.edge :=
      congrArg Subtype.val hEq
    simpa [hEdge] using hdFirst
  have hEdSecond :
      ed ≠
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond := by
    intro hEq
    apply hd
    have hEdge : d.edge = dSecond.edge :=
      congrArg Subtype.val hEq
    simpa [hEdge] using hdSecond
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
    commonRight_incoming_edge_relations
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond ed
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d)
        hdFirstFst hdSecondFst hdFirst hdSecond
        hvEdge hEdFirst hEdSecond
        hFirstRight hSecondRight hRight
        hsample hFirstSecond hballModel
  simpa [ed, Submission.SectorRotation.dartGermKey,
    Submission.SectorDartSides.precedingSample,
    Submission.SectorDartSides.followingSample,
    Submission.SectorDartSides.edgePrecedingSample,
    Submission.SectorDartSides.edgeFollowingSample,
    hdFst, hdFirstFst, hdSecondFst] using h

end Submission.SectorTurningBranch
