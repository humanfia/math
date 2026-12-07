import Submission.SectorTurningBranch

namespace Submission.SectorOuterBranch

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

include hsector in
private lemma restrictedEdgePath_sweep_mem
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {x : Plane}
    (hx :
      x ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed)) :
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    k.sweepCoord x ∈
      Set.Icc
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2) := by
  dsimp only
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  have hxCarrier : x ∈ arcCarrier a.1 := by
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath] at hx
    simpa [a, Submission.SectorRotation.edgeWitness] using hx
  exact
    Submission.SectorSweep.sweepCoord_mem_Icc_of_mem_arcCarrier
      P a.1 a.2 k
        (Submission.SectorRotation.edgeWitness_sector
          S F hsupport hsimple k hsector ed).1
        (Submission.SectorRotation.edgeWitness_sector
          S F hsupport hsimple k hsector ed).2
        hxCarrier

include hsector in
private lemma restrictedEdgePath_cross_eq
    (ed : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    {x : Plane}
    (hx :
      x ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed)) :
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    k.crossCoord x = k.circleGraph a.1.1 (k.sweepCoord x) := by
  dsimp only
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  have hxCarrier : x ∈ arcCarrier a.1 := by
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath] at hx
    simpa [a, Submission.SectorRotation.edgeWitness] using hx
  exact
    (Submission.SectorSweep.mem_arcCarrier_iff_crossCoord_eq_circleGraph
        P a.1 a.2 k
          (Submission.SectorRotation.edgeWitness_sector
            S F hsupport hsimple k hsector ed).1
          (Submission.SectorRotation.edgeWitness_sector
            S F hsupport hsimple k hsector ed).2
          (Submission.SectorSweep.sweepCoord_mem_Icc_of_mem_arcCarrier
            P a.1 a.2 k
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector ed).1
              (Submission.SectorRotation.edgeWitness_sector
                S F hsupport hsimple k hsector ed).2
              hxCarrier)).1 hxCarrier

include hsector hembedded in
/-- When both cycle germs leave a turning vertex to the right, every
incoming third germ belongs to the outer Jordan gap. -/
theorem commonLeft_incoming_three_edge_outer
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (edFirst edSecond ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (AFirst :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edFirst)
    (hvMem : v ∈ ed.1.toFinset)
    (hFirstLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondLeft :
      Submission.SectorRotation.IsLeft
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
    CurveSide S F hsupport hsimple T e sample ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e edFirst v AFirst) := by
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edSecond
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let u₀ := k.sweepCoord (v.1 : Plane)
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph c.1.1) (k.circleGraph a.1.1)
  have hvA : (v.1 : Plane) = a.1.2.1 := by
    simpa [a, Submission.SectorRotation.IsLeft] using
      hFirstLeft
  have hvB : (v.1 : Plane) = b.1.2.1 := by
    simpa [b, Submission.SectorRotation.IsLeft] using
      hSecondLeft
  have hvC : (v.1 : Plane) = c.1.2.2 := by
    simpa [c] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple ed v hvMem hRight
  have haSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edFirst
  have hbSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edSecond
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ed
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edFirst
  have hbSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edSecond
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  have haDist : dist (v.1 : Plane) a.1.1 = 1 := by
    rw [hvA]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P a.2)).2.2
  have hbDist : dist (v.1 : Plane) b.1.1 = 1 := by
    rw [hvB]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P b.2)).2.2
  have hcDist : dist (v.1 : Plane) c.1.1 = 1 := by
    rw [hvC]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P c.2)).2.2
  have hvalueA :
      k.circleGraph a.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord haDist
        (by simpa [hvA] using haSector.1)
  have hvalueB :
      k.circleGraph b.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hbDist
        (by simpa [hvB] using hbSector.1)
  have hvalueC :
      k.circleGraph c.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hcDist
        (by simpa [hvC] using hcSector.2)
  have hgContinuous : Continuous g := by
    apply Submission.SectorJoinedGraph.continuous_joinAt
    · exact k.continuous_circleGraph c.1.1
    · exact k.continuous_circleGraph a.1.1
    · exact hvalueC.trans hvalueA.symm
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  have hvCoords :
      k.pointOfCoords u₀ (g u₀) = (v.1 : Plane) := by
    calc
      k.pointOfCoords u₀ (g u₀) =
          k.pointOfCoords
            (k.sweepCoord (v.1 : Plane))
            (k.crossCoord (v.1 : Plane)) := by
        rw [show g u₀ = k.circleGraph c.1.1 u₀ by
          simp [g, Submission.SectorJoinedGraph.joinAt]]
        rw [hvalueC]
      _ = (v.1 : Plane) :=
        k.pointOfCoords_sweepCoord_crossCoord _
  obtain ⟨aBand, haBand, bBand, hbBand, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k hgContinuous u₀ hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k g
          (Set.Ioo (u₀ - aBand) (u₀ + aBand))
          (Set.Ioo (-bBand) bBand) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxBall
  let leftBound :=
    max (u₀ - aBand) (k.sweepCoord c.1.2.1)
  let rightBound :=
    min (u₀ + aBand)
      (min (k.sweepCoord a.1.2.2)
        (k.sweepCoord b.1.2.2))
  have hleftBound : leftBound < u₀ := by
    apply max_lt
    · linarith
    · simpa [u₀, hvC] using hcSweep
  have hrightBound : u₀ < rightBound := by
    apply lt_min
    · linarith
    · apply lt_min
      · simpa [u₀, hvA] using haSweep
      · simpa [u₀, hvB] using hbSweep
  have hboxSmall :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo (-bBand) bBand) ⊆
        Metric.ball (v.1 : Plane) ε := by
    apply
      (Submission.SectorLocalSides.graphBand_mono
        k g ?_ (fun _ hz => hz)).trans hboxBall'
    intro u hu
    constructor
    · exact
        (le_max_left (u₀ - aBand)
          (k.sweepCoord c.1.2.1)).trans_lt hu.1
    · exact
        hu.2.trans_le (min_le_left _ _)
  obtain
      ⟨D, hDright, hlocalTwo,
        _hBelowBall, _hBetweenBall, _hAboveBall⟩ :=
    Submission.SectorCycleVertex.commonLeftEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        edFirst edSecond
        hFirstLeft hSecondLeft hkey
        rightBound hrightBound ε hε hlocalBall
  have hDleft : u₀ < D.coord := by
    simpa [u₀, a, hvA] using D.first_sweep_mem.1
  have hDcoord : D.coord ∈ Set.Ioo leftBound rightBound :=
    ⟨hleftBound.trans hDleft, hDright⟩
  let δ := min (bBand / 2) (D.samples.width / 2)
  have hδ : 0 < δ := by
    exact
      lt_min (by linarith [hbBand])
        (by linarith [D.samples.width_pos])
  have hδBand : δ < bBand := by
    exact (min_le_left _ _).trans_lt (by linarith [hbBand])
  have hδLocal : δ < D.samples.width := by
    exact (min_le_right _ _).trans_lt
      (by linarith [D.samples.width_pos])
  let uLeft := (leftBound + u₀) / 2
  have huLeft : uLeft ∈ Set.Ioo leftBound u₀ := by
    dsimp [uLeft]
    constructor <;> linarith [hleftBound]
  have huLeftArc :
      uLeft ∈
        Set.Ioo
          (k.sweepCoord c.1.2.1)
          (k.sweepCoord c.1.2.2) := by
    constructor
    · exact
        (le_max_right (u₀ - aBand)
          (k.sweepCoord c.1.2.1)).trans_lt huLeft.1
    · simpa [u₀, hvC] using huLeft.2
  let xLeft :=
    k.pointOfCoords uLeft (k.circleGraph c.1.1 uLeft)
  let xLeftUpper :=
    k.pointOfCoords uLeft (k.circleGraph c.1.1 uLeft + δ)
  let xRightUpper :=
    k.pointOfCoords D.coord (k.circleGraph a.1.1 D.coord + δ)
  have hxLeftFull :
      xLeft ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo (-bBand) bBand) := by
    constructor
    · simpa [xLeft] using
        (show uLeft ∈ Set.Ioo leftBound rightBound from
          ⟨huLeft.1, huLeft.2.trans hrightBound⟩)
    · simp only [xLeft, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      rw [show g uLeft = k.circleGraph c.1.1 uLeft by
        simp [g, Submission.SectorJoinedGraph.joinAt, huLeft.2.le]]
      exact ⟨by linarith [hbBand], by linarith [hbBand]⟩
  have hxLeftUpper :
      xLeftUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo 0 bBand) := by
    constructor
    · simpa [xLeftUpper] using
        (show uLeft ∈ Set.Ioo leftBound rightBound from
          ⟨huLeft.1, huLeft.2.trans hrightBound⟩)
    · simp only [xLeftUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      rw [show g uLeft = k.circleGraph c.1.1 uLeft by
        simp [g, Submission.SectorJoinedGraph.joinAt, huLeft.2.le]]
      exact ⟨by simpa using hδ, by simpa using hδBand⟩
  have hxRightUpper :
      xRightUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo 0 bBand) := by
    constructor
    · simpa [xRightUpper] using hDcoord
    · simp only [xRightUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      rw [show g D.coord = k.circleGraph a.1.1 D.coord by
        simp [g, Submission.SectorJoinedGraph.joinAt,
          not_le_of_gt hDleft]]
      exact ⟨by simpa using hδ, by simpa using hδBand⟩
  have hvertical :
      CurveSide S F hsupport hsimple T e xLeft ↔
        CurveSide S F hsupport hsimple T e xLeftUpper := by
    apply
      Submission.SectorLocalSides.boundedSide_iff_of_vertical_segment
        k r
          (by
            simpa [r] using
              Submission.FundamentalWalk.jordanCurve_continuous
                S F hsupport hsimple T e)
        uLeft
        (k.circleGraph c.1.1 uLeft)
        (k.circleGraph c.1.1 uLeft + δ)
    intro t htCurve
    have htSegment :
        (Path.segment
            (k.circleGraph c.1.1 uLeft)
            (k.circleGraph c.1.1 uLeft + δ)) t ∈
          Set.uIcc
            (k.circleGraph c.1.1 uLeft)
            (k.circleGraph c.1.1 uLeft + δ) := by
      apply segment_subset_uIcc (𝕜 := ℝ)
      rw [← Path.range_segment]
      exact ⟨t, rfl⟩
    have htFull :
        k.pointOfCoords uLeft
            ((Path.segment
              (k.circleGraph c.1.1 uLeft)
              (k.circleGraph c.1.1 uLeft + δ)) t) ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo leftBound rightBound)
              (Set.Ioo (-bBand) bBand) := by
      constructor
      · simpa using
          (show uLeft ∈ Set.Ioo leftBound rightBound from
            ⟨huLeft.1, huLeft.2.trans hrightBound⟩)
      · simp only [k.sweepCoord_pointOfCoords,
          k.crossCoord_pointOfCoords]
        rw [show g uLeft = k.circleGraph c.1.1 uLeft by
          simp [g, Submission.SectorJoinedGraph.joinAt, huLeft.2.le]]
        rcases Set.mem_uIcc.1 htSegment with htSegment | htSegment
        · constructor <;> linarith [hδBand]
        · constructor <;> linarith [hδBand]
    have htBall := hboxSmall htFull
    have htPaths := (hlocalBall _ htBall).1 htCurve
    rcases htPaths with htFirst | htSecond
    · have hsweep :=
        restrictedEdgePath_sweep_mem
          S F hsupport hsimple k hsector edFirst htFirst
      have : u₀ ≤ uLeft := by
        simpa [u₀, a, hvA] using hsweep.1
      linarith [huLeft.2]
    · have hsweep :=
        restrictedEdgePath_sweep_mem
          S F hsupport hsimple k hsector edSecond htSecond
      have : u₀ ≤ uLeft := by
        simpa [u₀, b, hvB] using hsweep.1
      linarith [huLeft.2]
  have hUpperOff :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo 0 bBand) ⊆
        (Set.range r)ᶜ := by
    intro x hx hxCurve
    have hxFull :
        x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo leftBound rightBound)
              (Set.Ioo (-bBand) bBand) :=
      ⟨hx.1, ⟨(by linarith [hx.2.1, hbBand]), hx.2.2⟩⟩
    have hxBall := hboxSmall hxFull
    by_cases hu : k.sweepCoord x ≤ u₀
    · have hxPaths :=
        (hlocalBall x hxBall).1 (by simpa [r] using hxCurve)
      rcases hxPaths with hxFirst | hxSecond
      · have hsweep :=
          restrictedEdgePath_sweep_mem
            S F hsupport hsimple k hsector edFirst hxFirst
        have huEq : k.sweepCoord x = u₀ := by
          apply le_antisymm hu
          simpa [u₀, a, hvA] using hsweep.1
        have hcross :=
          restrictedEdgePath_cross_eq
            S F hsupport hsimple k hsector edFirst hxFirst
        have hgEq : g u₀ = k.circleGraph a.1.1 u₀ := by
          simp [g, Submission.SectorJoinedGraph.joinAt,
            hvalueA, hvalueC]
        have hxGap := hx.2.1
        rw [hcross, huEq, hgEq] at hxGap
        linarith
      · have hsweep :=
          restrictedEdgePath_sweep_mem
            S F hsupport hsimple k hsector edSecond hxSecond
        have huEq : k.sweepCoord x = u₀ := by
          apply le_antisymm hu
          simpa [u₀, b, hvB] using hsweep.1
        have hcross :=
          restrictedEdgePath_cross_eq
            S F hsupport hsimple k hsector edSecond hxSecond
        have hgEq : g u₀ = k.circleGraph b.1.1 u₀ := by
          simp [g, Submission.SectorJoinedGraph.joinAt,
            hvalueB, hvalueC]
        have hxGap := hx.2.1
        rw [hcross, huEq, hgEq] at hxGap
        linarith
    · have hu' : u₀ < k.sweepCoord x := lt_of_not_ge hu
      have hxLocal :
          k.sweepCoord x ∈
            Set.Ioo u₀
              (min (k.sweepCoord a.1.2.2)
                (k.sweepCoord b.1.2.2)) := by
        constructor
        · exact hu'
        · exact
            hx.1.2.trans_le
              ((min_le_right _ _).trans (le_refl _))
      have hxGraphs :=
        (hlocalTwo x hxBall hxLocal).1
          (by simpa [r] using hxCurve)
      have hgEq :
          g (k.sweepCoord x) =
            k.circleGraph a.1.1 (k.sweepCoord x) := by
        simp [g, Submission.SectorJoinedGraph.joinAt,
          not_le_of_gt hu']
      rcases hxGraphs with hxSecond | hxFirst
      · have hkey' :
            Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edFirst v <
              Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edSecond v := by
          exact hkey
        have hedNe : edFirst ≠ edSecond := by
          intro hed
          have : Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edFirst v =
              Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edSecond v := by
            rw [hed]
          exact (ne_of_lt hkey') this
        have hgraphOrder :
            k.circleGraph b.1.1 (k.sweepCoord x) <
              k.circleGraph a.1.1 (k.sweepCoord x) := by
          apply
            Submission.SectorTangentOrder.circleGraph_second_lt_first_of_common_left
                S F hsupport hsimple k hsector hembedded
                  v hFirstLeft hSecondLeft hedNe hkey'
          have hLowerA :
              k.sweepCoord a.1.2.1 < k.sweepCoord x := by
            simpa [u₀, hvA] using hxLocal.1
          have hLowerB :
              k.sweepCoord b.1.2.1 < k.sweepCoord x := by
            simpa [u₀, hvB] using hxLocal.1
          exact ⟨max_lt hLowerA hLowerB, hxLocal.2⟩
        have hxGap := hx.2.1
        rw [hgEq] at hxGap
        linarith
      · have hxGap := hx.2.1
        rw [hgEq] at hxGap
        linarith
  have hjoined :
      CurveSide S F hsupport hsimple T e xLeftUpper ↔
        CurveSide S F hsupport hsimple T e xRightUpper := by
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
          k hgContinuous isPreconnected_Ioo isPreconnected_Ioo)
        hUpperOff hxLeftUpper hxRightUpper
  have hxRightLocal :
      xRightUpper ∈
        Submission.SectorLocalSides.graphBand
          k (k.circleGraph a.1.1)
          (Set.Ioo
            (D.coord - D.samples.radius)
            (D.coord + D.samples.radius))
          (Set.Ioo 0 D.samples.width) := by
    constructor
    · simp [xRightUpper, D.samples.radius_pos]
    · simp only [xRightUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      exact ⟨by simpa using hδ, by simpa using hδLocal⟩
  have hfixed :
      CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e edFirst v AFirst) ↔
        CurveSide S F hsupport hsimple T e xRightUpper := by
    have h :=
      Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
          S F hsupport hsimple k hsector hembedded T e edFirst
          AFirst.chartWidth_pos D.samples.width_pos
          AFirst.local_model D.samples.upper_model
          AFirst.upper_sweep_mem
          (by
            rw [show k.sweepCoord xRightUpper = D.coord by
              simp [xRightUpper]]
            exact D.first_sweep_mem)
          (Or.inl ⟨AFirst.upper_mem, hxRightLocal⟩)
    simpa [Submission.SectorDartSides.edgePrecedingSample,
      hFirstLeft] using h
  have hbranch :
      CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e xLeft := by
    simpa [xLeft, c] using
      hsample uLeft (by simpa [c] using huLeftArc)
  exact hbranch.trans (hvertical.trans (hjoined.trans hfixed.symm))

/-- Walk-edge specialization of the generic incoming outer relation. -/
theorem commonLeft_incoming_edge_outer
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
    (_hdSecond :
      dSecond.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hvMem : v ∈ ed.1.toFinset)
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
    CurveSide S F hsupport hsimple T e sample ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) := by
  simpa [Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.precedingSample, hdFirstFst] using
    commonLeft_incoming_three_edge_outer
      S F hsupport hsimple k hsector hembedded T e v
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst)
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond)
        ed sample
        (Submission.SectorDartSides.walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e dFirst hdFirst)
        hvMem hFirstLeft hSecondLeft hRight hsample
        (by
          simpa [Submission.SectorRotation.dartGermKey,
            hdFirstFst, hdSecondFst] using hkey)
        hballModel

/-- Forest-dart specialization of `commonLeft_incoming_edge_outer`. -/
theorem commonLeft_incoming_branch_outer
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
    (hRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) v)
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
    CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.branchSample
            S F hsupport hsimple T d) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.precedingSample
            S F hsupport hsimple k hsector hembedded T
              e dFirst hdFirst) := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  have hvMem : v ∈ ed.1.toFinset := by
    simp [ed, Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, Sym2.mem_iff, hdFst, - SimpleGraph.Dart.sym2Mk_fst_snd]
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
  exact
    commonLeft_incoming_edge_outer
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond ed
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d)
        hdFirstFst hdSecondFst hdFirst hdSecond hvMem
        hFirstLeft hSecondLeft hRight hsample hkey hballModel

include hsector hembedded in
/-- When both cycle germs arrive at a turning vertex from the left, every
outgoing third germ belongs to the outer Jordan gap. -/
theorem commonRight_outgoing_three_edge_outer
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (edFirst edSecond ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (ASecond :
      Submission.SectorDartSides.EdgeSideSamples
        S F hsupport hsimple k T e edSecond)
    (hvFirstMem : v ∈ edFirst.1.toFinset)
    (hvSecondMem : v ∈ edSecond.1.toFinset)
    (hFirstRight :
      ¬Submission.SectorRotation.IsLeft
        S F hsupport hsimple edFirst v)
    (hSecondRight :
      ¬Submission.SectorRotation.IsLeft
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
    CurveSide S F hsupport hsimple T e sample ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgeFollowingSample
            S F hsupport hsimple k T e edSecond v ASecond) := by
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edFirst
  let b :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple edSecond
  let c :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let u₀ := k.sweepCoord (v.1 : Plane)
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let g :=
    Submission.SectorJoinedGraph.joinAt
      u₀ (k.circleGraph b.1.1) (k.circleGraph c.1.1)
  have hvA : (v.1 : Plane) = a.1.2.2 := by
    simpa [a] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edFirst v hvFirstMem hFirstRight
  have hvB : (v.1 : Plane) = b.1.2.2 := by
    simpa [b] using
      Submission.SectorRotation.edgeWitness_right_of_not_left
        S F hsupport hsimple edSecond v hvSecondMem hSecondRight
  have hvC : (v.1 : Plane) = c.1.2.1 := by
    simpa [c, Submission.SectorRotation.IsLeft] using hLeft
  have haSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edFirst
  have hbSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector edSecond
  have hcSweep :=
    Submission.SectorRotation.edgeWitness_sweepCoord_left_lt_right
      S F hsupport hsimple k hsector ed
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edFirst
  have hbSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector edSecond
  have hcSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  have haDist : dist (v.1 : Plane) a.1.1 = 1 := by
    rw [hvA]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P a.2)).2.2
  have hbDist : dist (v.1 : Plane) b.1.1 = 1 := by
    rw [hvB]
    exact
      (Finset.mem_filter.1
        (arcWitness_right_mem_neighbors P b.2)).2.2
  have hcDist : dist (v.1 : Plane) c.1.1 = 1 := by
    rw [hvC]
    exact
      (Finset.mem_filter.1
        (arcWitness_left_mem_neighbors P c.2)).2.2
  have hvalueA :
      k.circleGraph a.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord haDist
        (by simpa [hvA] using haSector.2)
  have hvalueB :
      k.circleGraph b.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hbDist
        (by simpa [hvB] using hbSector.2)
  have hvalueC :
      k.circleGraph c.1.1 u₀ =
        k.crossCoord (v.1 : Plane) := by
    simpa [u₀] using
      k.circleGraph_sweepCoord_eq_crossCoord hcDist
        (by simpa [hvC] using hcSector.1)
  have hgContinuous : Continuous g := by
    apply Submission.SectorJoinedGraph.continuous_joinAt
    · exact k.continuous_circleGraph b.1.1
    · exact k.continuous_circleGraph c.1.1
    · exact hvalueB.trans hvalueC.symm
  obtain ⟨ε, hε, hlocalBall⟩ := hballModel
  have hvCoords :
      k.pointOfCoords u₀ (g u₀) = (v.1 : Plane) := by
    calc
      k.pointOfCoords u₀ (g u₀) =
          k.pointOfCoords
            (k.sweepCoord (v.1 : Plane))
            (k.crossCoord (v.1 : Plane)) := by
        rw [show g u₀ = k.circleGraph b.1.1 u₀ by
          simp [g, Submission.SectorJoinedGraph.joinAt]]
        rw [hvalueB]
      _ = (v.1 : Plane) :=
        k.pointOfCoords_sweepCoord_crossCoord _
  obtain ⟨aBand, haBand, bBand, hbBand, hboxBall⟩ :=
    Submission.SectorLocalSides.exists_graphBand_subset_ball
      k hgContinuous u₀ hε
  have hboxBall' :
      Submission.SectorLocalSides.graphBand
          k g
          (Set.Ioo (u₀ - aBand) (u₀ + aBand))
          (Set.Ioo (-bBand) bBand) ⊆
        Metric.ball (v.1 : Plane) ε := by
    simpa [hvCoords] using hboxBall
  let leftBound :=
    max (u₀ - aBand)
      (max (k.sweepCoord a.1.2.1)
        (k.sweepCoord b.1.2.1))
  let rightBound :=
    min (u₀ + aBand) (k.sweepCoord c.1.2.2)
  have hleftBound : leftBound < u₀ := by
    apply max_lt
    · linarith
    · apply max_lt
      · simpa [u₀, hvA] using haSweep
      · simpa [u₀, hvB] using hbSweep
  have hrightBound : u₀ < rightBound := by
    apply lt_min
    · linarith
    · simpa [u₀, hvC] using hcSweep
  have hboxSmall :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo (-bBand) bBand) ⊆
        Metric.ball (v.1 : Plane) ε := by
    apply
      (Submission.SectorLocalSides.graphBand_mono
        k g ?_ (fun _ hz => hz)).trans hboxBall'
    intro u hu
    constructor
    · exact
        (le_max_left (u₀ - aBand)
          (max (k.sweepCoord a.1.2.1)
            (k.sweepCoord b.1.2.1))).trans_lt hu.1
    · exact hu.2.trans_le (min_le_left _ _)
  obtain
      ⟨D, hDleft, hlocalTwo,
        _hBelowBall, _hBetweenBall, _hAboveBall⟩ :=
    Submission.SectorCycleVertex.commonRightEdgeSamples_nonempty_with_bound
      S F hsupport hsimple k hsector T hembedded e v
        edFirst edSecond hvFirstMem hvSecondMem
        hFirstRight hSecondRight hkey
        leftBound hleftBound ε hε hlocalBall
  have hDright : D.coord < u₀ := by
    simpa [u₀, a, hvA] using D.first_sweep_mem.2
  have hDcoord : D.coord ∈ Set.Ioo leftBound rightBound :=
    ⟨hDleft, hDright.trans hrightBound⟩
  let δ := min (bBand / 2) (D.samples.width / 2)
  have hδ : 0 < δ := by
    exact
      lt_min (by linarith [hbBand])
        (by linarith [D.samples.width_pos])
  have hδBand : δ < bBand := by
    exact (min_le_left _ _).trans_lt (by linarith [hbBand])
  have hδLocal : δ < D.samples.width := by
    exact (min_le_right _ _).trans_lt
      (by linarith [D.samples.width_pos])
  let uRight := (u₀ + rightBound) / 2
  have huRight : uRight ∈ Set.Ioo u₀ rightBound := by
    dsimp [uRight]
    constructor <;> linarith [hrightBound]
  have huRightArc :
      uRight ∈
        Set.Ioo
          (k.sweepCoord c.1.2.1)
          (k.sweepCoord c.1.2.2) := by
    constructor
    · simpa [u₀, hvC] using huRight.1
    · exact
        huRight.2.trans_le
          (min_le_right (u₀ + aBand)
            (k.sweepCoord c.1.2.2))
  let xLeftUpper :=
    k.pointOfCoords D.coord (k.circleGraph b.1.1 D.coord + δ)
  let xRight :=
    k.pointOfCoords uRight (k.circleGraph c.1.1 uRight)
  let xRightUpper :=
    k.pointOfCoords uRight (k.circleGraph c.1.1 uRight + δ)
  have hxLeftUpper :
      xLeftUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo 0 bBand) := by
    constructor
    · simpa [xLeftUpper] using hDcoord
    · simp only [xLeftUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      rw [show g D.coord = k.circleGraph b.1.1 D.coord by
        simp [g, Submission.SectorJoinedGraph.joinAt,
          hDright.le]]
      exact ⟨by simpa using hδ, by simpa using hδBand⟩
  have hxRightFull :
      xRight ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo (-bBand) bBand) := by
    constructor
    · simpa [xRight] using
        (show uRight ∈ Set.Ioo leftBound rightBound from
          ⟨hleftBound.trans huRight.1, huRight.2⟩)
    · simp only [xRight, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      rw [show g uRight = k.circleGraph c.1.1 uRight by
        simp [g, Submission.SectorJoinedGraph.joinAt,
          not_le_of_gt huRight.1]]
      exact ⟨by linarith [hbBand], by linarith [hbBand]⟩
  have hxRightUpper :
      xRightUpper ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo 0 bBand) := by
    constructor
    · simpa [xRightUpper] using
        (show uRight ∈ Set.Ioo leftBound rightBound from
          ⟨hleftBound.trans huRight.1, huRight.2⟩)
    · simp only [xRightUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      rw [show g uRight = k.circleGraph c.1.1 uRight by
        simp [g, Submission.SectorJoinedGraph.joinAt,
          not_le_of_gt huRight.1]]
      exact ⟨by simpa using hδ, by simpa using hδBand⟩
  have hvertical :
      CurveSide S F hsupport hsimple T e xRight ↔
        CurveSide S F hsupport hsimple T e xRightUpper := by
    apply
      Submission.SectorLocalSides.boundedSide_iff_of_vertical_segment
        k r
          (by
            simpa [r] using
              Submission.FundamentalWalk.jordanCurve_continuous
                S F hsupport hsimple T e)
        uRight
        (k.circleGraph c.1.1 uRight)
        (k.circleGraph c.1.1 uRight + δ)
    intro t htCurve
    have htSegment :
        (Path.segment
            (k.circleGraph c.1.1 uRight)
            (k.circleGraph c.1.1 uRight + δ)) t ∈
          Set.uIcc
            (k.circleGraph c.1.1 uRight)
            (k.circleGraph c.1.1 uRight + δ) := by
      apply segment_subset_uIcc (𝕜 := ℝ)
      rw [← Path.range_segment]
      exact ⟨t, rfl⟩
    have htFull :
        k.pointOfCoords uRight
            ((Path.segment
              (k.circleGraph c.1.1 uRight)
              (k.circleGraph c.1.1 uRight + δ)) t) ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo leftBound rightBound)
              (Set.Ioo (-bBand) bBand) := by
      constructor
      · simpa using
          (show uRight ∈ Set.Ioo leftBound rightBound from
            ⟨hleftBound.trans huRight.1, huRight.2⟩)
      · simp only [k.sweepCoord_pointOfCoords,
          k.crossCoord_pointOfCoords]
        rw [show g uRight = k.circleGraph c.1.1 uRight by
          simp [g, Submission.SectorJoinedGraph.joinAt,
            not_le_of_gt huRight.1]]
        rcases Set.mem_uIcc.1 htSegment with htSegment | htSegment
        · constructor <;> linarith [hδBand]
        · constructor <;> linarith [hδBand]
    have htBall := hboxSmall htFull
    have htPaths := (hlocalBall _ htBall).1 htCurve
    rcases htPaths with htFirst | htSecond
    · have hsweep :=
        restrictedEdgePath_sweep_mem
          S F hsupport hsimple k hsector edFirst htFirst
      have : uRight ≤ u₀ := by
        simpa [u₀, a, hvA] using hsweep.2
      linarith [huRight.1]
    · have hsweep :=
        restrictedEdgePath_sweep_mem
          S F hsupport hsimple k hsector edSecond htSecond
      have : uRight ≤ u₀ := by
        simpa [u₀, b, hvB] using hsweep.2
      linarith [huRight.1]
  have hUpperOff :
      Submission.SectorLocalSides.graphBand
          k g (Set.Ioo leftBound rightBound)
            (Set.Ioo 0 bBand) ⊆
        (Set.range r)ᶜ := by
    intro x hx hxCurve
    have hxFull :
        x ∈
          Submission.SectorLocalSides.graphBand
            k g (Set.Ioo leftBound rightBound)
              (Set.Ioo (-bBand) bBand) :=
      ⟨hx.1, ⟨(by linarith [hx.2.1, hbBand]), hx.2.2⟩⟩
    have hxBall := hboxSmall hxFull
    by_cases hu : u₀ ≤ k.sweepCoord x
    · have hxPaths :=
        (hlocalBall x hxBall).1 (by simpa [r] using hxCurve)
      rcases hxPaths with hxFirst | hxSecond
      · have hsweep :=
          restrictedEdgePath_sweep_mem
            S F hsupport hsimple k hsector edFirst hxFirst
        have huEq : k.sweepCoord x = u₀ := by
          apply le_antisymm
          · simpa [u₀, a, hvA] using hsweep.2
          · exact hu
        have hcross :=
          restrictedEdgePath_cross_eq
            S F hsupport hsimple k hsector edFirst hxFirst
        have hgEq : g u₀ = k.circleGraph a.1.1 u₀ := by
          simp [g, Submission.SectorJoinedGraph.joinAt,
            hvalueA, hvalueB]
        have hxGap := hx.2.1
        rw [hcross, huEq, hgEq] at hxGap
        linarith
      · have hsweep :=
          restrictedEdgePath_sweep_mem
            S F hsupport hsimple k hsector edSecond hxSecond
        have huEq : k.sweepCoord x = u₀ := by
          apply le_antisymm
          · simpa [u₀, b, hvB] using hsweep.2
          · exact hu
        have hcross :=
          restrictedEdgePath_cross_eq
            S F hsupport hsimple k hsector edSecond hxSecond
        have hgEq : g u₀ = k.circleGraph b.1.1 u₀ := by
          simp [g, Submission.SectorJoinedGraph.joinAt]
        have hxGap := hx.2.1
        rw [hcross, huEq, hgEq] at hxGap
        linarith
    · have hu' : k.sweepCoord x < u₀ := lt_of_not_ge hu
      have hxLocal :
          k.sweepCoord x ∈
            Set.Ioo
              (max (k.sweepCoord a.1.2.1)
                (k.sweepCoord b.1.2.1)) u₀ := by
        constructor
        · exact
            (le_max_right (u₀ - aBand)
              (max (k.sweepCoord a.1.2.1)
                (k.sweepCoord b.1.2.1))).trans_lt hx.1.1
        · exact hu'
      have hxGraphs :=
        (hlocalTwo x hxBall hxLocal).1
          (by simpa [r] using hxCurve)
      have hgEq :
          g (k.sweepCoord x) =
            k.circleGraph b.1.1 (k.sweepCoord x) := by
        simp [g, Submission.SectorJoinedGraph.joinAt, hu'.le]
      rcases hxGraphs with hxFirst | hxSecond
      · have hkey' :
            Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edFirst v <
              Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edSecond v := by
          exact hkey
        have hedNe : edFirst ≠ edSecond := by
          intro hed
          have : Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edFirst v =
              Submission.SectorRotation.edgeGermKey
                S F hsupport hsimple edSecond v := by
            rw [hed]
          exact (ne_of_lt hkey') this
        have hgraphOrder :
            k.circleGraph a.1.1 (k.sweepCoord x) <
              k.circleGraph b.1.1 (k.sweepCoord x) := by
          apply
            Submission.SectorTangentOrder.circleGraph_first_lt_second_of_common_right
                S F hsupport hsimple k hsector hembedded
                  v hvFirstMem hvSecondMem
                  hFirstRight hSecondRight hedNe hkey'
          have hUpperA :
              k.sweepCoord x < k.sweepCoord a.1.2.2 := by
            simpa [u₀, hvA] using hxLocal.2
          have hUpperB :
              k.sweepCoord x < k.sweepCoord b.1.2.2 := by
            simpa [u₀, hvB] using hxLocal.2
          exact ⟨hxLocal.1, lt_min hUpperA hUpperB⟩
        have hxGap := hx.2.1
        rw [hgEq] at hxGap
        linarith
      · have hxGap := hx.2.1
        rw [hgEq] at hxGap
        linarith
  have hjoined :
      CurveSide S F hsupport hsimple T e xLeftUpper ↔
        CurveSide S F hsupport hsimple T e xRightUpper := by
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
          k hgContinuous isPreconnected_Ioo isPreconnected_Ioo)
        hUpperOff hxLeftUpper hxRightUpper
  have hxLeftLocal :
      xLeftUpper ∈
        Submission.SectorLocalSides.graphBand
          k (k.circleGraph b.1.1)
          (Set.Ioo
            (D.coord - D.samples.radius)
            (D.coord + D.samples.radius))
          (Set.Ioo 0 D.samples.width) := by
    constructor
    · simp [xLeftUpper, D.samples.radius_pos]
    · simp only [xLeftUpper, k.sweepCoord_pointOfCoords,
        k.crossCoord_pointOfCoords]
      exact ⟨by simpa using hδ, by simpa using hδLocal⟩
  have hfixed :
      CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e edSecond v ASecond) ↔
        CurveSide S F hsupport hsimple T e xLeftUpper := by
    have h :=
      Submission.SectorEdgePropagation.same_boundedSide_of_same_edge_of_same_transverse_side
          S F hsupport hsimple k hsector hembedded T e edSecond
          ASecond.chartWidth_pos D.samples.width_pos
          ASecond.local_model D.samples.upper_model
          ASecond.upper_sweep_mem
          (by
            rw [show k.sweepCoord xLeftUpper = D.coord by
              simp [xLeftUpper]]
            exact D.second_sweep_mem)
          (Or.inl ⟨ASecond.upper_mem, hxLeftLocal⟩)
    simpa [Submission.SectorDartSides.edgeFollowingSample,
      hSecondRight] using h
  have hbranch :
      CurveSide S F hsupport hsimple T e sample ↔
        CurveSide S F hsupport hsimple T e xRight := by
    simpa [xRight, c] using
      hsample uRight (by simpa [c] using huRightArc)
  exact
    hbranch.trans
      (hvertical.trans (hjoined.symm.trans hfixed.symm))

/-- Walk-edge specialization of the generic outgoing outer relation. -/
theorem commonRight_outgoing_edge_outer
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond : T.graph.Dart)
    (ed :
      ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (sample : Plane)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (_hdFirst :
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
    CurveSide S F hsupport hsimple T e sample ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) := by
  simpa [Submission.SectorDartSides.edgeFollowingSample,
      Submission.SectorDartSides.followingSample, hdSecondFst] using
    commonRight_outgoing_three_edge_outer
      S F hsupport hsimple k hsector hembedded T e v
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dFirst)
        (Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T dSecond)
        ed sample
        (Submission.SectorDartSides.walkEdgeSideSamples
          S F hsupport hsimple k hsector hembedded T e dSecond hdSecond)
        (by
          simp [Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdFirstFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        (by
          simp [Submission.RestrictedDrawing.dartRestrictedEdge,
            SimpleGraph.Dart.edge, Sym2.mem_iff, hdSecondFst, - SimpleGraph.Dart.sym2Mk_fst_snd])
        hFirstRight hSecondRight hLeft hsample
        (by
          simpa [Submission.SectorRotation.dartGermKey,
            hdFirstFst, hdSecondFst] using hkey)
        hballModel

/-- Forest-dart specialization of `commonRight_outgoing_edge_outer`. -/
theorem commonRight_outgoing_branch_outer
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S) (dFirst dSecond d : T.graph.Dart)
    (hdFirstFst : dFirst.fst = v)
    (hdSecondFst : dSecond.fst = v)
    (_hdFst : d.fst = v)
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
    (hLeft :
      Submission.SectorRotation.IsLeft
        S F hsupport hsimple
          (Submission.RestrictedDrawing.dartRestrictedEdge
            S F hsupport T d) v)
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
    CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.branchSample
            S F hsupport hsimple T d) ↔
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.followingSample
            S F hsupport hsimple k hsector hembedded T
              e dSecond hdSecond) := by
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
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
  exact
    commonRight_outgoing_edge_outer
      S F hsupport hsimple k hsector hembedded T
        e v dFirst dSecond ed
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d)
        hdFirstFst hdSecondFst hdFirst hdSecond
        hFirstRight hSecondRight hLeft hsample hkey hballModel

end Submission.SectorOuterBranch
