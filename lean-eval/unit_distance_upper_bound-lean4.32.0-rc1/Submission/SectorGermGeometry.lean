import Submission.SectorBranchTransport
import Submission.SectorVerticalPath

namespace Submission.SectorGermGeometry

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

/-- A point vertically above a walk branch, with no second local branch
between it and the walk branch, has the side of the fixed upper sample. -/
theorem walkEdgeUpper_iff_graphPoint
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (u cThird : ℝ)
    (hu :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      u ∈ Set.Ioo
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2))
    (gOther : ℝ → ℝ)
    {v : Plane} {ε : ℝ}
    (hcycleBall :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      k.pointOfCoords u (k.circleGraph a.1.1 u) ∈
        Metric.ball v ε)
    (hthirdBall :
      k.pointOfCoords u cThird ∈ Metric.ball v ε)
    (hlocal :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      ∀ x ∈ Metric.ball v ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x) ∨
            k.crossCoord x = gOther (k.sweepCoord x)))
    (habove :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      k.circleGraph a.1.1 u < cThird)
    (hother :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      gOther u ≤ k.circleGraph a.1.1 u ∨
        cThird < gOther u) :
    let A :=
      Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd
    let xThird := k.pointOfCoords u cThird
    CurveSide S F hsupport hsimple T e A.upper ↔
      CurveSide S F hsupport hsimple T e xThird := by
  dsimp only at hu hcycleBall hlocal habove hother ⊢
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let g := k.circleGraph a.1.1
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let xCurve := k.pointOfCoords u (g u)
  let xThird := k.pointOfCoords u cThird
  obtain ⟨r', x₀, l, uChart, b, hr', _hcont, _hinj,
      _hlu, hb, hx₀, _hx₀Range, hx₀Full, hmodel⟩ :=
    Submission.SectorForestEdgeSides.exists_local_graph_model_at
      S F hsupport hsimple k hsector hembedded T e d hd u
        (by simpa [ed, a] using hu)
  subst r'
  have hx₀Eq : x₀ = xCurve := by
    simpa [xCurve, g, a, ed] using hx₀
  subst x₀
  have huChart : u ∈ Set.Ioo l uChart := by
    simpa [xCurve] using hx₀Full.1
  let gap := cThird - g u
  have hgap : 0 < gap := by
    simpa [gap, g, a, ed] using habove
  let δ := min (b / 2) (gap / 2)
  have hδ : 0 < δ := by
    exact lt_min (by linarith) (by linarith)
  have hδb : δ < b := (min_le_left _ _).trans_lt (by linarith)
  have hδgap : δ < gap :=
    (min_le_right _ _).trans_lt (by linarith)
  let τ := δ / gap
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [τ]
    constructor
    · exact div_pos hδ hgap
    · exact (div_lt_one hgap).2 hδgap
  let y : Plane := AffineMap.lineMap xCurve xThird τ
  have hySweep : k.sweepCoord y = u := by
    rw [show y = AffineMap.lineMap xCurve xThird τ by rfl,
      Submission.SectorVerticalPath.sweepCoord_lineMap]
    simp [xCurve, xThird]
  have hyCross : k.crossCoord y = g u + δ := by
    rw [show y = AffineMap.lineMap xCurve xThird τ by rfl,
      Submission.SectorVerticalPath.crossCoord_lineMap]
    simp only [xCurve, xThird, k.crossCoord_pointOfCoords]
    dsimp [τ, gap]
    rw [AffineMap.lineMap_apply_ring']
    have hgap' : cThird - g u ≠ 0 := by
      dsimp [gap] at hgap
      linarith
    field_simp [hgap']
    ring
  have hyBand :
      y ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l uChart) (Set.Ioo 0 b) := by
    constructor
    · simpa [hySweep] using huChart
    · rw [hyCross, hySweep]
      constructor <;> dsimp [g] <;> linarith
  have hfixed :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.walkEdgeSideSamples
            S F hsupport hsimple k hsector hembedded T
              e d hd).upper ↔
        CurveSide S F hsupport hsimple T e y := by
    exact
      Submission.SectorDartSides.walkEdgeUpper_iff_upperBand
        S F hsupport hsimple k hsector hembedded T
          e d hd
          (Submission.SectorDartSides.walkEdgeSideSamples
            S F hsupport hsimple k hsector hembedded T e d hd)
          hb
          (by simpa [g, a, ed, r] using hmodel)
          (by simpa [hySweep, a, ed] using hu)
          hyBand
  have hySegment :
      y ∈ segment ℝ xCurve xThird := by
    exact lineMap_mem_segment ℝ _ _ ⟨hτ.1.le, hτ.2.le⟩
  have hyBall : y ∈ Metric.ball v ε :=
    (convex_ball v ε).segment_subset
      (by simpa [xCurve, g, a, ed] using hcycleBall)
      (by simpa [xThird] using hthirdBall)
      hySegment
  have hyThird :
      CurveSide S F hsupport hsimple T e y ↔
        CurveSide S F hsupport hsimple T e xThird := by
    apply
      Submission.SectorVerticalPath.boundedSide_iff_of_vertical_segment
          k r
          (by
            simpa [r] using
              Submission.FundamentalWalk.jordanCurve_continuous
                S F hsupport hsimple T e)
          hyBall
          (by simpa [xThird] using hthirdBall)
          hySweep
          (by simp [xThird])
          (by simpa [g, a, ed, r] using hlocal)
    intro c hc
    have hyThirdOrder : k.crossCoord y ≤ k.crossCoord xThird := by
      rw [hyCross]
      simp only [xThird, k.crossCoord_pointOfCoords]
      dsimp [gap] at hδgap
      linarith
    rw [Set.uIcc_of_le hyThirdOrder] at hc
    constructor
    · intro hcg
      rw [hcg, hyCross] at hc
      have hcLower : g u + δ ≤ g u := by
        simpa [g, a, ed] using hc.1
      linarith
    · intro hcOther
      rcases hother with hother | hother
      · have hother' : gOther u ≤ g u := by
          simpa [g] using hother
        rw [hcOther, hyCross] at hc
        have hcLower : g u + δ ≤ gOther u := hc.1
        linarith
      · rw [hcOther] at hc
        simp only [xThird, k.crossCoord_pointOfCoords] at hc
        have hcUpper : gOther u ≤ cThird := hc.2
        linarith
  exact hfixed.trans hyThird

/-- A point vertically below a walk branch, with no second local branch
between it and the walk branch, has the side of the fixed lower sample. -/
theorem walkEdgeLower_iff_graphPoint
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (u cThird : ℝ)
    (hu :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      u ∈ Set.Ioo
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2))
    (gOther : ℝ → ℝ)
    {v : Plane} {ε : ℝ}
    (hcycleBall :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      k.pointOfCoords u (k.circleGraph a.1.1 u) ∈
        Metric.ball v ε)
    (hthirdBall :
      k.pointOfCoords u cThird ∈ Metric.ball v ε)
    (hlocal :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      ∀ x ∈ Metric.ball v ε,
        (x ∈
              Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e) ↔
          k.crossCoord x =
              k.circleGraph a.1.1 (k.sweepCoord x) ∨
            k.crossCoord x = gOther (k.sweepCoord x)))
    (hbelow :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      cThird < k.circleGraph a.1.1 u)
    (hother :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      k.circleGraph a.1.1 u ≤ gOther u ∨
        gOther u < cThird) :
    let A :=
      Submission.SectorDartSides.walkEdgeSideSamples
        S F hsupport hsimple k hsector hembedded T e d hd
    let xThird := k.pointOfCoords u cThird
    CurveSide S F hsupport hsimple T e A.lower ↔
      CurveSide S F hsupport hsimple T e xThird := by
  dsimp only at hu hcycleBall hlocal hbelow hother ⊢
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  let g := k.circleGraph a.1.1
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let xCurve := k.pointOfCoords u (g u)
  let xThird := k.pointOfCoords u cThird
  obtain ⟨r', x₀, l, uChart, b, hr', _hcont, _hinj,
      _hlu, hb, hx₀, _hx₀Range, hx₀Full, hmodel⟩ :=
    Submission.SectorForestEdgeSides.exists_local_graph_model_at
      S F hsupport hsimple k hsector hembedded T e d hd u
        (by simpa [ed, a] using hu)
  subst r'
  have hx₀Eq : x₀ = xCurve := by
    simpa [xCurve, g, a, ed] using hx₀
  subst x₀
  have huChart : u ∈ Set.Ioo l uChart := by
    simpa [xCurve] using hx₀Full.1
  let gap := g u - cThird
  have hgap : 0 < gap := by
    simpa [gap, g, a, ed] using hbelow
  let δ := min (b / 2) (gap / 2)
  have hδ : 0 < δ := by
    exact lt_min (by linarith) (by linarith)
  have hδb : δ < b := (min_le_left _ _).trans_lt (by linarith)
  have hδgap : δ < gap :=
    (min_le_right _ _).trans_lt (by linarith)
  let τ := δ / gap
  have hτ : τ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [τ]
    constructor
    · exact div_pos hδ hgap
    · exact (div_lt_one hgap).2 hδgap
  let y : Plane := AffineMap.lineMap xCurve xThird τ
  have hySweep : k.sweepCoord y = u := by
    rw [show y = AffineMap.lineMap xCurve xThird τ by rfl,
      Submission.SectorVerticalPath.sweepCoord_lineMap]
    simp [xCurve, xThird]
  have hyCross : k.crossCoord y = g u - δ := by
    rw [show y = AffineMap.lineMap xCurve xThird τ by rfl,
      Submission.SectorVerticalPath.crossCoord_lineMap]
    simp only [xCurve, xThird, k.crossCoord_pointOfCoords]
    dsimp [τ, gap]
    rw [AffineMap.lineMap_apply_ring']
    have hgap' : g u - cThird ≠ 0 := by
      dsimp [gap] at hgap
      linarith
    field_simp [hgap']
    ring
  have hyBand :
      y ∈
        Submission.SectorLocalSides.graphBand
          k g (Set.Ioo l uChart) (Set.Ioo (-b) 0) := by
    constructor
    · simpa [hySweep] using huChart
    · rw [hyCross, hySweep]
      constructor <;> dsimp [g] <;> linarith
  have hfixed :
      CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.walkEdgeSideSamples
            S F hsupport hsimple k hsector hembedded T
              e d hd).lower ↔
        CurveSide S F hsupport hsimple T e y := by
    exact
      Submission.SectorDartSides.walkEdgeLower_iff_lowerBand
        S F hsupport hsimple k hsector hembedded T
          e d hd
          (Submission.SectorDartSides.walkEdgeSideSamples
            S F hsupport hsimple k hsector hembedded T e d hd)
          hb
          (by simpa [g, a, ed, r] using hmodel)
          (by simpa [hySweep, a, ed] using hu)
          hyBand
  have hySegment :
      y ∈ segment ℝ xCurve xThird := by
    exact lineMap_mem_segment ℝ _ _ ⟨hτ.1.le, hτ.2.le⟩
  have hyBall : y ∈ Metric.ball v ε :=
    (convex_ball v ε).segment_subset
      (by simpa [xCurve, g, a, ed] using hcycleBall)
      (by simpa [xThird] using hthirdBall)
      hySegment
  have hyThird :
      CurveSide S F hsupport hsimple T e y ↔
        CurveSide S F hsupport hsimple T e xThird := by
    apply
      Submission.SectorVerticalPath.boundedSide_iff_of_vertical_segment
          k r
          (by
            simpa [r] using
              Submission.FundamentalWalk.jordanCurve_continuous
                S F hsupport hsimple T e)
          hyBall
          (by simpa [xThird] using hthirdBall)
          hySweep
          (by simp [xThird])
          (by simpa [g, a, ed, r] using hlocal)
    intro c hc
    have hthirdYOrder : k.crossCoord xThird ≤ k.crossCoord y := by
      rw [hyCross]
      simp only [xThird, k.crossCoord_pointOfCoords]
      dsimp [gap] at hδgap
      linarith
    rw [Set.uIcc_of_ge hthirdYOrder] at hc
    constructor
    · intro hcg
      rw [hcg, hyCross] at hc
      have hcUpper : g u ≤ g u - δ := by
        simpa [g, a, ed] using hc.2
      linarith
    · intro hcOther
      rcases hother with hother | hother
      · have hother' : g u ≤ gOther u := by
          simpa [g] using hother
        rw [hcOther, hyCross] at hc
        have hcUpper : gOther u ≤ g u - δ := hc.2
        linarith
      · rw [hcOther] at hc
        simp only [xThird, k.crossCoord_pointOfCoords] at hc
        have hcLower : cThird ≤ gOther u := hc.1
        linarith
  exact hfixed.trans hyThird

end Submission.SectorGermGeometry
