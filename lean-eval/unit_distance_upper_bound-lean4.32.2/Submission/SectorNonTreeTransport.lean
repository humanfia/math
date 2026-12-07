import Submission.SectorEndpointOrder
import Submission.SectorSweep

namespace Submission.SectorNonTreeTransport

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

include hsector hembedded

private abbrev CurveSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (x : Plane) : Prop :=
  x ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

/-- Every strict sweep graph point of a second non-tree edge has the same
Jordan-side label as its fixed one-third sample. -/
theorem oneThird_iff_graphPoint
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (u : ℝ)
    (hu :
      let ff :=
        Submission.SectorCorners.nonTreeEdge S F hsupport T f
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ff
      u ∈
        Set.Ioo
          (k.sweepCoord a.1.2.1)
          (k.sweepCoord a.1.2.2)) :
    let ff :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T f
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ff
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple ff
    CurveSide S F hsupport hsimple T e
        (pf Submission.DrawingPaths.oneThird) ↔
      CurveSide S F hsupport hsimple T e
        (k.pointOfCoords u (k.circleGraph a.1.1 u)) := by
  dsimp only at hu ⊢
  let ff :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T f
  have hff :
      ff =
        (⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩ :
          ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport)) := by
    apply Subtype.ext
    rfl
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ff
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple ff
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ff
  let uOpen :
      Set.Ioo
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2) :=
    ⟨u, by simpa [a, ff] using hu⟩
  let uClosed :
      Set.Icc
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2) :=
    ⟨u, uOpen.2.1.le, uOpen.2.2.le⟩
  let x :=
    Submission.SectorSweep.sweepGraph
      P a.1 a.2 k haSector.1 haSector.2 uClosed
  have hxCoords :
      x = k.pointOfCoords u (k.circleGraph a.1.1 u) := by
    apply k.sweepCoord_crossCoord_injective
    apply Prod.ext
    · simp [x, uClosed,
        Submission.SectorSweep.sweepCoord_sweepGraph]
    · simpa [x, uClosed] using
        Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph
          P a.1 a.2 k haSector.1 haSector.2 uClosed
  have hxInterior : x ∈ arcInterior a.1 := by
    simpa [x, uOpen, uClosed] using
      Submission.SectorSweep.sweepGraph_mem_arcInterior
        P a.1 a.2 k haSector.1 haSector.2 uOpen
  have hxCarrier : x ∈ arcCarrier a.1 :=
    ⟨hxInterior.1, hxInterior.2.1.le, hxInterior.2.2.le⟩
  have hxRange : x ∈ Set.range pf := by
    change x ∈
      Set.range
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple ff)
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
    simpa [a, ff, Submission.SectorRotation.edgeWitness] using
      hxCarrier
  obtain ⟨t, ht⟩ := hxRange
  have hxNotP : x ∉ P :=
    Set.disjoint_left.1
      (arcInterior_disjoint_points P a.2) hxInterior
  have htZero : (t : ℝ) ≠ 0 := by
    intro hzero
    have htZero' : t = 0 := Subtype.ext hzero
    apply hxNotP
    rw [← ht, htZero']
    simp [pf, ff.1.out.1.1.2]
  have htOne : (t : ℝ) ≠ 1 := by
    intro hone
    have htOne' : t = 1 := Subtype.ext hone
    apply hxNotP
    rw [← ht, htOne']
    simp [pf, ff.1.out.2.1.2]
  have htOpen : (t : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne t.2.1 (Ne.symm htZero),
      lt_of_le_of_ne t.2.2 htOne⟩
  have hside :=
    Submission.FundamentalWalk.open_edge_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
        Submission.DrawingPaths.oneThird t
        (by norm_num [Submission.DrawingPaths.oneThird]) htOpen
  rw [← hxCoords, ← ht]
  change
    CurveSide S F hsupport hsimple T e
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ff Submission.DrawingPaths.oneThird) ↔
      CurveSide S F hsupport hsimple T e
        (Submission.RestrictedDrawing.restrictedEdgePath
          S F hsupport hsimple ff t)
  rw [hff]
  exact hside

end Submission.SectorNonTreeTransport
