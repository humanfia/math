import Submission.SectorDartSides

namespace Submission.SectorBranchTransport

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
/-- A hanging forest edge represents one complementary Jordan side along
its whole strict sweep interior.  This converts its fixed midpoint sample
to the coordinate point used by the local tangent-order comparison. -/
theorem branchSample_iff_graphPoint
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (u : ℝ)
    (hu :
      let ed :=
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d
      let a :=
        Submission.SectorRotation.edgeWitness
          S F hsupport hsimple ed
      u ∈
        Set.Ioo
          (k.sweepCoord a.1.2.1)
          (k.sweepCoord a.1.2.2)) :
    let ed :=
      Submission.RestrictedDrawing.dartRestrictedEdge
        S F hsupport T d
    let a :=
      Submission.SectorRotation.edgeWitness
        S F hsupport hsimple ed
    CurveSide S F hsupport hsimple T e
        (Submission.SectorDartSides.branchSample
          S F hsupport hsimple T d) ↔
      CurveSide S F hsupport hsimple T e
        (k.pointOfCoords u (k.circleGraph a.1.1 u)) := by
  dsimp only at hu ⊢
  let ed :=
    Submission.RestrictedDrawing.dartRestrictedEdge
      S F hsupport T d
  let a :=
    Submission.SectorRotation.edgeWitness
      S F hsupport hsimple ed
  have haSector :=
    Submission.SectorRotation.edgeWitness_sector
      S F hsupport hsimple k hsector ed
  let uOpen :
      Set.Ioo
        (k.sweepCoord a.1.2.1)
        (k.sweepCoord a.1.2.2) :=
    ⟨u, by simpa [a, ed] using hu⟩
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
    · simp [x, uClosed]
    · simpa [x, uClosed] using
        Submission.SectorSweep.crossCoord_sweepGraph_eq_circleGraph
          P a.1 a.2 k haSector.1 haSector.2 uClosed
  have hxInterior : x ∈ arcInterior a.1 := by
    simpa [x, uOpen, uClosed] using
      Submission.SectorSweep.sweepGraph_mem_arcInterior
        P a.1 a.2 k haSector.1 haSector.2 uOpen
  have hxCarrier : x ∈ arcCarrier a.1 :=
    ⟨hxInterior.1, hxInterior.2.1.le, hxInterior.2.2.le⟩
  have hxEdgeRange :
      x ∈
        Set.range
          (Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple ed) := by
    rw [Submission.RestrictedDrawing.range_restrictedEdgePath]
    simpa [a, ed, Submission.SectorRotation.edgeWitness] using
      hxCarrier
  have hxDartRange :
      x ∈
        Set.range
          (Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d) := by
    rw [Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d]
    exact hxEdgeRange
  obtain ⟨t, ht⟩ := hxDartRange
  have hxNotP : x ∉ P :=
    Set.disjoint_left.1
      (arcInterior_disjoint_points P a.2) hxInterior
  have htZero : (t : ℝ) ≠ 0 := by
    intro hzero
    apply hxNotP
    have htZeroSub :
        t = (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
      Subtype.ext hzero
    rw [← ht, htZeroSub]
    simp
  have htOne : (t : ℝ) ≠ 1 := by
    intro hone
    apply hxNotP
    have htOneSub :
        t = (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) :=
      Subtype.ext hone
    rw [← ht, htOneSub]
    simp
  have htOpen : (t : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne t.2.1 (Ne.symm htZero),
      lt_of_le_of_ne t.2.2 htOne⟩
  have hside :=
    Submission.SectorDartSides.dartPath_iff_branchSample
      S F hsupport hsimple hembedded T e d hd t htOpen
  rw [← hxCoords, ← ht]
  exact hside.symm

end Submission.SectorBranchTransport
