import Submission.BoundarySide
import Submission.SectorPlanarity

namespace Submission.SectorSideCriterion

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A geometric realization of every split forest boundary by a
two-valued Jordan-side label.  The label is transported by the split
boundary step, its two cut anchors have opposite labels, and every
vertex-disjoint non-tree germ receives the label of the actual adjacent
open-arc sample. -/
def AllFundamentalBoundarySideLabels : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P)
    (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (k : SectorIndex)
    (hsector :
      F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
    (_hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)),
    let R :=
      Submission.SectorContour.rotationSystem
        S F hsupport hsimple k hsector T
    let _ : LinearOrder T.graph.Dart :=
      Submission.ForestContour.orbitLinearOrder R.boundaryStep
    let q :=
      Submission.SectorContour.cornerChord
        S F hsupport hsimple k hsector T e
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      ∃ L : Submission.BoundarySide.CutSideLabel
          R.boundaryStep q.lo q.hi,
        ∀ (f : ↥(Submission.PlanarSparsity.restrictedEdges
            S F hsupport \ T.graph.edgeFinset)),
          e ≠ f →
          (∀ v, v ∈ (e.1 : Sym2 ↥S) →
            v ∉ (f.1 : Sym2 ↥S)) →
          let first :=
            Submission.SectorCorners.firstCorner
              S F hsupport hsimple k hsector T f
          let second :=
            Submission.SectorCorners.secondCorner
              S F hsupport hsimple k hsector T f
          R.boundaryStep.SameCycle q.lo first →
          let pf :=
            Submission.RestrictedDrawing.restrictedEdgePath
              S F hsupport hsimple
                ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
          (L.side first ↔
              pf Submission.DrawingPaths.oneThird ∈
                Submission.JordanSignedDistance.boundedSide
                  (Set.range r)) ∧
            (L.side second ↔
              pf Submission.DrawingPaths.twoThirds ∈
                Submission.JordanSignedDistance.boundedSide
                  (Set.range r)) ∧
            (pf Submission.DrawingPaths.oneThird ∈
                Submission.JordanSignedDistance.boundedSide
                  (Set.range r) ↔
              pf Submission.DrawingPaths.twoThirds ∈
                Submission.JordanSignedDistance.boundedSide
                  (Set.range r))

/-- The exact local-to-global statement left for the geometric side
argument.  The half-open forest-contour interval cut out by `e` and the two
complementary sides of its fundamental Jordan curve must define the same
two-class partition of the endpoint germs of `f`.  This formulation is
insensitive to the arbitrary root used to linearize the cyclic forest
contour.  It is asserted only when the two chords start on that same
contour, which is the connected case used downstream.  The final
equivalence records the already proved fact that the open arc of `f` stays
on one Jordan side. -/
def AllFundamentalIntervalSideRealizations : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P)
    (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (k : SectorIndex)
    (hsector :
      F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
    (_hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)),
    e ≠ f →
    (∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) →
    let R :=
      Submission.SectorContour.rotationSystem
        S F hsupport hsimple k hsector T
    let _ : LinearOrder T.graph.Dart :=
      Submission.ForestContour.orbitLinearOrder R.boundaryStep
    let q :=
      Submission.SectorContour.cornerChord
        S F hsupport hsimple k hsector T e
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T f
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T f
    R.boundaryStep.SameCycle q.lo first →
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ r : Metric.sphere (0 : Plane) 1 → Plane,
      Continuous r ∧ Function.Injective r ∧
      (((q.lo < first ∧ first ≤ q.hi) ↔
          (q.lo < second ∧ second ≤ q.hi)) ↔
        (pf Submission.DrawingPaths.oneThird ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
          pf Submission.DrawingPaths.twoThirds ∈
            Submission.JordanSignedDistance.boundedSide (Set.range r))) ∧
      (pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
        pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide (Set.range r))

/-- A split-boundary side label supplies the root-independent interval/side
compatibility used by the contour argument. -/
lemma allFundamentalIntervalSideRealizations_of_boundarySideLabels
    (hlabels : AllFundamentalBoundarySideLabels) :
    AllFundamentalIntervalSideRealizations := by
  intro P S F hsupport hsimple k hsector hembedded
    T e f hef hdisjoint
  dsimp only
  intro hcontour
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  let q :=
    Submission.SectorContour.cornerChord
      S F hsupport hsimple k hsector T e
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  have hqFirst :
      R.boundaryStep.SameCycle q.lo first := by
    simpa [R, q, first] using hcontour
  obtain ⟨r, hr, hinj, L, hL⟩ :=
    hlabels P S F hsupport hsimple k hsector hembedded T e
  have hmatch := hL f hef hdisjoint hqFirst
  change
    (L.side first ↔
        pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r)) ∧
      (L.side second ↔
        pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r)) ∧
      (pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r) ↔
        pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range r)) at hmatch
  obtain ⟨hfirst, hsecond, hsame⟩ := hmatch
  have hfirstSecond :
      R.boundaryStep.SameCycle first second := by
    simpa [R, first, second] using
      Submission.SectorContour.boundaryStep_sameCycle_corners
        S F hsupport hsimple k hsector T f
  have hqSecond :
      R.boundaryStep.SameCycle q.lo second :=
    hqFirst.trans hfirstSecond
  have hqCycle :
      R.boundaryStep.SameCycle q.lo q.hi := by
    simpa [R, q] using
      Submission.SectorContour.boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T e
  have hside :
      L.side first ↔ L.side second :=
    hfirst.trans (hsame.trans hsecond.symm)
  have hsplit :=
    (L.sameCycle_iff_side_iff
      hqCycle hqFirst hqSecond q.lo_lt_hi).2 hside
  have hstatus :
      (q.lo < first ∧ first ≤ q.hi) ↔
        (q.lo < second ∧ second ≤ q.hi) :=
    Submission.ContourSplit.sameCycle_mul_swap_preserves_Ioc
      R.boundaryStep hqCycle hqFirst
        (by
          convert hsplit using 1)
        q.lo_lt_hi
  exact
    ⟨r, hr, hinj, iff_of_true hstatus hsame, hsame⟩

/-- Once the contour interval is identified with the Jordan side, the
second edge's connected open arc forces its two corners into one of the two
cycles obtained by splitting the forest contour at the first edge. -/
lemma allSplitCyclesSound_of_allFundamentalIntervalSideRealizations
    (hsides : AllFundamentalIntervalSideRealizations) :
    Submission.SectorPlanarity.AllSplitCyclesSound := by
  intro P S F hsupport hsimple k hsector hembedded
  let T :=
    Submission.PlanarSparsity.restrictedForest S F hsupport
  apply
    Submission.SectorContour.splitCycleSound_of_connected
      S F hsupport hsimple k hsector T
  intro e f hef hdisjoint hcontour
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  let q :=
    Submission.SectorContour.cornerChord
      S F hsupport hsimple k hsector T e
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  have hfirstSecond :
      R.boundaryStep.SameCycle first second :=
    Submission.SectorContour.boundaryStep_sameCycle_corners
      S F hsupport hsimple k hsector T f
  have hqCycle :
      R.boundaryStep.SameCycle q.lo q.hi := by
    simpa [R, q] using
      Submission.SectorContour.boundaryStep_sameCycle_cornerChord
        S F hsupport hsimple k hsector T e
  have hqFirst :
      R.boundaryStep.SameCycle q.lo first := by
    let qf :=
      Submission.SectorContour.cornerChord
        S F hsupport hsimple k hsector T f
    have hqQf :
        R.boundaryStep.SameCycle q.lo qf.lo := by
      simpa [R, q, qf] using hcontour
    have hqfFirst :
        R.boundaryStep.SameCycle qf.lo first := by
      by_cases h : first < second
      · have hEq : qf.lo = first := by
          simp [qf, Submission.SectorContour.cornerChord,
            R, first, second,
            Submission.ForestContour.chordOfPair, h]
        exact hEq.sameCycle _
      · have hEq : qf.lo = second := by
          simp [qf, Submission.SectorContour.cornerChord,
            R, first, second,
            Submission.ForestContour.chordOfPair, h]
        exact hEq.sameCycle _ |>.trans hfirstSecond.symm
    exact hqQf.trans hqfFirst
  obtain ⟨_r, _hr, _hinj, hclasses, hsameSide⟩ :=
    hsides P S F hsupport hsimple k hsector hembedded
      T e f hef hdisjoint hqFirst
  have hstatus :
      (q.lo < first ∧ first ≤ q.hi) ↔
        (q.lo < second ∧ second ≤ q.hi) :=
    hclasses.2 hsameSide
  have hsplitFirstSecond :=
    Submission.ContourSplit.sameCycle_mul_swap_of_same_interval_status
      R.boundaryStep hqCycle hqFirst
        (hqFirst.trans hfirstSecond)
        q.lo_lt_hi hstatus
  have hgoal :
      (Submission.SectorContour.splitBoundary
          S F hsupport hsimple k hsector T e).SameCycle
        first second := by
    unfold Submission.SectorContour.splitBoundary
    dsimp only
    convert hsplitFirstSecond using 1
  let qf :=
    Submission.SectorContour.cornerChord
      S F hsupport hsimple k hsector T f
  by_cases h : first < second
  · have hlo : qf.lo = first := by
      simp [qf, Submission.SectorContour.cornerChord,
        R, first, second,
        Submission.ForestContour.chordOfPair, h]
    have hhi : qf.hi = second := by
      simp [qf, Submission.SectorContour.cornerChord,
        R, first, second,
        Submission.ForestContour.chordOfPair, h]
    simpa [qf, hlo, hhi] using hgoal
  · have hlo : qf.lo = second := by
      simp [qf, Submission.SectorContour.cornerChord,
        R, first, second,
        Submission.ForestContour.chordOfPair, h]
    have hhi : qf.hi = first := by
      simp [qf, Submission.SectorContour.cornerChord,
        R, first, second,
        Submission.ForestContour.chordOfPair, h]
    simpa [qf, hlo, hhi] using hgoal.symm

/-- The numerical theorem follows from the local interval/side
realizations, with all sampling and arithmetic delegated to the checked
downstream layers. -/
theorem unit_distance_upper_bound_of_allFundamentalIntervalSideRealizations
    (hsides : AllFundamentalIntervalSideRealizations) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  exact
    Submission.SectorPlanarity.unit_distance_upper_bound_of_allSplitCyclesSound
      (allSplitCyclesSound_of_allFundamentalIntervalSideRealizations hsides)

/-- The transported Jordan-side label is the sole remaining geometric
input to the numerical theorem. -/
theorem unit_distance_upper_bound_of_allFundamentalBoundarySideLabels
    (hlabels : AllFundamentalBoundarySideLabels) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  exact
    unit_distance_upper_bound_of_allFundamentalIntervalSideRealizations
      (allFundamentalIntervalSideRealizations_of_boundarySideLabels
        hlabels)

end Submission.SectorSideCriterion
