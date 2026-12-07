import Submission.SectorDartSides
import Submission.SectorSideCriterion

namespace Submission.SectorBoundaryAssembly

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The Jordan-side label of the corner immediately preceding a forest
boundary corner.  This shift is what makes a split boundary step expose the
unsifted corner reached after the step. -/
def shiftedCornerSide
    {P : Finset Plane} (S : Finset ↥P)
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
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (x : T.graph.Dart) : Prop :=
  Submission.SectorDartSides.cornerSide
    S F hsupport hsimple k hsector hembedded T e
      (R.boundaryStep.symm x)

/-- The exact transport law needed to turn the predecessor-indexed
geometric corner label into a label on the two cycles of the cut forest
boundary. -/
def AllFundamentalShiftedCornerTransports : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P)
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
    let side :=
      shiftedCornerSide
        S F hsupport hsimple k hsector hembedded T e R
    (∀ x,
        side x ↔
          Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e
              (Equiv.swap q.lo q.hi x)) ∧
      (side q.lo ↔ ¬side q.hi)

/-- The second local input identifies the shifted contour corner selected by
each non-tree germ with the Jordan side of the represented open arc. -/
def AllFundamentalCornerMatches : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P)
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
    (shiftedCornerSide
          S F hsupport hsimple k hsector hembedded T e R first ↔
        pf Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) ∧
      (shiftedCornerSide
          S F hsupport hsimple k hsector hembedded T e R second ↔
        pf Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)))

/-- The two concrete local statements assemble into the transported
boundary-side certificate consumed by `SectorSideCriterion`. -/
lemma allFundamentalBoundarySideLabels_of_corner_data
    (htransport : AllFundamentalShiftedCornerTransports)
    (hmatches : AllFundamentalCornerMatches) :
    Submission.SectorSideCriterion.AllFundamentalBoundarySideLabels := by
  intro P S F hsupport hsimple k hsector hembedded T e
  dsimp only
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
  letI : LinearOrder T.graph.Dart :=
    Submission.ForestContour.orbitLinearOrder R.boundaryStep
  let q :=
    Submission.SectorContour.cornerChord
      S F hsupport hsimple k hsector T e
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  let side : T.graph.Dart → Prop :=
    shiftedCornerSide
      S F hsupport hsimple k hsector hembedded T e R
  have hcorner :=
    htransport P S F hsupport hsimple k hsector hembedded T e
  let L :
      Submission.BoundarySide.CutSideLabel
        R.boundaryStep q.lo q.hi :=
    { side := side
      step := by
        intro x
        have hx := hcorner.1 x
        simp only [side, shiftedCornerSide, Equiv.Perm.mul_apply,
          Equiv.symm_apply_apply]
        convert hx using 1
        · rfl
        · by_cases hlo : x = q.lo
          · simp [q, hlo]
          · by_cases hhi : x = q.hi
            · simp [q, hhi]
            · simp only [Equiv.swap_apply_def]
              dsimp only [q] at hlo hhi ⊢
              simp [hlo, hhi]
      anchors_opposite := by
        simpa [side, q, R] using hcorner.2 }
  refine
    ⟨r,
      Submission.FundamentalWalk.jordanCurve_continuous
        S F hsupport hsimple T e,
      Submission.FundamentalWalk.jordanCurve_injective
        S F hsupport hsimple T hembedded e,
      L, ?_⟩
  intro f hef hdisjoint hcontour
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
  have hmatch :=
    hmatches P S F hsupport hsimple k hsector hembedded
      T e f hef hdisjoint hcontour
  have hsame :=
    Submission.FundamentalWalk.middleThird_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
  rcases hmatch with ⟨hfirstMatch, hsecondMatch⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [L, side, R, q, r, first, pf] using hfirstMatch
  · simpa [L, side, R, q, r, second, pf] using hsecondMatch
  · simpa [r, pf] using hsame

/-- Consequently the two local corner statements imply the numerical
unit-distance theorem. -/
theorem unit_distance_upper_bound_of_corner_data
    (htransport : AllFundamentalShiftedCornerTransports)
    (hmatches : AllFundamentalCornerMatches) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  exact
    Submission.SectorSideCriterion.unit_distance_upper_bound_of_allFundamentalBoundarySideLabels
        (allFundamentalBoundarySideLabels_of_corner_data
          htransport hmatches)

end Submission.SectorBoundaryAssembly
