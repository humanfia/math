import Submission.SectorContour

namespace Submission.SectorPlanarity

open scoped Classical Finset
open Submission.ArcCrossings Submission.CircleArcs
  Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The geometric core of the fixed-sector argument: the actual tangent
rotation of an embedded monotone-arc forest puts vertex-disjoint non-tree
edges into nonalternating contour gaps. -/
def AllCornerChordsNoncrossing : Prop :=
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
      (Submission.PlanarSparsity.restrictedEdges S F hsupport)),
    letI : LinearOrder T.graph.Dart :=
      Submission.SectorContour.contourDartLinearOrder
        S F hsupport hsimple k hsector T
    ∀ (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)),
    e ≠ f →
    (∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) →
    ¬Submission.Noninterlacing.Crosses
      (Submission.SectorContour.cornerChord
        S F hsupport hsimple k hsector T e)
      (Submission.SectorContour.cornerChord
        S F hsupport hsimple k hsector T f)

/-- The uniform local-side assertion whose combinatorial consequences have
been isolated in `SectorContour`. -/
def AllSplitCyclesSound : Prop :=
  ∀ (P : Finset Plane) (S : Finset ↥P)
    (F : Finset (Sym2 ↥P))
    (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
    (hsimple : F ⊆ simpleArcEdgesInP P)
    (k : SectorIndex)
    (hsector :
      F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
    (_hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f)),
    Submission.SectorContour.SplitCycleSound
      S F hsupport hsimple k hsector
      (Submission.PlanarSparsity.restrictedForest S F hsupport)

/-- Corner nonalternation is exactly the geometric input needed by the
split-cycle formulation. -/
lemma allSplitCyclesSound_of_allCornerChordsNoncrossing
    (hnc : AllCornerChordsNoncrossing) :
    AllSplitCyclesSound := by
  intro P S F hsupport hsimple k hsector hembedded
  let T :=
    Submission.PlanarSparsity.restrictedForest S F hsupport
  apply
    Submission.SectorContour.splitCycleSound_of_connected
      S F hsupport hsimple k hsector T
  intro e f hef hdisjoint hsame
  apply
    Submission.SectorContour.sameCycle_splitBoundary_of_not_crosses
      S F hsupport hsimple k hsector T e f hdisjoint hsame
  exact
    hnc P S F hsupport hsimple k hsector hembedded T
      e f hef hdisjoint

/-- The split-cycle assertion supplies every embedded independent contour
certificate required by the fixed-sector sparsity reduction. -/
lemma hasEmbeddedIndependentContourCertificates
    (hsound : AllSplitCyclesSound) :
    Submission.PlanarSparsity.HasEmbeddedIndependentContourCertificates := by
  intro P S F k hsector hsupport hembedded
  have hsimple : F ⊆ simpleArcEdgesInP P := by
    intro e he
    exact
      ((Submission.SectorCombinatorics.mem_sectorEdgesInP_iff P k).1
        (hsector he)).choose
  let T :=
    Submission.PlanarSparsity.restrictedForest S F hsupport
  exact
    ⟨Submission.SectorContour.certificate
      S F hsupport hsimple k hsector T
      (hsound P S F hsupport hsimple k hsector hembedded)⟩

/-- The local-side assertion is the final input needed by the numerical
unit-distance theorem. -/
theorem unit_distance_upper_bound_of_allSplitCyclesSound
    (hsound : AllSplitCyclesSound) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  apply Submission.FinalBound.unit_distance_upper_bound_of_arcSparse
  apply Submission.PlanarSparsity.regularArcSparse_of_embeddedArcSparse
  apply
    Submission.PlanarSparsity.embeddedArcSparse_of_hasEmbeddedIndependentContourCertificates
  exact hasEmbeddedIndependentContourCertificates hsound

/-- The exact numerical theorem follows once the geometric corner chords of
the embedded sector drawing are known to be nonalternating. -/
theorem unit_distance_upper_bound_of_allCornerChordsNoncrossing
    (hnc : AllCornerChordsNoncrossing) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) :=
  unit_distance_upper_bound_of_allSplitCyclesSound
    (allSplitCyclesSound_of_allCornerChordsNoncrossing hnc)

end Submission.SectorPlanarity
