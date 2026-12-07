import Submission.BranchSides
import Submission.SectorForestEdgeSides

namespace Submission.SectorBoundaryTransport

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- The Jordan-side label of a hanging forest dart, read at a fixed
strict-interior parameter.  The edge-not-on-cycle hypothesis in the
lemmas below makes this independent of the selected parameter. -/
def OffCycleDartSide
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart) : Prop :=
  Submission.RestrictedDrawing.dartPath
        S F hsupport hsimple T d
        Submission.DrawingPaths.oneThird ∈
    Submission.JordanSignedDistance.boundedSide
      (Set.range
        (Submission.FundamentalWalk.jordanCurve
          S F hsupport hsimple T e))

/-- Any strict-interior point of a hanging dart reads the same side
label. -/
lemma offCycleDartSide_iff_at
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (t : unitInterval) (ht : (t : ℝ) ∈ Set.Ioo 0 1) :
    OffCycleDartSide S F hsupport hsimple T e d ↔
      Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d t ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  exact
    Submission.FundamentalWalk.dartPath_interior_same_boundedSide_of_edge_not_mem
        S F hsupport hsimple T hembedded e d hd
        Submission.DrawingPaths.oneThird t
        (by norm_num [Submission.DrawingPaths.oneThird]) ht

/-- At a vertex outside the selected fundamental walk, the side label is
the same for every pair of incident hanging darts.  This is the
off-cycle vertex step in the eventual split-contour face label. -/
lemma offCycleDartSide_iff_of_common_vertex
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (d f : T.graph.Dart)
    (hdv : d.fst = v) (hfv : f.fst = v)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hf :
      f.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    OffCycleDartSide S F hsupport hsimple T e d ↔
      OffCycleDartSide S F hsupport hsimple T e f := by
  obtain ⟨td, tf, htd, htf, hsame⟩ :=
    Submission.BranchSides.exists_incident_dart_samples_same_side
      S F hsupport hsimple T hembedded e v hv d f hdv hfv
  exact
    (offCycleDartSide_iff_at
      S F hsupport hsimple T hembedded e d hd td htd).trans
      (hsame.trans
        (offCycleDartSide_iff_at
          S F hsupport hsimple T hembedded e f hf tf htf).symm)

/-- Reversing a hanging dart does not change its side label.  This is
proved without relying on a definitional formula for path reversal:
the reversed sample lies in the same edge carrier, and an open sample
cannot be an endpoint. -/
lemma offCycleDartSide_iff_symm
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (d : T.graph.Dart)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    OffCycleDartSide S F hsupport hsimple T e d ↔
      OffCycleDartSide S F hsupport hsimple T e d.symm := by
  let p :=
    Submission.RestrictedDrawing.dartPath
      S F hsupport hsimple T d
  let q :=
    Submission.RestrictedDrawing.dartPath
      S F hsupport hsimple T d.symm
  have hedge :
      Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d.symm =
        Submission.RestrictedDrawing.dartRestrictedEdge
          S F hsupport T d := by
    apply Subtype.ext
    simp [Submission.RestrictedDrawing.dartRestrictedEdge,
      SimpleGraph.Dart.edge, - SimpleGraph.Dart.sym2Mk_fst_snd]
    exact Or.inr rfl
  have hrange : Set.range q = Set.range p := by
    dsimp only [q, p]
    rw [
      Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d.symm,
      Submission.FundamentalWalk.range_dartPath_eq_restrictedEdgePath
        S F hsupport hsimple T d,
      hedge]
  have hqOpen :
      q Submission.DrawingPaths.oneThird ∉ P := by
    dsimp only [q]
    exact
      Submission.FundamentalWalk.dartPath_open_avoids_points
        S F hsupport hsimple T d.symm
          Submission.DrawingPaths.oneThird
          (by norm_num [Submission.DrawingPaths.oneThird])
  have hqRange :
      q Submission.DrawingPaths.oneThird ∈ Set.range p := by
    rw [← hrange]
    exact ⟨Submission.DrawingPaths.oneThird, rfl⟩
  obtain ⟨t, ht⟩ := hqRange
  have htZero : (t : ℝ) ≠ 0 := by
    intro htZero
    have htZero' : t = 0 := Subtype.ext htZero
    apply hqOpen
    rw [← ht, htZero']
    simp [p, d.fst.1.2]
  have htOne : (t : ℝ) ≠ 1 := by
    intro htOne
    have htOne' : t = 1 := Subtype.ext htOne
    apply hqOpen
    rw [← ht, htOne']
    simp [p, d.snd.1.2]
  have htInterior : (t : ℝ) ∈ Set.Ioo 0 1 := by
    constructor
    · exact lt_of_le_of_ne t.2.1 htZero.symm
    · exact lt_of_le_of_ne t.2.2 htOne
  change
    p Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
      q Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))
  rw [← ht]
  exact
    Submission.FundamentalWalk.dartPath_interior_same_boundedSide_of_edge_not_mem
        S F hsupport hsimple T hembedded e d hd
        Submission.DrawingPaths.oneThird t
        (by norm_num [Submission.DrawingPaths.oneThird]) htInterior

/-- A contour step through a vertex away from the fundamental walk
preserves the hanging-edge side label. -/
lemma offCycleDartSide_iff_boundaryStep
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (d : T.graph.Dart)
    (hv :
      d.snd ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hd :
      d.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges)
    (hnext :
      (R.boundaryStep d).edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges) :
    OffCycleDartSide S F hsupport hsimple T e d ↔
      OffCycleDartSide S F hsupport hsimple T e
        (R.boundaryStep d) := by
  have hsymm :
      d.symm.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    simpa using hd
  exact
    (offCycleDartSide_iff_symm
      S F hsupport hsimple T hembedded e d hd).trans
      (offCycleDartSide_iff_of_common_vertex
        S F hsupport hsimple T hembedded e d.snd
        hv d.symm (R.boundaryStep d) rfl
        (R.boundaryStep_fst d) hsymm hnext)

end Submission.SectorBoundaryTransport
