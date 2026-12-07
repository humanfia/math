import Submission.FundamentalWalk
import Submission.SectorCorners
import Submission.SectorLocalSides

namespace Submission.BranchSides

open scoped Classical Finset
open Submission.CircleArcs

abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {P : Finset Plane} (S : Finset ↥P)
  (F : Finset (Sym2 ↥P))
  (hsupport : ∀ e ∈ F, e.toFinset ⊆ S)
  (hsimple : F ⊆ simpleArcEdgesInP P)
  (T : Submission.SpanningForest.Selection ↥S
    (Submission.PlanarSparsity.restrictedEdges S F hsupport))

/-- A forest vertex outside the selected fundamental walk has a whole
metric neighborhood disjoint from the fundamental Jordan curve. -/
lemma exists_vertex_ball_subset_compl
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    ∃ ε > 0,
      Metric.ball (v.1 : Plane) ε ⊆
        (Set.range
          (Submission.FundamentalWalk.jordanCurve
            S F hsupport hsimple T e))ᶜ := by
  let r :=
    Submission.FundamentalWalk.jordanCurve
      S F hsupport hsimple T e
  have hvr : (v.1 : Plane) ∉ Set.range r := by
    simpa [r] using
      Submission.FundamentalWalk.point_not_mem_jordanCurve_of_not_mem_support
          S F hsupport hsimple T e v hv
  have hopen : IsOpen (Set.range r)ᶜ :=
    (isCompact_range
      (Submission.FundamentalWalk.jordanCurve_continuous
        S F hsupport hsimple T e)).isClosed.isOpen_compl
  exact Metric.isOpen_iff.1 hopen (v.1 : Plane) hvr

/-- Consequently all points in a sufficiently small neighborhood of an
off-cycle forest vertex have the same bounded-side status. -/
theorem exists_vertex_side_neighborhood
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (v : ↥S)
    (hv :
      v ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    ∃ ε > 0,
      ∀ {x y : Plane},
        x ∈ Metric.ball (v.1 : Plane) ε →
        y ∈ Metric.ball (v.1 : Plane) ε →
        (x ∈
              Submission.JordanSignedDistance.boundedSide
                (Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e)) ↔
          y ∈
              Submission.JordanSignedDistance.boundedSide
                (Set.range
                  (Submission.FundamentalWalk.jordanCurve
                    S F hsupport hsimple T e))) := by
  obtain ⟨ε, hε, hball⟩ :=
    exists_vertex_ball_subset_compl
      S F hsupport hsimple T e v hv
  refine ⟨ε, hε, ?_⟩
  intro x y hx hy
  exact
    Submission.SectorLocalSides.boundedSide_iff_of_mem_preconnected
      (Submission.FundamentalWalk.jordanCurve
        S F hsupport hsimple T e)
      (Submission.FundamentalWalk.jordanCurve_continuous
        S F hsupport hsimple T e)
      (Submission.FundamentalWalk.jordanCurve_injective
        S F hsupport hsimple T hembedded e)
      (convex_ball (v.1 : Plane) ε).isPreconnected hball hx hy

private lemma exists_open_path_sample_mem_ball_source
    {x y : Plane} (p : Path x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : unitInterval,
      (t : ℝ) ∈ Set.Ioo 0 1 ∧
      p t ∈ Metric.ball x ε := by
  have hopen :
      IsOpen (p ⁻¹' Metric.ball x ε) :=
    Metric.isOpen_ball.preimage p.continuous
  have hzero :
      (0 : unitInterval) ∈ p ⁻¹' Metric.ball x ε := by
    change p 0 ∈ Metric.ball x ε
    simpa using (Metric.mem_ball_self hε : x ∈ Metric.ball x ε)
  obtain ⟨δ, hδ, hδsub⟩ :=
    Metric.isOpen_iff.1 hopen (0 : unitInterval) hzero
  let τ : ℝ := min (δ / 2) (1 / 2)
  have hτpos : 0 < τ := by
    exact lt_min (by linarith) (by norm_num)
  have hτone : τ < 1 := by
    exact (min_le_right _ _).trans_lt (by norm_num)
  let t : unitInterval :=
    ⟨τ, hτpos.le, hτone.le⟩
  refine ⟨t, ⟨hτpos, hτone⟩, hδsub ?_⟩
  change dist τ 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_pos hτpos]
  exact (min_le_left _ _).trans_lt (by linarith)

private lemma exists_open_path_sample_mem_ball_target
    {x y : Plane} (p : Path x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : unitInterval,
      (t : ℝ) ∈ Set.Ioo 0 1 ∧
      p t ∈ Metric.ball y ε := by
  obtain ⟨s, hs, hps⟩ :=
    exists_open_path_sample_mem_ball_source p.symm hε
  let t : unitInterval := unitInterval.symm s
  refine ⟨t, ?_, ?_⟩
  · change (1 - (s : ℝ)) ∈ Set.Ioo 0 1
    constructor <;> linarith [hs.1, hs.2]
  · simpa [t, Path.symm, Function.comp_apply] using hps

/-- Every oriented forest edge has a strict-interior sample arbitrarily
close to its source vertex. -/
lemma exists_open_dart_sample_mem_ball
    (d : T.graph.Dart) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : unitInterval,
      (t : ℝ) ∈ Set.Ioo 0 1 ∧
      Submission.RestrictedDrawing.dartPath
          S F hsupport hsimple T d t ∈
        Metric.ball (d.fst.1 : Plane) ε := by
  exact
    exists_open_path_sample_mem_ball_source
      (Submission.RestrictedDrawing.dartPath
        S F hsupport hsimple T d) hε

/-- The restricted path of a non-tree edge has strict-interior samples
arbitrarily close to both represented endpoints. -/
lemma exists_open_nonTree_samples_near_endpoints
    (f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    {ε : ℝ} (hε : 0 < ε) :
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ s t : unitInterval,
      (s : ℝ) ∈ Set.Ioo 0 1 ∧
      (t : ℝ) ∈ Set.Ioo 0 1 ∧
      pf s ∈ Metric.ball (f.1.out.1.1 : Plane) ε ∧
      pf t ∈ Metric.ball (f.1.out.2.1 : Plane) ε := by
  dsimp only
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨s, hs, hsBall⟩ :=
    exists_open_path_sample_mem_ball_source pf hε
  obtain ⟨t, ht, htBall⟩ :=
    exists_open_path_sample_mem_ball_target pf hε
  exact ⟨s, t, hs, ht, hsBall, htBall⟩

/-- Near an off-cycle vertex, strict-interior samples of any two incident
forest darts lie on the same side of the fundamental Jordan curve. -/
theorem exists_incident_dart_samples_same_side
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
    (hdv : d.fst = v) (hfv : f.fst = v) :
    ∃ td tf : unitInterval,
      (td : ℝ) ∈ Set.Ioo 0 1 ∧
      (tf : ℝ) ∈ Set.Ioo 0 1 ∧
      (Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T d td ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T f tf ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  obtain ⟨ε, hε, hside⟩ :=
    exists_vertex_side_neighborhood
      S F hsupport hsimple T hembedded e v hv
  obtain ⟨td, htdOpen, htdBall⟩ :=
    exists_open_dart_sample_mem_ball
      S F hsupport hsimple T d hε
  obtain ⟨tf, htfOpen, htfBall⟩ :=
    exists_open_dart_sample_mem_ball
      S F hsupport hsimple T f hε
  refine ⟨td, tf, htdOpen, htfOpen, ?_⟩
  apply hside
  · simpa [hdv] using htdBall
  · simpa [hfv] using htfBall

/-- At an off-walk first endpoint, the fixed one-third sample of a
non-tree edge has the same side label as an open sample of its selected
first contour-corner dart. -/
theorem exists_first_corner_sample_matching_of_endpoint_not_mem_support
    (k : Submission.SectorGeometry.SectorIndex)
    (hsector :
      F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hfirst :
      f.1.out.1 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ tFirst : unitInterval,
      (tFirst : ℝ) ∈ Set.Ioo 0 1 ∧
      (pf Submission.DrawingPaths.oneThird ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T first tFirst ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  dsimp only
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨ε, hε, hside⟩ :=
    exists_vertex_side_neighborhood
      S F hsupport hsimple T hembedded e f.1.out.1 hfirst
  obtain ⟨s, hs, hsBall⟩ :=
    exists_open_path_sample_mem_ball_source pf hε
  obtain ⟨tFirst, htFirst, htFirstBall⟩ :=
    exists_open_dart_sample_mem_ball
      S F hsupport hsimple T first hε
  have hlocal :
      pf s ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T first tFirst ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) := by
    apply hside
    · exact hsBall
    · simpa [first,
        Submission.SectorCorners.firstCorner_fst] using
          htFirstBall
  have hsOne :=
    Submission.FundamentalWalk.open_edge_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
        s Submission.DrawingPaths.oneThird hs
        (by norm_num [Submission.DrawingPaths.oneThird])
  exact ⟨tFirst, htFirst, hsOne.symm.trans hlocal⟩

/-- The corresponding one-endpoint statement at the target end of the
non-tree edge. -/
theorem exists_second_corner_sample_matching_of_endpoint_not_mem_support
    (k : Submission.SectorGeometry.SectorIndex)
    (hsector :
      F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hsecond :
      f.1.out.2 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    ∃ tSecond : unitInterval,
      (tSecond : ℝ) ∈ Set.Ioo 0 1 ∧
      (pf Submission.DrawingPaths.twoThirds ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T second tSecond ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  dsimp only
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  let pf :=
    Submission.RestrictedDrawing.restrictedEdgePath
      S F hsupport hsimple
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
  obtain ⟨ε, hε, hside⟩ :=
    exists_vertex_side_neighborhood
      S F hsupport hsimple T hembedded e f.1.out.2 hsecond
  obtain ⟨t, ht, htBall⟩ :=
    exists_open_path_sample_mem_ball_target pf hε
  obtain ⟨tSecond, htSecond, htSecondBall⟩ :=
    exists_open_dart_sample_mem_ball
      S F hsupport hsimple T second hε
  have hlocal :
      pf t ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T second tSecond ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) := by
    apply hside
    · exact htBall
    · simpa [second,
        Submission.SectorCorners.secondCorner_fst] using
          htSecondBall
  have htTwo :=
    Submission.FundamentalWalk.open_edge_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
        t Submission.DrawingPaths.twoThirds ht
        (by norm_num [Submission.DrawingPaths.twoThirds])
  exact ⟨tSecond, htSecond, htTwo.symm.trans hlocal⟩

/-- If both endpoints of another non-tree edge are off the fundamental
walk, its two fixed interior samples have the same Jordan-side labels as
strict-interior samples of the two selected contour-corner darts. -/
theorem exists_corner_samples_matching_of_endpoints_not_mem_support
    (k : Submission.SectorGeometry.SectorIndex)
    (hsector :
      F ⊆ Submission.SectorCombinatorics.sectorEdgesInP P k)
    (hembedded : ∀ e ∈ F, ∀ f ∈ F, e ≠ f →
      Disjoint (chosenArcInterior P e) (chosenArcInterior P f))
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hfirst :
      f.1.out.1 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hsecond :
      f.1.out.2 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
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
    ∃ tFirst tSecond : unitInterval,
      (tFirst : ℝ) ∈ Set.Ioo 0 1 ∧
      (tSecond : ℝ) ∈ Set.Ioo 0 1 ∧
      (pf Submission.DrawingPaths.oneThird ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T first tFirst ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) ∧
      (pf Submission.DrawingPaths.twoThirds ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T second tSecond ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e))) := by
  dsimp only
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
  obtain ⟨εFirst, hεFirst, hsideFirst⟩ :=
    exists_vertex_side_neighborhood
      S F hsupport hsimple T hembedded e f.1.out.1 hfirst
  obtain ⟨εSecond, hεSecond, hsideSecond⟩ :=
    exists_vertex_side_neighborhood
      S F hsupport hsimple T hembedded e f.1.out.2 hsecond
  obtain ⟨s, hs, hsBall⟩ :=
    exists_open_path_sample_mem_ball_source pf hεFirst
  obtain ⟨t, ht, htBall⟩ :=
    exists_open_path_sample_mem_ball_target pf hεSecond
  obtain ⟨tFirst, htFirst, htFirstBall⟩ :=
    exists_open_dart_sample_mem_ball
      S F hsupport hsimple T first hεFirst
  obtain ⟨tSecond, htSecond, htSecondBall⟩ :=
    exists_open_dart_sample_mem_ball
      S F hsupport hsimple T second hεSecond
  have hfirstLocal :
      pf s ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T first tFirst ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) := by
    apply hsideFirst
    · exact hsBall
    · simpa [first,
        Submission.SectorCorners.firstCorner_fst] using
          htFirstBall
  have hsecondLocal :
      pf t ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)) ↔
        Submission.RestrictedDrawing.dartPath
            S F hsupport hsimple T second tSecond ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) := by
    apply hsideSecond
    · exact htBall
    · simpa [second,
        Submission.SectorCorners.secondCorner_fst] using
          htSecondBall
  have hsOne :=
    Submission.FundamentalWalk.open_edge_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
        s Submission.DrawingPaths.oneThird hs
        (by norm_num [Submission.DrawingPaths.oneThird])
  have htTwo :=
    Submission.FundamentalWalk.open_edge_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
        t Submission.DrawingPaths.twoThirds ht
        (by norm_num [Submission.DrawingPaths.twoThirds])
  refine
    ⟨tFirst, tSecond, htFirst, htSecond,
      hsOne.symm.trans hfirstLocal, ?_⟩
  exact htTwo.symm.trans hsecondLocal

end Submission.BranchSides
