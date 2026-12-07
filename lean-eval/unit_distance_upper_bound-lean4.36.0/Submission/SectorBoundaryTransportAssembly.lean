import Submission.SectorBoundaryAssembly
import Submission.SectorInternalRotation

namespace Submission.SectorBoundaryTransportAssembly

open scoped Classical Finset
open Submission.CircleArcs Submission.SectorGeometry

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The endpoint input packages exactly the two vertices where inserting the
closing non-tree arc changes the ordinary forest-boundary transport law. -/
def AllFundamentalEndpointCornerTransports : Prop :=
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
      Submission.SectorBoundaryAssembly.shiftedCornerSide
        S F hsupport hsimple k hsector hembedded T e R
    (∀ x, x.fst ∈ (e.1 : Sym2 ↥S) →
        (side x ↔
          Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e
              (Equiv.swap q.lo q.hi x))) ∧
      (side q.lo ↔ ¬side q.hi)

/-- After the off-walk cases have been separated, corner matching is needed
only at endpoints which occur on the selected fundamental walk. -/
def AllFundamentalOnWalkCornerMatches : Prop :=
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
    (f.1.out.1 ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).support →
        (Submission.SectorBoundaryAssembly.shiftedCornerSide
            S F hsupport hsimple k hsector hembedded T e R first ↔
          pf Submission.DrawingPaths.oneThird ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e)))) ∧
      (f.1.out.2 ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).support →
        (Submission.SectorBoundaryAssembly.shiftedCornerSide
            S F hsupport hsimple k hsector hembedded T e R second ↔
          pf Submission.DrawingPaths.twoThirds ∈
            Submission.JordanSignedDistance.boundedSide
              (Set.range
                (Submission.FundamentalWalk.jordanCurve
                  S F hsupport hsimple T e))))

/-- Vertex-disjoint non-tree edges cannot place an endpoint of the second
edge at an endpoint of the first. -/
lemma nonTree_endpoints_ne_fundamental_endpoints
    {P : Finset Plane} {S : Finset ↥P}
    {F : Finset (Sym2 ↥P)}
    {hsupport : ∀ e ∈ F, e.toFinset ⊆ S}
    {T : Submission.SpanningForest.Selection ↥S
      (Submission.PlanarSparsity.restrictedEdges S F hsupport)}
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hdisjoint :
      ∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S)) :
    (f.1.out.1 ≠ e.1.out.1 ∧ f.1.out.1 ≠ e.1.out.2) ∧
      (f.1.out.2 ≠ e.1.out.1 ∧ f.1.out.2 ≠ e.1.out.2) := by
  constructor
  · constructor
    · intro h
      exact
        hdisjoint e.1.out.1 (Sym2.out_fst_mem e.1)
          (by simpa [h] using Sym2.out_fst_mem f.1)
    · intro h
      exact
        hdisjoint e.1.out.2 (Sym2.out_snd_mem e.1)
          (by simpa [h] using Sym2.out_fst_mem f.1)
  · constructor
    · intro h
      exact
        hdisjoint e.1.out.1 (Sym2.out_fst_mem e.1)
          (by simpa [h] using Sym2.out_snd_mem f.1)
    · intro h
      exact
        hdisjoint e.1.out.2 (Sym2.out_snd_mem e.1)
          (by simpa [h] using Sym2.out_snd_mem f.1)

/-- The current geometric corner label is transported through every
non-endpoint vertex of the selected fundamental walk. -/
lemma cornerSide_boundaryStep_of_internal_target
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
    (d : T.graph.Dart)
    (hv :
      d.snd ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (hvFirst : d.snd ≠ e.1.out.1)
    (hvSecond : d.snd ≠ e.1.out.2) :
    let R :=
      Submission.SectorContour.rotationSystem
        S F hsupport hsimple k hsector T
    Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e d ↔
      Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e
            (R.boundaryStep d) := by
  dsimp only
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
  have hcross :=
    Submission.SectorDartSides.cornerSide_iff_followingCornerSide_symm
        S F hsupport hsimple k hsector hembedded T e d
  have hrotate :=
    Submission.SectorInternalRotation.rotation_transport
      S F hsupport hsimple k hsector hembedded T
        e d.snd hv hvFirst hvSecond d.symm rfl
  exact hcross.trans <| by
    simpa [R, Submission.SectorContour.rotationSystem,
      Submission.ForestRotation.RotationSystem.boundaryStep_apply] using hrotate

/-- At a first endpoint outside the fundamental walk, the shifted corner
label agrees with the represented non-tree arc. -/
lemma shiftedCornerSide_firstCorner_match_of_endpoint_not_mem_support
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
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hfirst :
      f.1.out.1 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (hR :
      R =
        Submission.SectorContour.rotationSystem
          S F hsupport hsimple k hsector T) :
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    Submission.SectorBoundaryAssembly.shiftedCornerSide
          S F hsupport hsimple k hsector hembedded T e R first ↔
      pf Submission.DrawingPaths.oneThird ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  dsimp only
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let d := R.boundaryStep.symm first
  have hdStep : R.boundaryStep d = first :=
    R.boundaryStep.apply_symm_apply first
  have hdTarget : d.snd = f.1.out.1 := by
    have hfst := R.boundaryStep_fst d
    rw [hdStep, Submission.SectorCorners.firstCorner_fst] at hfst
    exact hfst.symm
  have hthrough :=
    Submission.SectorDartSides.cornerSide_boundaryStep_of_target_not_mem_support
        S F hsupport hsimple k hsector hembedded T e d
          (by simpa [hdTarget] using hfirst)
  dsimp only at hthrough
  have hfirstEdge :
      first.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    apply
      Submission.SectorDartSides.edge_not_mem_of_fst_not_mem_support
        S F hsupport hsimple T e first
    simpa [first, Submission.SectorCorners.firstCorner_fst] using hfirst
  obtain ⟨t, ht, hmatch⟩ :=
    Submission.BranchSides.exists_first_corner_sample_matching_of_endpoint_not_mem_support
        S F hsupport hsimple T k hsector hembedded
          e f hef hfirst
  have hbranch :=
    Submission.SectorDartSides.dartPath_iff_branchSample
      S F hsupport hsimple hembedded T e first hfirstEdge t ht
  have hfirstSide :
      Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e first ↔
        Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple
              ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
              Submission.DrawingPaths.oneThird ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) := by
    simpa [Submission.SectorDartSides.cornerSide,
      Submission.SectorDartSides.cornerSample, hfirstEdge,
      first] using (hmatch.trans hbranch).symm
  have hthrough' :
      Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e d ↔
        Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e first := by
    have hdStep' :
        (Submission.SectorRotation.rotationSystem
          S F hsupport hsimple k hsector T).boundaryStep d = first := by
      simpa [hR, Submission.SectorContour.rotationSystem] using hdStep
    rw [hdStep'] at hthrough
    exact hthrough
  simpa [Submission.SectorBoundaryAssembly.shiftedCornerSide,
    d, first] using hthrough'.trans hfirstSide

/-- Target-end analogue of
`shiftedCornerSide_firstCorner_match_of_endpoint_not_mem_support`. -/
lemma shiftedCornerSide_secondCorner_match_of_endpoint_not_mem_support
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
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hsecond :
      f.1.out.2 ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support)
    (R : Submission.ForestRotation.RotationSystem T.graph)
    (hR :
      R =
        Submission.SectorContour.rotationSystem
          S F hsupport hsimple k hsector T) :
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T f
    let pf :=
      Submission.RestrictedDrawing.restrictedEdgePath
        S F hsupport hsimple
          ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
    Submission.SectorBoundaryAssembly.shiftedCornerSide
          S F hsupport hsimple k hsector hembedded T e R second ↔
      pf Submission.DrawingPaths.twoThirds ∈
        Submission.JordanSignedDistance.boundedSide
          (Set.range
            (Submission.FundamentalWalk.jordanCurve
              S F hsupport hsimple T e)) := by
  dsimp only
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  let d := R.boundaryStep.symm second
  have hdStep : R.boundaryStep d = second :=
    R.boundaryStep.apply_symm_apply second
  have hdTarget : d.snd = f.1.out.2 := by
    have hfst := R.boundaryStep_fst d
    rw [hdStep, Submission.SectorCorners.secondCorner_fst] at hfst
    exact hfst.symm
  have hthrough :=
    Submission.SectorDartSides.cornerSide_boundaryStep_of_target_not_mem_support
        S F hsupport hsimple k hsector hembedded T e d
          (by simpa [hdTarget] using hsecond)
  dsimp only at hthrough
  have hsecondEdge :
      second.edge ∉
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).edges := by
    apply
      Submission.SectorDartSides.edge_not_mem_of_fst_not_mem_support
        S F hsupport hsimple T e second
    simpa [second, Submission.SectorCorners.secondCorner_fst] using hsecond
  obtain ⟨t, ht, hmatch⟩ :=
    Submission.BranchSides.exists_second_corner_sample_matching_of_endpoint_not_mem_support
        S F hsupport hsimple T k hsector hembedded
          e f hef hsecond
  have hbranch :=
    Submission.SectorDartSides.dartPath_iff_branchSample
      S F hsupport hsimple hembedded T e second hsecondEdge t ht
  have hsecondSide :
      Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e second ↔
        Submission.RestrictedDrawing.restrictedEdgePath
            S F hsupport hsimple
              ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩
              Submission.DrawingPaths.twoThirds ∈
          Submission.JordanSignedDistance.boundedSide
            (Set.range
              (Submission.FundamentalWalk.jordanCurve
                S F hsupport hsimple T e)) := by
    simpa [Submission.SectorDartSides.cornerSide,
      Submission.SectorDartSides.cornerSample, hsecondEdge,
      second] using (hmatch.trans hbranch).symm
  have hthrough' :
      Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e d ↔
        Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e second := by
    have hdStep' :
        (Submission.SectorRotation.rotationSystem
          S F hsupport hsimple k hsector T).boundaryStep d = second := by
      simpa [hR, Submission.SectorContour.rotationSystem] using hdStep
    rw [hdStep'] at hthrough
    exact hthrough
  simpa [Submission.SectorBoundaryAssembly.shiftedCornerSide,
    d, second] using hthrough'.trans hsecondSide

/-- The off-walk endpoint lemmas discharge the complementary cases, so the
restricted on-walk statement supplies the full corner-matching input. -/
lemma allFundamentalCornerMatches_of_onWalk_data
    (honWalk : AllFundamentalOnWalkCornerMatches) :
    Submission.SectorBoundaryAssembly.AllFundamentalCornerMatches := by
  intro P S F hsupport hsimple k hsector hembedded
    T e f hef hdisjoint
  dsimp only
  intro _hcontour
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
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
  have hlocal :=
    honWalk P S F hsupport hsimple k hsector hembedded
      T e f hef hdisjoint
  dsimp only at hlocal
  constructor
  · by_cases hfirst :
        f.1.out.1 ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).support
    · simpa [R, first, pf] using hlocal.1 hfirst
    · simpa [R, first, pf] using
        shiftedCornerSide_firstCorner_match_of_endpoint_not_mem_support
          S F hsupport hsimple k hsector hembedded T
            e f hef hfirst R (by rfl)
  · by_cases hsecond :
        f.1.out.2 ∈
          (Submission.FundamentalWalk.forestWalk
            S F hsupport hsimple T e).support
    · simpa [R, second, pf] using hlocal.2 hsecond
    · simpa [R, second, pf] using
        shiftedCornerSide_secondCorner_match_of_endpoint_not_mem_support
          S F hsupport hsimple k hsector hembedded T
            e f hef hsecond R (by rfl)

/-- The endpoint laws, internal rotation theorem, and off-walk transport
cover every vertex of the forest contour. -/
lemma allFundamentalShiftedCornerTransports_of_endpoint_data
    (hendpoint : AllFundamentalEndpointCornerTransports) :
    Submission.SectorBoundaryAssembly.AllFundamentalShiftedCornerTransports := by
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
  let side : T.graph.Dart → Prop :=
    Submission.SectorBoundaryAssembly.shiftedCornerSide
      S F hsupport hsimple k hsector hembedded T e R
  have hends :=
    hendpoint P S F hsupport hsimple k hsector hembedded T e
  constructor
  · intro x
    by_cases hxEndpoint : x.fst ∈ (e.1 : Sym2 ↥S)
    · simpa [side, q, R] using hends.1 x hxEndpoint
    · have hxLo : x ≠ q.lo := by
        intro hx
        apply hxEndpoint
        rw [hx]
        exact
          Submission.SectorContour.cornerChord_lo_fst_mem
            S F hsupport hsimple k hsector T e
      have hxHi : x ≠ q.hi := by
        intro hx
        apply hxEndpoint
        rw [hx]
        exact
          Submission.SectorContour.cornerChord_hi_fst_mem
            S F hsupport hsimple k hsector T e
      rw [Equiv.swap_apply_of_ne_of_ne hxLo hxHi]
      let d := R.boundaryStep.symm x
      have hdStep : R.boundaryStep d = x :=
        R.boundaryStep.apply_symm_apply x
      have hdSnd : d.snd = x.fst := by
        have hfst := R.boundaryStep_fst d
        rw [hdStep] at hfst
        exact hfst.symm
      by_cases hxSupport :
          x.fst ∈
            (Submission.FundamentalWalk.forestWalk
              S F hsupport hsimple T e).support
      · have hxFirst : x.fst ≠ e.1.out.1 := by
          intro hx
          apply hxEndpoint
          rw [hx]
          exact Sym2.out_fst_mem e.1
        have hxSecond : x.fst ≠ e.1.out.2 := by
          intro hx
          apply hxEndpoint
          rw [hx]
          exact Sym2.out_snd_mem e.1
        have hstep :=
          cornerSide_boundaryStep_of_internal_target
            S F hsupport hsimple k hsector hembedded T
              e d
              (by simpa [hdSnd] using hxSupport)
              (by simpa [hdSnd] using hxFirst)
              (by simpa [hdSnd] using hxSecond)
        simpa [side,
          Submission.SectorBoundaryAssembly.shiftedCornerSide,
          d, R, hdStep] using hstep
      · have hstep :=
          Submission.SectorDartSides.cornerSide_boundaryStep_of_target_not_mem_support
              S F hsupport hsimple k hsector hembedded T e d
                (by simpa [hdSnd] using hxSupport)
        dsimp only at hstep
        have hdStep' :
            (Submission.SectorRotation.rotationSystem
              S F hsupport hsimple k hsector T).boundaryStep d = x := by
          simpa [R, Submission.SectorContour.rotationSystem] using hdStep
        have hstep' :
            Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e d ↔
              Submission.SectorDartSides.cornerSide
                  S F hsupport hsimple k hsector hembedded T e x := by
          rw [hdStep'] at hstep
          exact hstep
        simpa [side,
          Submission.SectorBoundaryAssembly.shiftedCornerSide,
          d, R] using hstep'
  · simpa [side, q, R] using hends.2

/-- The exact numerical theorem now depends only on the endpoint cut law
and corner matching at on-walk endpoints. -/
theorem unit_distance_upper_bound_of_endpoint_and_onWalk_data
    (hendpoint : AllFundamentalEndpointCornerTransports)
    (honWalk : AllFundamentalOnWalkCornerMatches) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane,
        (LeanEval.Combinatorics.unitDist P : ℝ) ≤
          C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
  apply
    Submission.SectorBoundaryAssembly.unit_distance_upper_bound_of_corner_data
  · exact
      allFundamentalShiftedCornerTransports_of_endpoint_data
        hendpoint
  · exact allFundamentalCornerMatches_of_onWalk_data honWalk

end Submission.SectorBoundaryTransportAssembly
