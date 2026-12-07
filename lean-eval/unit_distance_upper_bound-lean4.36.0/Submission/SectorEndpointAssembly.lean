import Submission.SectorBoundaryTransportAssembly
import Submission.SectorClosingEdgeSides
import Submission.SectorEndpointRotation

namespace Submission.SectorEndpointAssembly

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

/-- Concrete endpoint-rotation data at the first endpoint of a selected
fundamental cycle. -/
theorem first_endpoint_rotation_transport
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    let first :=
      Submission.SectorCorners.firstCorner
        S F hsupport hsimple k hsector T e
    let ee :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T e
    let A :=
      Submission.SectorClosingEdgeSides.edgeSideSamples
        S F hsupport hsimple k hsector hembedded T e
    (∀ z : T.graph.Dart, z.fst = e.1.out.1 →
        R.rotation z ≠ first →
        (Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e z ↔
          Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation z))) ∧
      ((Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm first) ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e ee e.1.out.1 A)) ∧
        (Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e first ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e ee e.1.out.1 A))) := by
  dsimp only
  let d₀ :=
    Submission.SectorCorners.firstEndpointDart
      S F hsupport hsimple T e
  let dWalk :=
    Submission.CycleEndpointNeighborhood.firstDart
      S F hsupport hsimple T e
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  let A :=
    Submission.SectorClosingEdgeSides.edgeSideSamples
      S F hsupport hsimple k hsector hembedded T e
  have h :=
    Submission.SectorEndpointRotation.endpoint_rotation_transport
      S F hsupport hsimple k hsector hembedded T
        e e.1.out.1 d₀ dWalk
        (Submission.SectorCorners.firstEndpointDart_fst
          S F hsupport hsimple T e)
        (Submission.CycleEndpointNeighborhood.firstDart_fst
          S F hsupport hsimple T e)
        (Submission.CycleEndpointNeighborhood.firstDart_edge_mem
          S F hsupport hsimple T e)
        ee A
        (by
          simpa [ee, Submission.SectorCorners.nonTreeEdge] using
            Sym2.mem_toFinset.2 (Sym2.out_fst_mem e.1))
        (by
          simpa [ee, Submission.SectorCorners.nonTreeEdge] using
            (Finset.mem_sdiff.1 e.2).2)
        (by
          intro d hdFst hdWalk
          exact
            Submission.CycleEndpointNeighborhood.walk_dart_edge_eq_firstDart_edge
                S F hsupport hsimple T e d hdFst hdWalk)
        (by
          intro d hdFst
          simpa [ee, Submission.SectorCorners.nonTreeEdge,
            Submission.SectorCorners.firstGermKey] using
            Submission.SectorEndpointOrder.firstGermKey_ne_dartGermKey
                S F hsupport hsimple k hsector T e d hdFst)
        (by
          dsimp only [dWalk, ee, Submission.SectorCorners.nonTreeEdge]
          exact
            Submission.CycleEndpointNeighborhood.exists_ball_range_eq_first_forest_and_closing
              S F hsupport hsimple T e)
  simpa [d₀, dWalk, ee, A,
    Submission.SectorCorners.firstCorner,
    Submission.SectorCorners.firstGermKey] using h

/-- Concrete endpoint-rotation data at the second endpoint. -/
theorem second_endpoint_rotation_transport
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let R :=
      Submission.SectorRotation.rotationSystem
        S F hsupport hsimple k hsector T
    let second :=
      Submission.SectorCorners.secondCorner
        S F hsupport hsimple k hsector T e
    let ee :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T e
    let A :=
      Submission.SectorClosingEdgeSides.edgeSideSamples
        S F hsupport hsimple k hsector hembedded T e
    (∀ z : T.graph.Dart, z.fst = e.1.out.2 →
        R.rotation z ≠ second →
        (Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e z ↔
          Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation z))) ∧
      ((Submission.SectorDartSides.followingCornerSide
              S F hsupport hsimple k hsector hembedded T e
                (R.rotation.symm second) ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e ee e.1.out.2 A)) ∧
        (Submission.SectorDartSides.cornerSide
              S F hsupport hsimple k hsector hembedded T e second ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e ee e.1.out.2 A))) := by
  dsimp only
  let d₀ :=
    Submission.SectorCorners.secondEndpointDart
      S F hsupport hsimple T e
  let dWalk :=
    Submission.CycleEndpointNeighborhood.lastDart
      S F hsupport hsimple T e
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  let A :=
    Submission.SectorClosingEdgeSides.edgeSideSamples
      S F hsupport hsimple k hsector hembedded T e
  have h :=
    Submission.SectorEndpointRotation.endpoint_rotation_transport
      S F hsupport hsimple k hsector hembedded T
        e e.1.out.2 d₀ dWalk
        (Submission.SectorCorners.secondEndpointDart_fst
          S F hsupport hsimple T e)
        (Submission.CycleEndpointNeighborhood.lastDart_fst
          S F hsupport hsimple T e)
        (Submission.CycleEndpointNeighborhood.lastDart_edge_mem
          S F hsupport hsimple T e)
        ee A
        (by
          simpa [ee, Submission.SectorCorners.nonTreeEdge] using
            Sym2.mem_toFinset.2 (Sym2.out_snd_mem e.1))
        (by
          simpa [ee, Submission.SectorCorners.nonTreeEdge] using
            (Finset.mem_sdiff.1 e.2).2)
        (by
          intro d hdFst hdWalk
          exact
            Submission.CycleEndpointNeighborhood.walk_dart_edge_eq_lastDart_edge
                S F hsupport hsimple T e d hdFst hdWalk)
        (by
          intro d hdFst
          simpa [ee, Submission.SectorCorners.nonTreeEdge,
            Submission.SectorCorners.secondGermKey] using
            Submission.SectorEndpointOrder.secondGermKey_ne_dartGermKey
                S F hsupport hsimple k hsector T e d hdFst)
        (by
          dsimp only [dWalk, ee, Submission.SectorCorners.nonTreeEdge]
          exact
            Submission.CycleEndpointNeighborhood.exists_ball_range_eq_last_forest_and_closing
              S F hsupport hsimple T e)
  simpa [d₀, dWalk, ee, A,
    Submission.SectorCorners.secondCorner,
    Submission.SectorCorners.secondGermKey] using h

/-- Reversing the endpoint of the closing edge exchanges its preceding
and following transverse samples. -/
lemma closing_preceding_first_eq_following_second
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let ee :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T e
    let A :=
      Submission.SectorClosingEdgeSides.edgeSideSamples
        S F hsupport hsimple k hsector hembedded T e
    Submission.SectorDartSides.edgePrecedingSample
        S F hsupport hsimple k T e ee e.1.out.1 A =
      Submission.SectorDartSides.edgeFollowingSample
        S F hsupport hsimple k T e ee e.1.out.2 A := by
  dsimp only
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  rcases
      Submission.SectorRotation.isLeft_xor_out
        S F hsupport hsimple ee with h | h
  · have hfirst :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.1 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.1
    have hsecond :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.2 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.2
    simp [Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.edgeFollowingSample,
      ee, hfirst, hsecond]
  · have hfirst :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.1 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.1
    have hsecond :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.2 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.2
    simp [Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.edgeFollowingSample,
      ee, hfirst, hsecond]

lemma closing_preceding_second_eq_following_first
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let ee :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T e
    let A :=
      Submission.SectorClosingEdgeSides.edgeSideSamples
        S F hsupport hsimple k hsector hembedded T e
    Submission.SectorDartSides.edgePrecedingSample
        S F hsupport hsimple k T e ee e.1.out.2 A =
      Submission.SectorDartSides.edgeFollowingSample
        S F hsupport hsimple k T e ee e.1.out.1 A := by
  dsimp only
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  rcases
      Submission.SectorRotation.isLeft_xor_out
        S F hsupport hsimple ee with h | h
  · have hfirst :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.1 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.1
    have hsecond :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.2 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.2
    simp [Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.edgeFollowingSample,
      ee, hfirst, hsecond]
  · have hfirst :
        ¬Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.1 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.1
    have hsecond :
        Submission.SectorRotation.IsLeft
          S F hsupport hsimple ee e.1.out.2 := by
      simpa [ee, Submission.SectorCorners.nonTreeEdge] using h.2
    simp [Submission.SectorDartSides.edgePrecedingSample,
      Submission.SectorDartSides.edgeFollowingSample,
      ee, hfirst, hsecond]

/-- The preceding labels at the two endpoints of the closing edge are
opposite. -/
lemma closing_preceding_endpoints_opposite
    (e : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset)) :
    let ee :=
      Submission.SectorCorners.nonTreeEdge S F hsupport T e
    let A :=
      Submission.SectorClosingEdgeSides.edgeSideSamples
        S F hsupport hsimple k hsector hembedded T e
    (CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e ee e.1.out.1 A) ↔
      ¬CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e ee e.1.out.2 A)) := by
  dsimp only
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  let A :=
    Submission.SectorClosingEdgeSides.edgeSideSamples
      S F hsupport hsimple k hsector hembedded T e
  have hopposite :=
    Submission.SectorDartSides.edgePreceding_iff_edgeFollowing_not
      S F hsupport hsimple k T e ee e.1.out.1 A
  rw [← closing_preceding_second_eq_following_first
    S F hsupport hsimple k hsector hembedded T e] at hopposite
  simpa [ee, A, CurveSide] using hopposite

set_option maxHeartbeats 2000000 in
/-- The fully verified endpoint input consumed by the boundary transport
assembly. -/
theorem allFundamentalEndpointCornerTransports :
    Submission.SectorBoundaryTransportAssembly.AllFundamentalEndpointCornerTransports := by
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
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T e
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T e
  let ee :=
    Submission.SectorCorners.nonTreeEdge S F hsupport T e
  let A :=
    Submission.SectorClosingEdgeSides.edgeSideSamples
      S F hsupport hsimple k hsector hembedded T e
  let side :=
    Submission.SectorBoundaryAssembly.shiftedCornerSide
      S F hsupport hsimple k hsector hembedded T e R
  have hendsNe : e.1.out.1 ≠ e.1.out.2 := by
    intro h
    apply
      Submission.PlanarSparsity.restrictedEdges_not_isDiag
        S F hsimple hsupport (Finset.mem_sdiff.1 e.2).1
    rw [← e.1.out_eq, Sym2.mk_isDiag_iff]
    exact h
  have hfirst :=
    first_endpoint_rotation_transport
      S F hsupport hsimple k hsector hembedded T e
  have hsecond :=
    second_endpoint_rotation_transport
      S F hsupport hsimple k hsector hembedded T e
  have hshift :
      ∀ x : T.graph.Dart,
        side x ↔
          Submission.SectorDartSides.followingCornerSide
            S F hsupport hsimple k hsector hembedded T e
              (R.rotation.symm x) := by
    intro x
    let d := R.boundaryStep.symm x
    have hdStep : R.boundaryStep d = x :=
      R.boundaryStep.apply_symm_apply x
    have hdRotate : R.rotation d.symm = x := by
      simpa only
        [Submission.ForestRotation.RotationSystem.boundaryStep_apply]
        using hdStep
    have hdSymm : d.symm = R.rotation.symm x := by
      rw [← hdRotate]
      simp
    have hcross :=
      Submission.SectorDartSides.cornerSide_iff_followingCornerSide_symm
          S F hsupport hsimple k hsector hembedded T e d
    simpa [side,
      Submission.SectorBoundaryAssembly.shiftedCornerSide,
      d, hdSymm] using hcross
  have hsideFirstClose :
      side first ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e ee e.1.out.1 A) := by
    exact (hshift first).trans <| by
      simpa [R, Submission.SectorContour.rotationSystem,
        first, ee, A] using hfirst.2.1
  have hsideSecondClose :
      side second ↔
        CurveSide S F hsupport hsimple T e
          (Submission.SectorDartSides.edgePrecedingSample
            S F hsupport hsimple k T e ee e.1.out.2 A) := by
    exact (hshift second).trans <| by
      simpa [R, Submission.SectorContour.rotationSystem,
        second, ee, A] using hsecond.2.1
  have hsideFirstSecond :
      side first ↔
        Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e second := by
    calc
      side first ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e ee e.1.out.1 A) :=
        hsideFirstClose
      _ ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e ee e.1.out.2 A) := by
        rw [closing_preceding_first_eq_following_second
          S F hsupport hsimple k hsector hembedded T e]
      _ ↔
          Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e second := by
        simpa [R, second, ee, A] using hsecond.2.2.symm
  have hsideSecondFirst :
      side second ↔
        Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e first := by
    calc
      side second ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgePrecedingSample
              S F hsupport hsimple k T e ee e.1.out.2 A) :=
        hsideSecondClose
      _ ↔
          CurveSide S F hsupport hsimple T e
            (Submission.SectorDartSides.edgeFollowingSample
              S F hsupport hsimple k T e ee e.1.out.1 A) := by
        rw [closing_preceding_second_eq_following_first
          S F hsupport hsimple k hsector hembedded T e]
      _ ↔
          Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e first := by
        simpa [R, first, ee, A] using hfirst.2.2.symm
  have htransportFirst
      (x : T.graph.Dart) (hxFst : x.fst = e.1.out.1)
      (hx : x ≠ first) :
      side x ↔
        Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e x := by
    let z := R.rotation.symm x
    have hzFst : z.fst = e.1.out.1 := by
      have hfst := R.fst_rotation z
      rw [R.rotation.apply_symm_apply x, hxFst] at hfst
      exact hfst.symm
    have hlocal :=
      hfirst.1 z
        (by simpa [R, Submission.SectorContour.rotationSystem, z] using hzFst)
        (by
          simpa [R, Submission.SectorContour.rotationSystem,
            first, z] using hx)
    exact (hshift x).trans <| by
      simpa [R, Submission.SectorContour.rotationSystem, z] using hlocal
  have htransportSecond
      (x : T.graph.Dart) (hxFst : x.fst = e.1.out.2)
      (hx : x ≠ second) :
      side x ↔
        Submission.SectorDartSides.cornerSide
          S F hsupport hsimple k hsector hembedded T e x := by
    let z := R.rotation.symm x
    have hzFst : z.fst = e.1.out.2 := by
      have hfst := R.fst_rotation z
      rw [R.rotation.apply_symm_apply x, hxFst] at hfst
      exact hfst.symm
    have hlocal :=
      hsecond.1 z
        (by simpa [R, Submission.SectorContour.rotationSystem, z] using hzFst)
        (by
          simpa [R, Submission.SectorContour.rotationSystem,
            second, z] using hx)
    exact (hshift x).trans <| by
      simpa [R, Submission.SectorContour.rotationSystem, z] using hlocal
  have hswapFirstSecond :
      ∀ x, x.fst ∈ (e.1 : Sym2 ↥S) →
        (side x ↔
          Submission.SectorDartSides.cornerSide
            S F hsupport hsimple k hsector hembedded T e
              (Equiv.swap first second x)) := by
    intro x hxEndpoint
    rw [← e.1.out_eq, Sym2.mem_iff] at hxEndpoint
    rcases hxEndpoint with hxFst | hxFst
    · by_cases hx : x = first
      · subst x
        simpa using hsideFirstSecond
      · have hxSecond : x ≠ second := by
          intro h
          apply hendsNe
          calc
            e.1.out.1 = x.fst := hxFst.symm
            _ = second.fst :=
              congrArg (fun d : T.graph.Dart => d.fst) h
            _ = e.1.out.2 := by
              simp [second]
        rw [Equiv.swap_apply_of_ne_of_ne hx hxSecond]
        exact htransportFirst x hxFst hx
    · by_cases hx : x = second
      · subst x
        simpa using hsideSecondFirst
      · have hxFirst : x ≠ first := by
          intro h
          apply hendsNe
          calc
            e.1.out.1 = first.fst := by simp [first]
            _ = x.fst :=
              (congrArg (fun d : T.graph.Dart => d.fst) h).symm
            _ = e.1.out.2 := hxFst
        rw [Equiv.swap_apply_of_ne_of_ne hxFirst hx]
        exact htransportSecond x hxFst hx
  constructor
  · intro x hxEndpoint
    by_cases horder : first < second
    · simpa [q, Submission.SectorContour.cornerChord,
        Submission.ForestContour.chordOfPair, first, second, horder] using
          hswapFirstSecond x hxEndpoint
    · simpa [q, Submission.SectorContour.cornerChord,
        Submission.ForestContour.chordOfPair, first, second, horder,
        Equiv.swap_comm] using hswapFirstSecond x hxEndpoint
  · have hopposite :=
      closing_preceding_endpoints_opposite
        S F hsupport hsimple k hsector hembedded T e
    have hsideOpposite : side first ↔ ¬side second := by
      have hfirst' := hsideFirstClose
      have hsecond' := hsideSecondClose
      have hopposite' :
          CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.edgePrecedingSample
                  S F hsupport hsimple k T e ee e.1.out.1 A) ↔
            ¬CurveSide S F hsupport hsimple T e
                (Submission.SectorDartSides.edgePrecedingSample
                  S F hsupport hsimple k T e ee e.1.out.2 A) := by
        simpa [ee, A] using hopposite
      exact hfirst'.trans <|
        hopposite'.trans (not_congr hsecond'.symm)
    by_cases horder : first < second
    · simpa [q, Submission.SectorContour.cornerChord,
        Submission.ForestContour.chordOfPair, first, second, horder] using
          hsideOpposite
    · have hreverse : side second ↔ ¬side first := by
        constructor
        · intro hsecond hfirst
          exact (hsideOpposite.mp hfirst) hsecond
        · intro hnotFirst
          by_contra hnotSecond
          exact hnotFirst (hsideOpposite.mpr hnotSecond)
      simpa [q, Submission.SectorContour.cornerChord,
        Submission.ForestContour.chordOfPair, first, second, horder] using
          hreverse

end Submission.SectorEndpointAssembly
