import Submission.SectorBoundaryTransportAssembly
import Submission.SectorNonTreeCornerMatch

namespace Submission.SectorOnWalkCornerMatches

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

set_option maxHeartbeats 1000000 in
/-- First-endpoint on-walk corner match. -/
lemma firstCorner_match
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hdisjoint :
      ∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S))
    (hfirst :
      f.1.out.1 ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    let R :=
      Submission.SectorContour.rotationSystem
        S F hsupport hsimple k hsector T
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
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
  let first :=
    Submission.SectorCorners.firstCorner
      S F hsupport hsimple k hsector T f
  let d := R.boundaryStep.symm first
  have hne :=
    Submission.SectorBoundaryTransportAssembly.nonTree_endpoints_ne_fundamental_endpoints e f hdisjoint
  have hcorner :=
    Submission.SectorNonTreeCornerMatch.cornerSide_iff_oneThird_of_internal_next
        S F hsupport hsimple k hsector hembedded T
          e f hef f.1.out.1
          (Sym2.mem_toFinset.2 (Sym2.out_fst_mem f.1))
          hfirst hne.1.1 hne.1.2 first
          (by
            simp [first])
          (by
            intro dFirst dSecond hdFirst hdSecond hkey
            simpa [Submission.SectorCorners.firstGermKey,
              Submission.SectorCorners.nonTreeEdge, first] using
              Submission.SectorEndpointOrder.firstGerm_mem_Ioo_iff_firstCorner_key_mem_Ioc
                  S F hsupport hsimple k hsector T f
                    dFirst dSecond hdFirst hdSecond hkey)
  have hff :
      Submission.SectorCorners.nonTreeEdge S F hsupport T f =
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩ := by
    apply Subtype.ext
    rfl
  rw [hff] at hcorner
  have hdStep : R.boundaryStep d = first :=
    R.boundaryStep.apply_symm_apply first
  have hdSnd : d.snd = f.1.out.1 := by
    have hfst := R.boundaryStep_fst d
    rw [hdStep] at hfst
    simpa [first] using hfst.symm
  have hstep :=
    Submission.SectorBoundaryTransportAssembly.cornerSide_boundaryStep_of_internal_target
        S F hsupport hsimple k hsector hembedded T e d
          (by simpa [hdSnd] using hfirst)
          (by simpa [hdSnd] using hne.1.1)
          (by simpa [hdSnd] using hne.1.2)
  dsimp only at hstep
  rw [hdStep] at hstep
  simpa [Submission.SectorBoundaryAssembly.shiftedCornerSide,
    Submission.SectorCorners.nonTreeEdge,
    R, first, d] using hstep.trans hcorner

set_option maxHeartbeats 1000000 in
/-- Second-endpoint on-walk corner match. -/
lemma secondCorner_match
    (e f : ↥(Submission.PlanarSparsity.restrictedEdges S F hsupport \
      T.graph.edgeFinset))
    (hef : e ≠ f)
    (hdisjoint :
      ∀ v, v ∈ (e.1 : Sym2 ↥S) → v ∉ (f.1 : Sym2 ↥S))
    (hsecond :
      f.1.out.2 ∈
        (Submission.FundamentalWalk.forestWalk
          S F hsupport hsimple T e).support) :
    let R :=
      Submission.SectorContour.rotationSystem
        S F hsupport hsimple k hsector T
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
  let R :=
    Submission.SectorContour.rotationSystem
      S F hsupport hsimple k hsector T
  let second :=
    Submission.SectorCorners.secondCorner
      S F hsupport hsimple k hsector T f
  let d := R.boundaryStep.symm second
  have hne :=
    Submission.SectorBoundaryTransportAssembly.nonTree_endpoints_ne_fundamental_endpoints e f hdisjoint
  have hcorner :=
    Submission.SectorNonTreeCornerMatch.cornerSide_iff_oneThird_of_internal_next
        S F hsupport hsimple k hsector hembedded T
          e f hef f.1.out.2
          (Sym2.mem_toFinset.2 (Sym2.out_snd_mem f.1))
          hsecond hne.2.1 hne.2.2 second
          (by
            simp [second])
          (by
            intro dFirst dSecond hdFirst hdSecond hkey
            simpa [Submission.SectorCorners.secondGermKey,
              Submission.SectorCorners.nonTreeEdge, second] using
              Submission.SectorEndpointOrder.secondGerm_mem_Ioo_iff_secondCorner_key_mem_Ioc
                  S F hsupport hsimple k hsector T f
                    dFirst dSecond hdFirst hdSecond hkey)
  have hff :
      Submission.SectorCorners.nonTreeEdge S F hsupport T f =
        ⟨f.1, (Finset.mem_sdiff.1 f.2).1⟩ := by
    apply Subtype.ext
    rfl
  rw [hff] at hcorner
  have hdStep : R.boundaryStep d = second :=
    R.boundaryStep.apply_symm_apply second
  have hdSnd : d.snd = f.1.out.2 := by
    have hfst := R.boundaryStep_fst d
    rw [hdStep] at hfst
    simpa [second] using hfst.symm
  have hstep :=
    Submission.SectorBoundaryTransportAssembly.cornerSide_boundaryStep_of_internal_target
        S F hsupport hsimple k hsector hembedded T e d
          (by simpa [hdSnd] using hsecond)
          (by simpa [hdSnd] using hne.2.1)
          (by simpa [hdSnd] using hne.2.2)
  dsimp only at hstep
  rw [hdStep] at hstep
  have honeThird :=
    hstep.trans hcorner
  have hmiddle :=
    Submission.FundamentalWalk.middleThird_same_boundedSide
      S F hsupport hsimple T hembedded e f hef
  simpa [Submission.SectorBoundaryAssembly.shiftedCornerSide,
    Submission.SectorCorners.nonTreeEdge,
    R, second, d] using honeThird.trans hmiddle

/-- Concrete discharge of the on-walk input in the boundary assembly. -/
theorem allFundamentalOnWalkCornerMatches :
    Submission.SectorBoundaryTransportAssembly.AllFundamentalOnWalkCornerMatches := by
  intro P S F hsupport hsimple k hsector hembedded
    T e f hef hdisjoint
  dsimp only
  constructor
  · intro hfirst
    exact
      firstCorner_match
        S F hsupport hsimple k hsector hembedded T
          e f hef hdisjoint hfirst
  · intro hsecond
    exact
      secondCorner_match
        S F hsupport hsimple k hsector hembedded T
          e f hef hdisjoint hsecond

end Submission.SectorOnWalkCornerMatches
