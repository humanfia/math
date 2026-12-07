import Submission.ArcCrossings
import Submission.SectorGeometry

namespace Submission.SectorDrawing

open scoped Classical Finset
open Submission.ArcCrossings Submission.CircleArcs
  Submission.CrossingSystem

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A crossing-free retained family lying in one open-half-plane sector is
an ordinary embedded arc graph: even edges with a common endpoint have
disjoint relative interiors. -/
lemma chosenArcInteriors_pairwise_disjoint_of_fits
    (P : Finset Plane) (F : Finset (Sym2 ↥P))
    (hF : F ⊆ simpleArcEdgesInP P)
    (hfree : CrossingFree (properCrossingPairs P) F)
    (n : Plane)
    (hfits : ∀ (e : Sym2 ↥P) (he : e ∈ F),
      Submission.SectorGeometry.FitsOpenHalfPlane n
        (chosenArc P ⟨e, hF he⟩).1)
    {e f : Sym2 ↥P} (he : e ∈ F) (hf : f ∈ F)
    (hef : e ≠ f) :
    Disjoint (chosenArcInterior P e) (chosenArcInterior P f) := by
  classical
  by_cases hdisj : Disjoint e.toFinset f.toFinset
  · rw [Set.disjoint_left]
    intro x hxe hxf
    have hproper : ProperCrosses P e f :=
      ⟨hdisj, ⟨x, hxe, hxf⟩⟩
    have hraw : (e, f) ∈ rawProperCrossings P := by
      simp only [rawProperCrossings, Finset.mem_filter,
        Finset.mem_offDiag]
      exact ⟨⟨hF he, hF hf, hef⟩, hproper⟩
    have hpair : s(e, f) ∈ properCrossingPairs P :=
      Finset.mem_image.2 ⟨(e, f), hraw, rfl⟩
    apply hfree s(e, f) hpair
    intro g hg
    rw [Sym2.toFinset_mk_eq] at hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact he
    · exact hf
  · have heSimple : e ∈ simpleArcEdgesInP P := hF he
    have hfSimple : f ∈ simpleArcEdgesInP P := hF hf
    let ee : ↥(simpleArcEdgesInP P) := ⟨e, heSimple⟩
    let ef : ↥(simpleArcEdgesInP P) := ⟨f, hfSimple⟩
    let ae : ↥(arcWitnesses P) := chosenArc P ee
    let af : ↥(arcWitnesses P) := chosenArc P ef
    obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hdisj
    have hve' : v ∈ (arcEndpointsInP P ae).toFinset := by
      rw [show arcEndpointsInP P ae = e by
        simpa [ae, ee] using chosenArc_endpoints P ee]
      exact hve
    have hvf' : v ∈ (arcEndpointsInP P af).toFinset := by
      rw [show arcEndpointsInP P af = f by
        simpa [af, ef] using chosenArc_endpoints P ef]
      exact hvf
    have hvA :
        (v : Plane) = ae.1.2.1 ∨ (v : Plane) = ae.1.2.2 := by
      unfold arcEndpointsInP at hve'
      rw [Sym2.toFinset_mk_eq] at hve'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hve'
      rcases hve' with hve' | hve'
      · exact Or.inl (congrArg Subtype.val hve')
      · exact Or.inr (congrArg Subtype.val hve')
    have hvB :
        (v : Plane) = af.1.2.1 ∨ (v : Plane) = af.1.2.2 := by
      unfold arcEndpointsInP at hvf'
      rw [Sym2.toFinset_mk_eq] at hvf'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvf'
      rcases hvf' with hvf' | hvf'
      · exact Or.inl (congrArg Subtype.val hvf')
      · exact Or.inr (congrArg Subtype.val hvf')
    have hedge : arcEndpoints ae.1 ≠ arcEndpoints af.1 := by
      intro hEq
      apply hef
      calc
        e = arcEndpointsInP P ae := by
          simpa [ae, ee] using (chosenArc_endpoints P ee).symm
        _ = arcEndpointsInP P af := by
          apply forgetArcEdge_injective P
          simpa using hEq
        _ = f := by
          simpa [af, ef] using chosenArc_endpoints P ef
    have hfitA :
        Submission.SectorGeometry.FitsOpenHalfPlane n ae.1 := by
      simpa [ae] using hfits e he
    have hfitB :
        Submission.SectorGeometry.FitsOpenHalfPlane n af.1 := by
      simpa [af] using hfits f hf
    have harcs :=
      Submission.SectorGeometry.arcInteriors_disjoint_of_fits_of_common_endpoint
        P n ae.2 af.2 hfitA hfitB hedge hvA hvB
    simpa [chosenArcInterior, heSimple, hfSimple, ae, af] using harcs

end Submission.SectorDrawing
