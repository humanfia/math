import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SurfaceFusion
import Submission.Obl.Piccirillo__matchCollaredSolidTori.Transport
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set LeanEval.KnotTheory
open Lib.PolyhedralTorus Lib.PolyhedralPairs Lib.SquareTubeGeometry Lib.TorusRegions
open Lib.LocalTorusComparison Lib.TorusChartGluing Lib.RibbonPresentation Lib.BraidLee

/-- The recognition problem restricted to charts inducing the standard core. -/
def SameCoreProducts : Prop :=
  ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube

/-- Shrink both tubes to one small concentric tube in their common interior. -/
theorem local_tube_matching_of_core_products (product : SameCoreProducts) : LocalTubeMatching := by
  apply local_match_of_model
  intro p q hp hq
  obtain ⟨t, ht, hsmall, _⟩ := small_tube_product (interior p.carrier ∩ interior q.carrier)
    (isOpen_interior.inter isOpen_interior)
    (subset_inter (hp ▸ chart_mark_interior p) (hq ▸ chart_mark_interior q))
  have shrink (n : Chart tube) (hn : n.mark = core) (hin : t.carrier ⊆ interior n.carrier) :
      ∃ g : tube ≃ₜ tube, FixesBoundary g ∧ Carries g n.carrier t.carrier := by
    obtain ⟨c, hc, eqc⟩ := Piccirillo__matchCollaredSolidTori.nested_chart_in_model n t hin (ht.trans hn.symm)
    obtain ⟨g, bd, image⟩ := Piccirillo.slideAcrossTubeBoundaryProduct tube n c (product c hc)
    exact ⟨g, bd, eqc ▸ image⟩
  obtain ⟨f, fb, fp⟩ := shrink p hp (hsmall.trans inter_subset_left)
  obtain ⟨g, gb, gq⟩ := shrink q hq (hsmall.trans inter_subset_right)
  refine ⟨f.trans g.symm, ?_, ?_⟩
  · intro x hx
    change g.symm (f x) = x
    rw [fb x hx]
    exact g.symm_apply_eq.mpr (gb x hx).symm
  · intro x
    have h := gq (g.symm (f x))
    rw [g.apply_symm_apply] at h
    exact (fp x).trans h.symm

theorem common_fusion_of_core_products (tubes : SameCoreProducts) (segments : SegmentStraightening)
    (faces : TriangleStraightening) (triangle : TriangleMarkov) (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j :=
  common_fusion_of_surface_straightening (local_tube_matching_of_core_products tubes)
    segments faces triangle b hs

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
