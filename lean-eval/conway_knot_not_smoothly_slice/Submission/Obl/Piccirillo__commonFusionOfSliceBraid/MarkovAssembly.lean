import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.SpatialPresentation
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.ResolutionEnds
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid

open LeanEval.KnotTheory Lib.BraidLee Lib.BraidBands Lib.RibbonPresentation Lib.OrientedBraidClosure
open Lib.RibbonBoundary SpatialBands

private theorem split_word_valid (b : KnotBraid) (d : ℕ) : (withUnknots (.braid b) d).Valid := by
  obtain ⟨g,hg⟩ := b.word.exists_mem_of_ne_nil b.nonempty
  exact ⟨((b.valid g hg).1.trans (b.valid g hg).2).trans_le (Nat.le_add_right _ _), fun k hk =>
    ⟨(b.valid k hk).1,(b.valid k hk).2.trans_le (Nat.le_add_right _ _)⟩⟩

/-- Join the marked rims of the slice presentation to the two movies through
the knot supplied by the resolution theorem. -/
theorem common_fusion_from_markov
    (markov : ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0)
    (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j := by
  obtain ⟨d,B,top⟩ := slice_presentation b hs
  by_cases pos : 0 < B.bands
  · obtain ⟨j,U,lower,upper,rims⟩ := Piccirillo.resolutionMoviesThroughOneKnot markov d B pos
    have joint := markov _ _ (split_word_valid b d) (movie_target_valid upper) (top.trans rims)
    have diskPos := disks_pos B
    have src : withUnknots .unknot (B.disks-1) = ⟨B.disks,[]⟩ := by
      change Diagram.mk (1+(B.disks-1)) [] = ⟨B.disks,[]⟩
      congr 1
      omega
    exact ⟨j,⟨d,by simpa [withUnknots] using movie_comp joint (movie_reverse upper)⟩,
      ⟨B.disks-1,by change Movie (withUnknots .unknot _) _ _; rwa [src]⟩⟩
  · obtain ⟨hd,unlink⟩ := no_bands_unlink B (by omega)
    subst d
    have joint := markov _ _ (split_word_valid b 0) (show (⟨1,[]⟩ : Diagram).Valid from ⟨by decide,by simp⟩) (top.trans unlink)
    exact ⟨b,⟨0,by simpa [withUnknots,KnotEnd.diagram] using Movie.refl _ (split_word_valid b 0)⟩,
      ⟨0,by simpa [withUnknots,KnotEnd.diagram] using movie_reverse joint⟩⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid
