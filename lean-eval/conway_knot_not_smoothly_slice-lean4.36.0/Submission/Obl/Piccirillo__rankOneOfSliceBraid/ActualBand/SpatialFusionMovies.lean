-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SpatialFusionMovies.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ResolutionEnds
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.SpatialPresentation
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.DiagramTargets

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open LeanEval.KnotTheory Set Function
open Lib.BandedUnlink Lib.BraidLee Lib.BraidBands Lib.RibbonPresentation Lib.RibbonBoundary
open Lib.OrientedBraidClosure SpatialBands

noncomputable section

/-- The local word statement for one actual, spatially marked band. The two
representatives may be chosen independently of the other bands. -/
def HasBandMovies {d : ℕ} {B : Presentation d} (L : Listing B) : Prop :=
  ∀ (S : Finset (Fin B.bands)) (j : Fin B.bands), j ∉ S →
    ∃ a z : Diagram, Movie a z 1 ∧
      LinkIsotopic (component a) (L.spatialLoop S) ∧ LinkIsotopic (component z) (L.spatialLoop (insert j S))

private theorem add_bands {d : ℕ} {B : Presentation d} (L : Listing B)
    (markov : ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0)
    (localSteps : HasBandMovies L) (T : Finset (Fin B.bands)) (V : Finset (Fin B.bands))
    (a : Diagram) (ha : a.Valid) (atT : LinkIsotopic (component a) (L.spatialLoop T))
    (apart : Disjoint V T) :
    ∃ z : Diagram, Movie a z V.card ∧ LinkIsotopic (component z) (L.spatialLoop (T ∪ V)) := by
  induction V using Finset.induction_on with
  | empty => exact ⟨a,Movie.refl _ ha,by simpa using atT⟩
  | @insert j V hj ih =>
    have split := Finset.disjoint_insert_left.mp apart
    obtain ⟨z,hz,hrep⟩ := ih split.2
    obtain ⟨l,r,step,hl,hr⟩ := localSteps (T ∪ V) j (by simp [split.1,hj])
    have zero := markov z l (movie_target_valid hz) (movie_source_valid step) (hrep.trans hl.symm)
    refine ⟨r,by simpa [Finset.card_insert_of_notMem hj] using movie_comp (movie_comp hz zero) step,?_⟩
    have un : T ∪ insert j V = insert j (T ∪ V) := by ext; simp
    rwa [un]

private theorem split_source_valid (b : KnotBraid) (d : ℕ) : (withUnknots (.braid b) d).Valid := by
  obtain ⟨g,hg⟩ := b.word.exists_mem_of_ne_nil b.nonempty
  have pos := (b.valid g hg).1.trans (b.valid g hg).2
  exact ⟨pos.trans_le (Nat.le_add_right _ _),fun k hk =>
    ⟨(b.valid k hk).1,(b.valid k hk).2.trans_le (Nat.le_add_right _ _)⟩⟩

/-- A sequence of individual spatial saddle movies gives both exact surgery
counts. The two sequences end at the same valid diagram before its
normalization to a knot braid. -/
theorem fusion_from_spatial_steps (b : KnotBraid) {d : ℕ} (B : Presentation d)
    (top : LinkIsotopic (component (withUnknots (.braid b) d)) (rims d B.spatial false))
    (markov : ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0)
    (localSteps : 0 < B.bands → HasBandMovies (listing B)) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j := by
  by_cases positive : 0 < B.bands
  · let L := listing B
    obtain ⟨S,cs,one⟩ := exists_common_circuit L positive
    let upper := withUnknots (.braid b) d
    let lower : Diagram := ⟨B.disks,[]⟩
    have topL : LinkIsotopic (component upper) (L.spatialLoop ∅) := top.trans (L.upper_link positive).symm
    obtain ⟨z,topMovie,atS⟩ := add_bands L markov (localSteps positive) ∅ S upper
      (split_source_valid b d) topL (by simp)
    simp only [Finset.empty_union] at atS
    have vz := movie_target_valid topMovie
    obtain ⟨w,bottomMovie,atAll⟩ := add_bands L markov (localSteps positive) S Sᶜ z vz atS (disjoint_compl_left)
    rw [Finset.union_compl] at atAll
    have vl : lower.Valid := ⟨disks_pos B,by simp [lower]⟩
    have bottom := movie_reverse (movie_comp bottomMovie (markov w lower (movie_target_valid bottomMovie) vl
      (atAll.trans (L.lower_link positive))))
    have single (q r : Side B) : range (L.spatialLoop S q) = range (L.spatialLoop S r) := by
      change range (B.spatial ∘ L.planarLoop S q) = range (B.spatial ∘ L.planarLoop S r)
      rw [range_comp,range_comp,L.unique_frontier S positive one q,L.unique_frontier S positive one r]
    obtain ⟨j,endMovie⟩ := knot_target_of_single_image vz (L.spatialLoop S) atS single
    have count := Counts.presentation_handle_count B
    have diskPos := disks_pos B
    have lowerCount : Sᶜ.card = B.disks-1 := by rw [Finset.card_compl,Fintype.card_fin,cs]; omega
    have lowEq : withUnknots .unknot (B.disks-1) = lower := by
      change Diagram.mk (1+(B.disks-1)) [] = ⟨B.disks,[]⟩
      congr 1
      omega
    exact ⟨j,⟨d,by simpa [upper,cs,withUnknots] using movie_comp topMovie endMovie⟩,
      ⟨B.disks-1,by change Movie (withUnknots .unknot _) _ _; rw [lowEq]
                    simpa [lowerCount] using movie_comp bottom endMovie⟩⟩
  · obtain ⟨hd,unlink⟩ := no_bands_unlink B (by omega)
    subst d
    have m := markov _ _ (split_source_valid b 0) (show (⟨1,[]⟩ : Diagram).Valid from ⟨by decide,by simp⟩)
      (top.trans unlink)
    exact ⟨b,⟨0,by simpa [withUnknots,KnotEnd.diagram] using Movie.refl _ (split_source_valid b 0)⟩,
      ⟨0,by simpa [withUnknots,KnotEnd.diagram] using movie_reverse m⟩⟩

theorem common_fusion_from_band_movies
    (markov : ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0)
    (bandMovie : ∀ d (B : Presentation d), 0 < B.bands → HasBandMovies (listing B))
    (b : KnotBraid) (hs : b.toPL.SmoothlySlice) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j := by
  obtain ⟨d,B,top⟩ := slice_presentation b hs
  exact fusion_from_spatial_steps b B top markov (bandMovie d B)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid
