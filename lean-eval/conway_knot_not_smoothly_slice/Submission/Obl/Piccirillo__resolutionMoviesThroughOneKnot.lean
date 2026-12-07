-- Adapted from this LOT tree, o108/x0322 at 44842c1, SpatialMovies.lean
-- and SpatialMovieReduction.lean, the latter adapted from o011 at 29ec25a,
-- Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SpatialFusionMovies.lean.
import Mathlib
import ChallengeDeps
import Submission.Lib.BandedUnlink
import Submission.Lib.BraidLee
import Submission.Lib.OrientedBraidClosure
import Submission.Lib.RibbonBoundary
import Submission.Lib.RibbonPresentation
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.BandMovie
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Euler
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.LowerUnlink
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.DiagramTargets
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.LowerCircuits
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.UpperClocks

open Set Submission.Lib.BandedUnlink Submission.Lib.BraidBands Submission.Lib.BraidLee
open Submission.Lib.OrientedBraidClosure Submission.Lib.RibbonBoundary Submission.Lib.RibbonPresentation

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

open SpatialBands

/-- Starting from a braid reading of the resolution at T, switch the bands in V.
At each joint the two readings of the same oriented link are related by Markov. -/
private theorem add_bands {d : ℕ} {B : Presentation d} (L : Listing B)
    (markov : ∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0)
    (T V : Finset (Fin B.bands)) (a : Diagram) (ha : a.Valid)
    (atT : LinkIsotopic (component a) (L.spatialLoop T)) (apart : Disjoint V T) :
    ∃ z : Diagram, Movie a z V.card ∧ LinkIsotopic (component z) (L.spatialLoop (T ∪ V)) := by
  induction V using Finset.induction_on with
  | empty => exact ⟨a, Movie.refl _ ha, by simpa using atT⟩
  | @insert j V hj ih =>
    have split := Finset.disjoint_insert_left.mp apart
    obtain ⟨z, toZ, atZ⟩ := ih split.2
    obtain ⟨l, r, step, atL, atR⟩ := L.band_movie (T ∪ V) j (by simp [split.1, hj])
    have joint := markov z l (movie_target_valid toZ) (movie_source_valid step) (atZ.trans atL.symm)
    refine ⟨r, by simpa [Finset.card_insert_of_notMem hj] using movie_comp (movie_comp toZ joint) step, ?_⟩
    have union_insert : T ∪ insert j V = insert j (T ∪ V) := by ext; simp
    rwa [union_insert]

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot
open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

/-- Resolve the marked bands through a single circuit. Reading both parts
backwards gives the movies from the disk unlink to the knot and on to the rims. -/
theorem Submission.Piccirillo.resolutionMoviesThroughOneKnot :
    (∀ a z : Diagram, a.Valid → z.Valid → Isotopic a z → Movie a z 0) →
    ∀ (d : ℕ) (B : Presentation d), 0 < B.bands →
    ∃ (k : KnotBraid) (U : Diagram),
      Movie ⟨B.disks, []⟩ ⟨k.strands, k.word⟩ (B.disks - 1) ∧
      Movie ⟨k.strands, k.word⟩ U d ∧ LinkIsotopic (rims d B.spatial false) (component U) := by
  intro markov d B pos
  let L := listing B
  obtain ⟨upper, _, firstMovie, atUpper, _⟩ := L.band_movie ∅ ⟨0, pos⟩ (Finset.notMem_empty _)
  obtain ⟨S, cardS, one⟩ := exists_common_circuit L pos
  obtain ⟨z, toZ, atS⟩ :=
    add_bands L markov ∅ S upper (movie_source_valid firstMovie) atUpper (by simp)
  simp only [Finset.empty_union] at atS
  obtain ⟨w, toW, atAll⟩ :=
    add_bands L markov S Sᶜ z (movie_target_valid toZ) atS disjoint_compl_left
  rw [Finset.union_compl] at atAll
  have single (q r : Side B) : range (L.spatialLoop S q) = range (L.spatialLoop S r) := by
    change range (B.spatial ∘ L.planarLoop S q) = range (B.spatial ∘ L.planarLoop S r)
    rw [range_comp, range_comp, L.unique_frontier S pos one q, L.unique_frontier S pos one r]
  obtain ⟨k, toKnot⟩ := knot_target_of_single_image (movie_target_valid toZ) (L.spatialLoop S) atS single
  let lower : Diagram := ⟨B.disks, []⟩
  have validLower : lower.Valid := ⟨(footDisk B ⟨0, pos⟩ false).pos, by simp [lower]⟩
  obtain ⟨u, simple, ranges, lowerIso⟩ := L.mark_lower pos
  have unlink : LinkIsotopic (L.spatialLoop Finset.univ) (component lower) := by
    refine lowerIso.trans (lower_unlink_of_ranges B pos u simple ?_)
    intro i
    rw [ranges, lowerLoop, range_comp, range_diskBoundaryParam]
  have fromLower := movie_reverse (movie_comp toW (markov w lower (movie_target_valid toW) validLower
    (atAll.trans unlink)))
  have count := presentation_handle_count B
  have cardCompl : Sᶜ.card = B.disks - 1 := by rw [Finset.card_compl, Fintype.card_fin, cardS]; omega
  refine ⟨k, upper, ?_, ?_, (L.upper_link pos).symm.trans atUpper.symm⟩
  · simpa [cardCompl] using movie_comp fromLower toKnot
  · simpa [cardS] using movie_reverse (movie_comp toZ toKnot)
