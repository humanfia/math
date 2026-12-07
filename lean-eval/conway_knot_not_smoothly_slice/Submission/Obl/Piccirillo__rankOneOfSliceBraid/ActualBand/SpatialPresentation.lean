-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SpatialPresentation.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialPresentation.MovieCoordinates
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkMotion
import Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.SheetPaths
import Submission.Obl.Piccirillo__matchSplitRims
import Submission.Obl.Piccirillo__bandedUnlinkOfHandleMovie
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
import Submission.Lib.MorseDisks

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.BraidBands Submission.Lib.BraidLee
open Submission.Lib.RibbonBoundary Submission.Lib.RibbonSurface Submission.Lib.OrientedBraidClosure
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

private theorem rim_inside (d : ℕ) : rim d ⊆ domain d := by
  intro x hx
  rcases rim_iff.mp hx with out|⟨i,hi⟩
  · exact Piccirillo__bandWordOfBraidedBoundary.Sheets.outer_rim_in_domain out
  have patch := patchDisk_mono i (by norm_num : (4:ℝ) ≤ 7) hi.le
  refine domain_iff.mpr ⟨openDisk_sub (patchDisk_interior i patch),fun j => ?_⟩
  rcases eq_or_ne i j with rfl|ne
  · exact hi.ge
  · by_contra! h
    exact disjoint_left.mp (patchDisk_disjoint ne) patch (patchDisk_mono j (by norm_num : (4:ℝ) ≤ 7) h.le)

/-- A smoothly slice braid gives an actual spatial disk-and-band presentation.
The oriented rim, including all split extra components, carries the original word. -/
theorem slice_presentation (b : KnotBraid) (hslice : b.toPL.SmoothlySlice) :
    ∃ (d : ℕ) (B : Presentation d),
      LinkIsotopic (component (withUnknots (.braid b) d)) (rims d B.spatial false) := by
  obtain ⟨K,rep,slice⟩ := hslice
  obtain ⟨D,fin,distinct,hessian⟩ := Lib.MorseDisks.exists_morse_slice_disk slice
  obtain ⟨d,F,hs,hi,hd,hh,outer,caps⟩ := Piccirillo.exciseMinimaOfMorseDisk K D fin distinct hessian
  have inj : InjOn (Prod.fst ∘ F) (rim d) := by
    intro x hx y hy he
    have zero (p : Plane) (hp : p ∈ rim d) : (F p).2 = 0 := ((hh.1 p (rim_inside d hp)).2).mpr hp
    exact hi (rim_inside d hx) (rim_inside d hy) (Prod.ext he ((zero x hx).trans (zero y hy).symm))
  obtain ⟨rev,hrev⟩ := Piccirillo.matchSplitRims b d _ hs.fst.continuous.continuousOn inj (outer.symm ▸ rep) caps
  obtain ⟨A,sm,emb,imm,charts,rims_eq⟩ := SpatialPresentation.MovieCoordinates.oriented_movie F hs hi hd hh rev
  obtain ⟨B,spatial⟩ := Piccirillo.bandedUnlinkOfHandleMovie d A sm emb imm charts
  change LinkIsotopic (splitLink b d) (rims d (Prod.fst ∘ F) rev) at hrev
  rw [rims_eq] at hrev
  exact ⟨d,B,((closure_splitLink b d).trans hrev).trans (linkIsotopic_of_linkMotion spatial)⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid
