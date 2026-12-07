-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ResolutionEnds.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.UpperClocks
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.LowerCircuits
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Caps.LowerUnlink
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.Euler

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary
open Submission.Lib.OrientedBraidClosure

noncomputable section

variable {d : ℕ} {B : Presentation d}

theorem disks_pos (B : Presentation d) : 0 < B.disks := by
  by_cases hb : 0 < B.bands
  · exact (footDisk B ⟨0,hb⟩ false).pos
  let p := Lib.RibbonBoundary.unitCircle 0
  have inD : p ∈ domain d := (Piccirillo__polygonalClosureOfBoundaryClass.rimParameter_mem (d := d) none 0).1
  obtain ⟨i|j,_⟩ := mem_iUnion.mp ((pieces_cover B).symm ▸ inD)
  · exact i.pos
  · exact (hb j.pos).elim

theorem Listing.lower_link (L : Listing B) (hb : 0 < B.bands) :
    LinkIsotopic (L.spatialLoop Finset.univ) (component ⟨B.disks,[]⟩) := by
  obtain ⟨u,hs,hr,iso⟩ := L.mark_lower hb
  apply iso.trans (Caps.lower_unlink_of_ranges B hb u hs ?_)
  intro i
  rw [hr,Caps.lowerLoop,range_comp,Caps.range_diskBoundaryParam]

-- Adapted from o030/x0078, UnknottedDisk.lean at 41ba633.
private theorem round_disk_unlink (f : Plane → R3) (hs : ContDiff ℝ (⊤ : ℕ∞) f)
    (hi : InjOn f disk2) (hd : ∀ x ∈ disk2, Injective (fderiv ℝ f x)) :
    LinkIsotopic (rims 0 f false) (component ⟨1,[]⟩) := by
  let A : Piccirillo__matchSplitRims.Cap := ⟨f,hs,hi,hd⟩
  let one (_ : Fin 1) := A.loop
  have reduce : LinkIsotopic (rims 0 f false) one := by
    refine ⟨Lib.PolygonRounding.identityIsotopy,fun k => ?_,fun _ => ⟨none,carries_id _⟩⟩
    have e : k = none := Subsingleton.elim ..
    exact ⟨0,e ▸ carries_id _⟩
  refine reduce.trans (Caps.empty_braid_of_caps (fun _ => A.simpleLoop)
    Lib.PolygonRounding.identityIsotopy (fun _ => A) (fun _ _ ne => (ne (Subsingleton.elim ..)).elim)
    (fun _ => ?_))
  change id '' range A.loop = _
  rw [image_id,A.loop_range]

/-- With no bands the handle count forces a single disk and no punctures.
The smooth disk from the presentation then gives the crossingless braid. -/
theorem no_bands_unlink (B : Presentation d) (hz : B.bands = 0) :
    d = 0 ∧ LinkIsotopic (rims d B.spatial false) (component ⟨1,[]⟩) := by
  have hc := Counts.presentation_handle_count B
  have hpos := disks_pos B
  obtain rfl : d = 0 := by omega
  have deq : domain 0 = disk2 := by simp [domain]
  have D : diskPart 0 B.band = disk2 := by
    have all_none (i : Fin B.bands) : False := by have hi := i.isLt; omega
    have empty : (⋃ i, B.band i '' (Ioo 0 1 ×ˢ Icc 0 1)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => by obtain ⟨i,_⟩ := mem_iUnion.mp hx; exact all_none i
    simp [diskPart,empty,deq]
  refine ⟨rfl,round_disk_unlink B.spatial B.smooth ?_ (fun x hx => B.immersion x (deq.symm ▸ hx))⟩
  rw [← D,← B.diskCover]
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ e
  exact congrArg (fun z : Fin B.disks × ↥disk2 => B.disk z.1 z.2) (B.embeddedDisks e)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
