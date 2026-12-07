-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Caps/DiskBoundary.lean.
-- Adapted from o108/x0322, DiskBoundary.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.ResolutionFrontiers
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Rims
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps

open Function Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.RibbonBoundary Submission.Lib.BandedUnlink
open Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
open Submission.Obl.Piccirillo__matchSplitRims (SimpleLoop unitCircle_simpleLoop unitCircle_range)

noncomputable section

variable {d : ℕ} (B : Presentation d)

theorem disk_embedding (i : Fin B.disks) : Topology.IsEmbedding (B.disk i) := by
  let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp Lib.SliceHandle.disk2_compact
  apply ((B.disk i).continuous.isClosedEmbedding _).isEmbedding
  intro x y h
  exact congrArg Prod.snd (B.embeddedDisks (a₁ := (i,x)) (a₂ := (i,y)) (congrArg B.spatial h))

def diskBoundaryParam (i : Fin B.disks) (t : ℝ) : Plane :=
  B.disk i ⟨unitCircle t, (show unitCircle t ∈ circle1 from unitCircle_range ▸ mem_range_self t).le⟩

theorem range_diskBoundaryParam (i : Fin B.disks) :
    range (diskBoundaryParam B i) = frontier (diskSet B i) := by
  rw [disk_frontier]
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,unitCircle_range ▸ mem_range_self t,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨t,ht⟩ := unitCircle_range.symm ▸ hu
    exact ⟨t,congrArg (B.disk i) (Subtype.ext ht)⟩

theorem foot_subset_disk_frontier (j : Fin B.bands) (s : Bool) :
    foot B j s ⊆ frontier (diskPart d B.band) :=
  region_empty B ▸ foot_on_frontier B (S := ∅) (notMem_empty j) s

theorem diskPart_germ {i : Fin B.disks} {p : Plane} (hp : p ∈ diskSet B i) :
    diskPart d B.band =ᶠ[𝓝 p] diskSet B i :=
  diskPart_near B hp

def lowerLoop (i : Fin B.disks) := B.spatial ∘ diskBoundaryParam B i

theorem lowerLoop_simple (i : Fin B.disks) : SimpleLoop (lowerLoop B i) := by
  let c (t : ℝ) : ↥disk2 := ⟨unitCircle t, (show unitCircle t ∈ circle1 from unitCircle_range ▸ mem_range_self t).le⟩
  have hc : Continuous c := unitCircle_simpleLoop.cont.subtype_mk _
  refine ⟨B.smooth.continuous.comp ((B.disk i).continuous.comp hc), ?_, ?_⟩
  · intro t
    apply congrArg B.spatial
    apply congrArg (B.disk i)
    exact Subtype.ext (unitCircle_simpleLoop.per t)
  · intro x hx y hy eq
    have he := B.embeddedDisks (a₁ := (i,c x)) (a₂ := (i,c y)) eq
    exact unitCircle_simpleLoop.inj hx hy (congrArg (fun p : Fin B.disks × ↥disk2 => p.2.val) he)

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Caps
