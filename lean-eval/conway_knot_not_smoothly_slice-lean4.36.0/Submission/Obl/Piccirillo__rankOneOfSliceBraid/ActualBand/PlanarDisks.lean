-- Adapted from this LOT tree, o011/x0328 at 573ba9e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/PlanarDisks.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.HandleIncidence
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Rims

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands

open Set Function LeanEval.KnotTheory Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__collarTriangulatedRegion (ModelPlane open_range_disk)
open Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)

noncomputable section

private def planeEquiv : Plane ≃ₜ ModelPlane :=
  (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ)
    (by simp [Plane, ModelPlane, Module.finrank_prod])).toHomeomorph

/-- A homeomorphism of planar regions carries ambient interior points to
ambient interior points, including when the regions have corners. -/
theorem interior_map {S T : Set Plane} (e : S ≃ₜ T) (x : S)
    (hx : x.val ∈ interior S) : (e x).val ∈ interior T := by
  let U := planeEquiv.symm ⁻¹' interior S
  have op : IsOpen U := isOpen_interior.preimage planeEquiv.symm.continuous
  let p (u : U) : S := ⟨planeEquiv.symm u.val, interior_subset u.2⟩
  have pc : Continuous p := (planeEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have pi : Injective p := fun a b h => Subtype.ext (planeEquiv.symm.injective (congrArg Subtype.val h))
  let f (u : U) : ModelPlane := planeEquiv (e (p u)).val
  have fc : Continuous f := planeEquiv.continuous.comp (continuous_subtype_val.comp (e.continuous.comp pc))
  have fi : Injective f := planeEquiv.injective.comp (Subtype.val_injective.comp (e.injective.comp pi))
  have openImg := (open_range_disk op f fc fi).preimage planeEquiv.continuous
  have sub : planeEquiv ⁻¹' range f ⊆ T := by
    rintro z ⟨u,eq⟩
    exact planeEquiv.injective eq ▸ (e (p u)).property
  let u : U := ⟨planeEquiv x.val, by simpa [U] using hx⟩
  exact interior_maximal sub openImg ⟨u, congrArg (fun y : S => planeEquiv (e y).val)
    (Subtype.ext (planeEquiv.symm_apply_apply _))⟩

theorem interior_map_iff {S T : Set Plane} (e : S ≃ₜ T) (x : S) :
    (e x).val ∈ interior T ↔ x.val ∈ interior S :=
  ⟨fun h => e.symm_apply_apply x ▸ interior_map e.symm (e x) h, interior_map e x⟩

theorem disk2_frontier : frontier disk2 = circle1 := by
  simpa [rim, domain] using frontier_rim 0

variable {d : ℕ} (B : Presentation d)

def diskChart (i : Fin B.disks) : disk2 ≃ₜ diskSet B i := by
  letI : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp Submission.Lib.SliceHandle.disk2_compact
  have inj : Injective (B.disk i) := by
    intro a b eq
    exact congrArg Prod.snd (B.embeddedDisks (a₁ := (i,a)) (a₂ := (i,b)) (congrArg B.spatial eq))
  exact ((B.disk i).continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph

/-- Each planar zero-handle has precisely the circle given by its disk chart
as its frontier, even when the chart is specified only as a continuous map. -/
theorem disk_frontier (i : Fin B.disks) :
    frontier (diskSet B i) = B.disk i '' {u : disk2 | u.val ∈ circle1} := by
  rw [← disk2_frontier]
  ext y
  constructor
  · intro h
    obtain ⟨u,rfl⟩ := (diskSet_closed B i).frontier_subset h
    refine ⟨u, ⟨subset_closure u.2, ?_⟩, rfl⟩
    exact fun hi => h.2 (interior_map (diskChart B i) u hi)
  · rintro ⟨u,hu,rfl⟩
    exact ⟨subset_closure (mem_range_self u), fun h => hu.2 ((interior_map_iff (diskChart B i) u).mp h)⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands
