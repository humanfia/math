-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PlanarNeighborhood.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.OpenDisk

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion (ModelPlane open_range_disk)

/-- Local planar invariance of domain, with an arbitrary specified
neighborhood of the source point. -/
theorem open_plane_image_near (f : ℝ × ℝ → ℝ × ℝ) (cf : Continuous f) {z : ℝ × ℝ}
    {U : Set (ℝ × ℝ)} (hu : U ∈ 𝓝 z) (inj : InjOn f U) : f '' U ∈ 𝓝 (f z) := by
  let e := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ModelPlane) (F := ℝ × ℝ)
    (by simp [ModelPlane,Module.finrank_prod])).toHomeomorph
  let _ : ChartedSpace ModelPlane (ℝ × ℝ) := e.chartedSpace
  obtain ⟨V,sub,ov,hz⟩ := mem_nhds_iff.mp hu
  let T := e ⁻¹' V
  let g (x : T) := f (e x.val)
  have hg : Function.Injective g := by
    intro x y he
    exact Subtype.ext (e.injective (inj (sub x.2) (sub y.2) he))
  have op := open_range_disk (ov.preimage e.continuous) g ((cf.comp e.continuous).comp continuous_subtype_val) hg
  have ft : f z ∈ range g := ⟨⟨e.symm z,by simpa [T] using hz⟩,by simp [g]⟩
  apply mem_of_superset (op.mem_nhds ft)
  rintro _ ⟨x,rfl⟩
  exact mem_image_of_mem f (sub x.2)

/-- A map from an open disk taking its values in a set with injective
planar coordinates has open image in those coordinates. -/
theorem projected_disk_neighborhood (f : ℝ × ℝ → R3) (cf : Continuous f) (inj : Function.Injective f)
    (j : R3 → ℝ × ℝ) (cj : Continuous j) {A : Set R3} (coord : InjOn j A) {z : ℝ × ℝ}
    (inside : ∀ᶠ x in 𝓝 z, f x ∈ A) : j '' A ∈ 𝓝 (j (f z)) := by
  have ji : InjOn (j ∘ f) (f ⁻¹' A) := fun _ hx _ hy e => inj (coord hx hy e)
  exact mem_of_superset (open_plane_image_near _ (cj.comp cf) inside ji)
    (by rintro _ ⟨x,hx,rfl⟩; exact mem_image_of_mem _ hx)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
