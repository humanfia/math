-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/SurfaceEmptyBigonDetour.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour
section

open Set Metric Topology
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceFillingGraphExtension
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_empty_bigon_detour.diskCircle, obligation o155, Submission/Obl/hs_surface_empty_bigon_detour/DiskFacts.lean:13-16, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_empty_bigon_detour | open Set Metric Topology | open Submission.Obl.hs_surface_filling_graph_extension | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
noncomputable def diskCircle : C(Circle, closedBall (0 : Plane) 1) :=
  ⟨fun z => ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), by
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, Circle.norm_coe]⟩,
    by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_empty_bigon_detour.diskCircle_injective, obligation o155, Submission/Obl/hs_surface_empty_bigon_detour/DiskFacts.lean:18-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_empty_bigon_detour | open Set Metric Topology | open Submission.Obl.hs_surface_filling_graph_extension | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
theorem diskCircle_injective : Function.Injective diskCircle := by
  intro z w h
  exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective (congrArg Subtype.val h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_empty_bigon_detour.range_diskCircle, obligation o155, Submission/Obl/hs_surface_empty_bigon_detour/DiskFacts.lean:22-33, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_empty_bigon_detour | open Set Metric Topology | open Submission.Obl.hs_surface_filling_graph_extension | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
theorem range_diskCircle : range diskCircle =
    {z : closedBall (0 : Plane) 1 | ‖(z : Plane)‖ = 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact (Complex.orthonormalBasisOneI.repr.norm_map (w : ℂ)).trans (Circle.norm_coe w)
  · intro hz
    let w : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm z,
      mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map]; exact hz)⟩
    refine ⟨w, ?_⟩
    apply Subtype.ext
    exact Complex.orthonormalBasisOneI.repr.apply_symm_apply z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_empty_bigon_detour.embedded_disk_regular, obligation o155, Submission/Obl/hs_surface_empty_bigon_detour/DiskFacts.lean:35-44, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_empty_bigon_detour | open Set Metric Topology | open Submission.Obl.hs_surface_filling_graph_extension | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
theorem embedded_disk_regular (d : C(closedBall (0 : Plane) 1, X))
    (hd : Function.Injective d) : closure (interior (range d)) = range d := by
  let a : Fin 1 → C(Disk, X) := fun _ => d
  let r : Fin 1 → ℝ := fun _ => 1
  have hfull : innerClosed a r 0 = range d := by
    apply Subset.antisymm (image_subset_range _ _)
    rintro _ ⟨z, rfl⟩
    exact ⟨z, mem_closedBall_zero_iff.mp z.property, rfl⟩
  rw [← hfull, interior_innerClosed a (fun _ => hd) r (fun _ => ⟨zero_lt_one, le_rfl⟩),
    closure_innerOpen a r (fun _ => ⟨zero_lt_one, le_rfl⟩)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_empty_bigon_detour.embedded_disk_frontier_circle, obligation o155, Submission/Obl/hs_surface_empty_bigon_detour/DiskFacts.lean:46-56, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_empty_bigon_detour | open Set Metric Topology | open Submission.Obl.hs_surface_filling_graph_extension | variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X]
theorem embedded_disk_frontier_circle (d : C(closedBall (0 : Plane) 1, X))
    (hd : Function.Injective d) : range (d.comp diskCircle) = frontier (range d) := by
  let a : Fin 1 → C(Disk, X) := fun _ => d
  let r : Fin 1 → ℝ := fun _ => 1
  have hfull : innerClosed a r 0 = range d := by
    apply Subset.antisymm (image_subset_range _ _)
    rintro _ ⟨z, rfl⟩
    exact ⟨z, mem_closedBall_zero_iff.mp z.property, rfl⟩
  rw [← hfull, frontier_innerClosed a (fun _ => hd) r (fun _ => ⟨zero_lt_one, le_rfl⟩)]
  change range (d ∘ diskCircle) = _
  rw [range_comp, range_diskCircle]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour
