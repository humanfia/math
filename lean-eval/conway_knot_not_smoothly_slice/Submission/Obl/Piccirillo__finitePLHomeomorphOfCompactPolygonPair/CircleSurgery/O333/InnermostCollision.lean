import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O296.Innermost
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingJordan

noncomputable section

variable [planeFacts : Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
include planeFacts

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_surface_crossing_empty_bigon
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
variable {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.ComponentIndex, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:16-16, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
abbrev ComponentIndex (d : C(Disk, Y)) := ConnectedComponents (collisionPairs id d)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.indexedCurve, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:18-20, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
/-- The source curve indexed without a choice of basepoint. -/
def indexedCurve (d : C(Disk, Y)) (i : ComponentIndex d) : Set Plane :=
  sourcePoint d '' (ConnectedComponents.mk ⁻¹' {i})

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.InteriorComponent, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:22-23, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
def InteriorComponent (d : C(Disk, Y)) (i : ComponentIndex d) : Prop :=
  ∀ v : collisionPairs id d, ConnectedComponents.mk v = i → ‖(v.1.1 : ℂ)‖ < 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.indexedCurve_mk, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:25-28, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
theorem indexedCurve_mk (v : collisionPairs id d) :
    indexedCurve d (ConnectedComponents.mk v) = componentCurve d v := by
  unfold indexedCurve componentCurve
  rw [connectedComponents_preimage_singleton]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.indexedCurve_disjoint, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:30-36, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
theorem indexedCurve_disjoint (hd : GoodImmersion q ρ d) {i j : ComponentIndex d}
    (hij : i ≠ j) : Disjoint (indexedCurve d i) (indexedCurve d j) := by
  apply disjoint_left.mpr
  rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
  have hvw := hd.sourcePoint_isEmbedding.injective h
  subst w
  exact hij (hv.symm.trans hw)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.indexedCurve_isConnected, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:38-42, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
theorem indexedCurve_isConnected (hd : GoodImmersion q ρ d) (i : ComponentIndex d) :
    IsConnected (indexedCurve d i) := by
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [indexedCurve_mk]
  exact isConnected_connectedComponent.image _ hd.sourcePoint_isEmbedding.continuous.continuousOn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings.indexedCurve_isJordan, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:44-52, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
theorem NormalCrossings.indexedCurve_isJordan
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) {i : ComponentIndex d} (hi : InteriorComponent d i) :
    IsJordanCurve (indexedCurve d i) := by
  obtain ⟨v, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [indexedCurve_mk]
  apply hn.componentCurve_isJordan hq hd v
  intro w hw
  exact hi w (ConnectedComponents.coe_eq_coe'.mpr hw)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.InteriorComponent.curve_subset_ball, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:54-58, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
theorem InteriorComponent.curve_subset_ball {i : ComponentIndex d}
    (hi : InteriorComponent d i) : indexedCurve d i ⊆ Metric.ball (0 : Plane) 1 := by
  rintro _ ⟨v, hv, rfl⟩
  simpa only [Metric.mem_ball, dist_zero_right, sourcePoint,
    LinearIsometryEquiv.norm_map] using hi v hv

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.interiorComponent_of_curve_subset_ball, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:60-65, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
theorem interiorComponent_of_curve_subset_ball {i : ComponentIndex d}
    (hi : indexedCurve d i ⊆ Metric.ball (0 : Plane) 1) : InteriorComponent d i := by
  intro v hv
  have := hi (mem_image_of_mem (sourcePoint d) hv)
  simpa only [Metric.mem_ball, dist_zero_right, sourcePoint,
    LinearIsometryEquiv.norm_map] using this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.NormalCrossings.exists_innermost_collision, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/InnermostCollision.lean:67-101, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/InnermostCollision.lean.
/-- Among the interior components, one bounds a disk whose open interior
contains no double points at all, even if other components reach the boundary. -/
theorem NormalCrossings.exists_innermost_collision
    (hn : NormalCrossings q ρ d) (hq : IsLocalHomeomorph q)
    (hd : GoodImmersion q ρ d) (hex : ∃ i : ComponentIndex d, InteriorComponent d i) :
    ∃ i : ComponentIndex d, InteriorComponent d i ∧
      Disjoint (inside (indexedCurve d i)) (range (sourcePoint d)) := by
  have : Finite (ComponentIndex d) := hn.finite_components hq hd
  have : Nonempty {i : ComponentIndex d // InteriorComponent d i} :=
    nonempty_subtype.mpr hex
  obtain ⟨i, hi⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_separator_core_disk_innermost_ball.exists_innermost_jordan_curve
      (fun i : {i : ComponentIndex d // InteriorComponent d i} => indexedCurve d i)
      (fun i => hn.indexedCurve_isJordan hq hd i.property)
      (fun i j hij => indexedCurve_disjoint hd (fun h => hij (Subtype.ext h)))
  refine ⟨i, i.property, disjoint_left.mpr ?_⟩
  rintro x hx ⟨v, rfl⟩
  let j : ComponentIndex d := ConnectedComponents.mk v
  have hvj : sourcePoint d v ∈ indexedCurve d j := ⟨v, rfl, rfl⟩
  by_cases hji : j = i.val
  · exact hx.1 (hji ▸ hvj)
  have hsep := jordan_curve_isSeparating (hn.indexedCurve_isJordan hq hd i.property)
  have hcover : indexedCurve d j ⊆ inside (indexedCurve d i) ∪ outside (indexedCurve d i) := by
    rw [inside_union_outside]
    intro y hy hyi
    exact disjoint_left.mp (indexedCurve_disjoint hd hji) hy hyi
  rcases (indexedCurve_isConnected hd j).isPreconnected.subset_or_subset
    hsep.isOpen_inside hsep.isOpen_outside disjoint_inside_outside hcover with hin | hout
  · have hball : inside (indexedCurve d i) ⊆ Metric.ball (0 : Plane) 1 :=
      subset_union_right.trans
        (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_separator_core_disk_innermost_ball.jordanRegion_subset_unit_ball
          (hn.indexedCurve_isJordan hq hd i.property) i.property.curve_subset_ball)
    have hj : InteriorComponent d j := interiorComponent_of_curve_subset_ball (hin.trans hball)
    exact disjoint_left.mp (hi ⟨j, hj⟩) hx hvj
  · exact disjoint_left.mp disjoint_inside_outside hx (hout hvj)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
