-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/PolytopeGauge.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.PolytopeBall
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.RayCells

open Set Filter Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open scoped Topology
namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial

open ConvexPolytope

theorem body_convex (W : Finset ConvexPolytope.Wall) : Convex ℝ (body W) := by
  rintro x hx y hy a b ha hb hab L hL
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx L hL) ha,mul_le_mul_of_nonneg_left (hy L hL) hb,hab]

private theorem body_interior (W : Finset ConvexPolytope.Wall) {x : R3} (h : ∀ L ∈ W, L x < 1) : x ∈ interior (body W) := by
  apply mem_interior_iff_mem_nhds.mpr
  have he (L : W) : ∀ᶠ y in 𝓝 x, L.val y < 1 :=
    (L.val.continuous_of_finiteDimensional.continuousAt.eventually_lt continuousAt_const (h _ L.2))
  filter_upwards [eventually_all.mpr he] with y hy
  exact fun L hL => (hy ⟨L,hL⟩).le

theorem body_nhds (W : Finset ConvexPolytope.Wall) : body W ∈ 𝓝 (0:R3) :=
  mem_interior_iff_mem_nhds.mp (body_interior W (fun L _ => by rw [map_zero]; exact zero_lt_one))

/-- The gauge of a compact convex polytope chooses one of its defining
linear walls. The selected wall is active at the endpoint of the ray. -/
theorem body_gauge_formulas (W : Finset ConvexPolytope.Wall) (hc : IsCompact (body W)) : Formulas (gauge (body W)) := by
  classical
  let D := body W
  let F := insert (0 : R3 →ᵃ[ℝ] ℝ) (W.image LinearMap.toAffineMap)
  refine ⟨F,fun x => ?_⟩
  by_cases hz : x = 0
  · exact ⟨0,Finset.mem_insert_self ..,by simp [hz]⟩
  have hv := body_convex W
  have h0 := body_nhds W
  have he := direction_mem hc hv h0 hz
  have hx := hc.isClosed.frontier_subset he
  have active : ∃ L ∈ W, L (direction D x) = 1 := by
    by_contra! hn
    exact he.2 (body_interior W (fun L hL => lt_of_le_of_ne (hx L hL) (hn L hL)))
  obtain ⟨L,hL,hdir⟩ := active
  refine ⟨L.toAffineMap,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hL),?_⟩
  change L (direction (body W) x) = 1 at hdir
  change gauge (body W) x = L x
  have hp := congrArg L (rescale_direction hc h0 hz)
  simpa only [map_smul,smul_eq_mul,hdir,mul_one] using hp

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
