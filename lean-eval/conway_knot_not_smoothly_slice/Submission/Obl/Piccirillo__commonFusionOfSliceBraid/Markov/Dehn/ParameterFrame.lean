import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.HalfSpace
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.MeridianParameters
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.PlanarSource

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Function Topology Geometry LeanEval.KnotTheory Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

-- The affine retraction computation is adapted from this LOT tree,
-- o022/x0272, 3a6774d, Piccirillo__finitePLHomeomorphOfCompactPolygonPair/SpatialMeridian.lean.
theorem plane_retraction (m : DiskPlane →ᵃ[ℝ] R3) (im : Injective m) :
    ∃ n : R3 →ᵃ[ℝ] DiskPlane, LeftInverse n m := by
  let L := m.linear.leftInverse
  refine ⟨L.toAffineMap - AffineMap.const ℝ R3 (L (m 0)),fun z => ?_⟩
  change L (m z) - L (m 0) = z
  have hz := m.linear_apply_vsub z 0
  simp only [vsub_eq_sub,sub_zero] at hz
  rw [← map_sub,← hz]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (m.linear_injective_iff.mpr im)) z

/-- Plane coordinates for the fixed physical source triangle, including the
test for its marked rim. -/
structure MeridianFrame (D B : Set R3) where
  basis : AffineBasis (Fin 3) ℝ DiskPlane
  lift : DiskPlane →ᵃ[ℝ] R3
  project : R3 →ᵃ[ℝ] DiskPlane
  undo : LeftInverse project lift
  carrier : lift '' convexHull ℝ (range basis) = D
  wall : ∀ w ∈ convexHull ℝ (range basis), lift w ∈ frontier B ↔ w ∈ frontier (convexHull ℝ (range basis))

namespace MeridianFrame
variable {D B : Set R3} (F : MeridianFrame D B)

abbrev triangle := convexHull ℝ (range F.basis)

theorem projected : F.project '' D = F.triangle := by
  refine (congrArg (Set.image F.project) F.carrier.symm).trans ?_
  ext x
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact (F.undo w).symm ▸ hw
  · intro hx
    exact ⟨F.lift x,mem_image_of_mem F.lift hx,F.undo x⟩

theorem source (x : R3) (hx : x ∈ D) : F.lift (F.project x) = x := by
  obtain ⟨w,_,rfl⟩ := F.carrier.symm.subset hx
  rw [F.undo]

theorem rim_iff {x : R3} (hx : x ∈ D) : x ∈ frontier B ↔ F.project x ∈ frontier F.triangle := by
  obtain ⟨w,hw,rfl⟩ := F.carrier.symm.subset hx
  rw [F.undo]
  exact F.wall w hw

theorem regular : closure (interior F.triangle) = F.triangle :=
  ((convex_convexHull ..).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,F.basis.centroid_mem_interior_convexHull⟩).trans ((finite_range F.basis).isCompact_convexHull ℝ).isClosed.closure_eq

def coords {K : SimplicialComplex ℝ R3} (eq : K.space = D) : PlanarCoordinates K :=
  ⟨F.project,F.lift,fun x hx => F.source x (eq.subset hx)⟩
end MeridianFrame

theorem tetrahedral_meridian_frame (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) (D : Set R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3)) : Nonempty (MeridianFrame D (solid t)) := by
  obtain ⟨b,l,il,area,test⟩ := MeridianParameters.tetrahedron_meridian_chart t ind
  obtain ⟨n,undo⟩ := plane_retraction l il
  exact ⟨⟨b,l,n,undo,area.trans mid.symm,fun x hx => (test x hx).2⟩⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
