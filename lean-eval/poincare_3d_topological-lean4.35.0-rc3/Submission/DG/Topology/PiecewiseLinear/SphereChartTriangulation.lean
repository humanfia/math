-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/SphereCompactReduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/PlanarRectTriangulation.lean, DifferentialGeometry/Topology/PiecewiseLinear/PartialChartSubdivision.lean, DifferentialGeometry/Topology/PiecewiseLinear/SphereChartTriangulation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.SurfacePointSmoothing
import Submission.DG.Topology.Manifold.PuncturedSphereChart
import Submission.DG.Topology.PlanarJordan.PlanarArcSmoothing
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.Triangulation
import Mathlib.Geometry.Manifold.Instances.Real
import Submission.DG.Topology.PiecewiseLinear.Mesh
import Submission.DG.Topology.Manifold.ChartPartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereCompactReduction.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [IsManifold 𝓘(ℝ, Plane) ∞ S]

theorem exists_smooth_outside_rectangle_sphere
    (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S, g p = h p ∧
      ∃ a : PartialDiffeomorph (𝓡 2) (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Plane ∞,
        a.source = {p}ᶜ ∧ a.target = univ ∧ ∃ R > 0,
          IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g
            (a.symm ''
              DifferentialGeometry.Topology.PlanarJordan.planeOpenRect (-R) R (-R) R)ᶜ := by
  obtain ⟨_, -, -, g, -, hgp, hglocal, -⟩ :=
    h.exists_smooth_at isOpen_univ (mem_univ p)
  obtain ⟨φ, hpφ, hφ⟩ := hglocal
  obtain ⟨a, has, hat⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_smooth_punctured_sphere_chart 2 p
  let C := φ.sourceᶜ
  have hC : IsCompact C := φ.open_source.isClosed_compl.isCompact
  have hCa : C ⊆ a.source := by
    intro x hx
    rw [has]
    intro hxp
    have hxp' : x = p := hxp
    exact hx (hxp'.symm ▸ hpφ)
  have hD : IsCompact (a '' C) :=
    hC.image_of_continuousOn (a.toOpenPartialHomeomorph.continuousOn.mono hCa)
  obtain ⟨R, hR, hDR⟩ := hD.isBounded.subset_ball_lt 0 (0 : Plane)
  have hball : ball (0 : Plane) R ⊆
      DifferentialGeometry.Topology.PlanarJordan.planeOpenRect (-R) R (-R) R := by
    intro v hv
    have h0 := (DifferentialGeometry.Topology.PlanarJordan.planeAbsSub_le_dist v 0 0).trans_lt
      (mem_ball.mp hv)
    have h1 := (DifferentialGeometry.Topology.PlanarJordan.planeAbsSub_le_dist v 0 1).trans_lt
      (mem_ball.mp hv)
    simp only [PiLp.zero_apply, sub_zero, abs_lt] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  refine ⟨g, hgp, a, has, hat, R, hR, ?_⟩
  intro x
  have hxφ : (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈ φ.source := by
    by_contra hx
    exact x.property ⟨a x, hball (hDR ⟨x, hx, rfl⟩), a.left_inv (hCa hx)⟩
  exact ⟨φ, hxφ, hφ⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereCompactReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PlanarRectTriangulation.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PlanarJordan

theorem isHPolytope_planeRect (a b c d : ℝ) : IsHPolytope (planeRect a b c d) := by
  let L : Plane ≃L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have heq : L.symm.toLinearEquiv.toAffineEquiv '' (Icc a b ×ˢ Icc c d) =
      planeRect a b c d := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h0 : (L.symm w) 0 = w.1 := congrArg Prod.fst (L.apply_symm_apply w)
      have h1 : (L.symm w) 1 = w.2 := congrArg Prod.snd (L.apply_symm_apply w)
      change a ≤ (L.symm w) 0 ∧ (L.symm w) 0 ≤ b ∧
        c ≤ (L.symm w) 1 ∧ (L.symm w) 1 ≤ d
      rw [h0, h1]
      exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
    · intro hv
      exact ⟨L v, ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩, L.symm_apply_apply v⟩
  rw [← heq]
  exact (isHPolytope_Icc.prod isHPolytope_Icc).image_affineEquiv _

theorem exists_simplicialComplex_planeRect (a b c d : ℝ) :
    ∃ K : Geometry.SimplicialComplex ℝ Plane,
      K.faces.Finite ∧ K.space = planeRect a b c d :=
  (isHPolytope_planeRect a b c d).isPolyhedron.exists_simplicialComplex

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PlanarRectTriangulation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PartialChartSubdivision.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  [IsManifold (𝓡 2) ∞ N]

theorem exists_isSubdivision_closedStars_subset_chart_preimages
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (e : OpenPartialHomeomorph E N) (hK : K.space ⊆ e.source) :
    ∃ R : Geometry.SimplicialComplex ℝ E, IsSubdivision R K ∧ R.faces.Finite ∧
      ∀ s ∈ R.faces, ∃ y : N,
        (⋃ v ∈ s, closedStar R v) ⊆ e.source ∧
        e '' (⋃ v ∈ s, closedStar R v) ⊆
          (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).source := by
  let U : N → Set E := fun y =>
    e.source ∩ e ⁻¹' (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).source
  have hU (y : N) : IsOpen (((↑) : K.space → E) ⁻¹' U y) :=
    (e.isOpen_inter_preimage (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).open_source).preimage
      continuous_subtype_val
  have hcover : K.space ⊆ ⋃ y, U y := by
    intro z hz
    exact mem_iUnion.mpr ⟨e z, hK hz, mem_extChartAt_source (I := 𝓡 2) (e z)⟩
  obtain ⟨R, hR, hfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_cover K U hU hcover
  refine ⟨R, hR, hfinite, fun s hs => ?_⟩
  obtain ⟨y, hy⟩ := hstars s hs
  refine ⟨y, fun z hz => (hy hz).1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hy hz).2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PartialChartSubdivision.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SphereChartTriangulation.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Homeomorph

open Schoenflies (Plane)
open DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PlanarJordan

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace Plane S]
  [IsManifold (𝓡 2) ∞ S]

theorem exists_finite_chart_triangulation_sphere
    (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ S, g p = h p ∧
      ∃ a : PartialDiffeomorph (𝓡 2) (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) Plane ∞,
        a.source = {p}ᶜ ∧ a.target = univ ∧ ∃ R > 0,
          IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ g
            (a.symm '' planeOpenRect (-R) R (-R) R)ᶜ ∧
          ∃ K : Geometry.SimplicialComplex ℝ Plane,
            K.faces.Finite ∧ K.space = planeRect (-R) R (-R) R ∧
            ∀ s ∈ K.faces, ∃ y : S,
              g '' (a.symm '' (⋃ v ∈ s, closedStar K v)) ⊆
                (extChartAtPartialDiffeomorph (𝓡 2) ∞ y).source := by
  obtain ⟨g, hgp, a, has, hat, R, hR, hlocal⟩ :=
    h.exists_smooth_outside_rectangle_sphere p
  obtain ⟨K, hfinite, hspace⟩ := exists_simplicialComplex_planeRect (-R) R (-R) R
  let _ : Finite K.faces := hfinite.to_subtype
  let e := a.symm.toOpenPartialHomeomorph.trans g.toOpenPartialHomeomorph
  have hKe : K.space ⊆ e.source := by
    intro v _
    exact ⟨by change v ∈ a.target; rw [hat]; trivial, trivial⟩
  obtain ⟨L, hL, hLfinite, hstars⟩ :=
    exists_isSubdivision_closedStars_subset_chart_preimages K e hKe
  refine ⟨g, hgp, a, has, hat, R, hR, hlocal, L, hLfinite, hL.space_eq.trans hspace, ?_⟩
  intro s hs
  obtain ⟨y, -, hy⟩ := hstars s hs
  refine ⟨y, ?_⟩
  rintro z ⟨x, ⟨v, hv, rfl⟩, rfl⟩
  exact hy ⟨v, hv, rfl⟩

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SphereChartTriangulation.lean ======
