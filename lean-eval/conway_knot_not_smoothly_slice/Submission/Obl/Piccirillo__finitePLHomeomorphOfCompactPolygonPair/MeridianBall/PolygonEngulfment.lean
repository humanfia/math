-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/PolygonEngulfment.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.MeshEngulfment
import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.AffineSelection
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts

open Set Function Topology Filter LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise
open Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair (selection_eq_of_separated)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- An affine function of one sign throughout a triangle that vanishes at an
interior point vanishes everywhere. -/
private theorem zero_on_monochromatic_triangle (M : TriangleMesh) (T : M.Triangle)
    (a : Plane →ᵃ[ℝ] ℝ) (mono : M.IsMonochromatic a) {x : Plane}
    (hx : x ∈ interior (M.triangleCarrier T.1)) (hz : a x = 0) : ∀ y, a y = 0 := by
  let q : Plane →ᴬ[ℝ] ℝ := ⟨a,a.continuous_of_finiteDimensional⟩
  have localSign : IsLocalExtr q x := by
    rcases mono T.1 T.2 with pos | neg
    · left
      have h : M.triangleCarrier T.1 ⊆ a ⁻¹' Ici 0 :=
        convexHull_min (fun _ ⟨v,hv,e⟩ => e ▸ pos _ hv) ((convex_Ici _).affine_preimage a)
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      change a x ≤ a y
      rw [hz]
      exact h hy
    · right
      have h : M.triangleCarrier T.1 ⊆ a ⁻¹' Iic 0 :=
        convexHull_min (fun _ ⟨v,hv,e⟩ => e ▸ neg _ hv) ((convex_Iic _).affine_preimage a)
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
      change a y ≤ a x
      rw [hz]
      exact h hy
  have eq : q.contLinear = 0 := localSign.hasFDerivAt_eq_zero q.hasFDerivAt
  intro y
  have v : q.contLinear (y-x) = a y - a x := q.contLinear_apply_vsub y x
  simpa only [eq,zero_apply,hz,sub_zero] using v.symm

/-- Cutting the mesh of a polygon along the finitely many coordinate ties of
the affine formulas makes a continuous selection affine on each closed face. -/
theorem mesh_of_polygon_selection (K : PolygonalCircle) (f : Plane → R3)
    (cf : ContinuousOn f K.closedRegion) (F : Finset (Plane →ᵃ[ℝ] R3))
    (ff : ∀ x ∈ K.closedRegion, ∃ L ∈ F, f x = L x) :
    ∃ M : TriangleMesh, M.toPlaneComplex.support = K.closedRegion ∧
      ∀ T : M.Triangle, ∃ L ∈ F, EqOn f L (M.triangleCarrier T.1) := by
  classical
  let diff (a : F × F × Fin 3) : Plane →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) a.2.2).toLinearMap.toAffineMap.comp (a.1.val - a.2.1.val)
  let cuts := (Finset.univ.image diff).toList
  let M := K.closedRegionMesh.refineByLines cuts
  have support : M.toPlaneComplex.support = K.closedRegion :=
    (K.closedRegionMesh.refineByLines_support cuts).trans K.closedRegionMesh_support
  refine ⟨M,support,fun T => ?_⟩
  let S := M.triangleCarrier T.1
  have sub : S ⊆ K.closedRegion := by
    rw [← support,M.support_eq_eraseTriangle_union_triangleCarrier T.2]
    exact subset_union_right
  let U := interior S
  have inU : U ⊆ K.closedRegion := interior_subset.trans sub
  have cv : Convex ℝ S := convex_convexHull ℝ _
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp cv.interior.isPreconnected
  obtain ⟨x,hx⟩ := M.interior_triangleCarrier_nonempty T
  obtain ⟨L,hL,ex⟩ := ff x (inU hx)
  let g (A : Plane →ᵃ[ℝ] R3) (z : U) := A z.val
  have sep (A : Plane →ᵃ[ℝ] R3) (hA : A ∈ F) : g A = g L ∨ ∀ z, g A z ≠ g L z := by
    by_cases eq : A = L
    · exact Or.inl (congrArg g eq)
    right
    intro z ez
    apply eq
    ext y i
    let pair : F × F × Fin 3 := (⟨A,hA⟩,⟨L,hL⟩,i)
    have mc : M.IsMonochromatic (diff pair) :=
      K.closedRegionMesh.refineByLines_isMonochromatic_of_mem cuts
        (by simp [cuts,Finset.mem_image_of_mem diff (Finset.mem_univ pair)])
    have zd : diff pair z.val = 0 := sub_eq_zero.mpr (congrArg (fun v : R3 => v i) ez)
    exact sub_eq_zero.mp (zero_on_monochromatic_triangle M T (diff pair) mc z.2 zd y)
  have eq := selection_eq_of_separated F g (fun z : U => f z.val)
    ((cf.mono inU).domRestrict) (fun A _ => A.continuous_of_finiteDimensional.comp continuous_subtype_val)
    (fun z => ff z.val (inU z.2)) hL (p := ⟨x,hx⟩) ex sep
  have onU : EqOn f L U := fun z hz => congrFun eq ⟨z,hz⟩
  exact ⟨L,hL,onU.of_subset_closure (cf.mono sub) L.continuous_of_finiteDimensional.continuousOn
    interior_subset (M.closure_interior_triangleCarrier T).symm.subset⟩

theorem engulf_polygon_selection (K : PolygonalCircle) (f : Plane → R3)
    (cf : ContinuousOn f K.closedRegion) (inj : InjOn f K.closedRegion)
    (F : Finset (Plane →ᵃ[ℝ] R3)) (ff : ∀ x ∈ K.closedRegion, ∃ L ∈ F, f x = L x)
    {W : Set R3} (hW : IsOpen W) (fw : MapsTo f K.closedRegion W) :
    EngulfedIn (f '' K.closedRegion) W := by
  obtain ⟨M,support,ha⟩ := mesh_of_polygon_selection K f cf F ff
  rw [← support] at cf inj fw ⊢
  exact engulf_embedded_polygon_mesh M K support f cf inj
    (fun T => (ha T).imp fun _ h => h.2) hW fw

/-- A finite-affine disk chart with a polygonal parameter domain suffices for
engulfment. The mesh is chosen to respect that chart. -/
theorem engulf_polygon_chart (K : PolygonalCircle) {P W : Set R3}
    (d : K.closedRegion ≃ₜ P) (df : ChartFormulas d) (hW : IsOpen W) (inside : P ⊆ W) :
    EngulfedIn P W := by
  classical
  let f (x : Plane) := if h : x ∈ K.closedRegion then (d ⟨x,h⟩).val else (0 : R3)
  have ev (x : K.closedRegion) : f x.val = (d x).val := dite_eq_left x.2
  have cont : ContinuousOn f K.closedRegion := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp d.continuous).congr fun x => (ev x).symm)
  have inj : InjOn f K.closedRegion := fun x hx y hy e => congrArg Subtype.val (d.injective (Subtype.ext
    ((ev ⟨x,hx⟩).symm.trans (e.trans (ev ⟨y,hy⟩)))))
  obtain ⟨F,hF⟩ := df
  have ff (x : Plane) (hx : x ∈ K.closedRegion) : ∃ L ∈ F, f x = L x := by
    obtain ⟨L,hL,e⟩ := hF ⟨x,hx⟩
    exact ⟨L,hL,(ev ⟨x,hx⟩).trans e⟩
  have im : f '' K.closedRegion = P := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (ev ⟨x,hx⟩).symm ▸ (d ⟨x,hx⟩).2
    · intro hy
      let x := d.symm ⟨y,hy⟩
      exact ⟨x.val,x.2,(ev x).trans (congrArg Subtype.val (d.apply_symm_apply _))⟩
  rw [← im] at inside ⊢
  exact engulf_polygon_selection K f cont inj F ff hW (image_subset_iff.mp inside)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
