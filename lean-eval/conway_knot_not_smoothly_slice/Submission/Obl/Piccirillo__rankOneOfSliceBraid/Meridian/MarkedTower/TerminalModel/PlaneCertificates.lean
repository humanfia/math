-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TerminalModel/PlaneCertificates.lean.
-- Adapted from o150/x0392 at 715ed45, TerminalModel/PlaneCertificates.lean.
-- Adapted from this LOT tree, o022/x0272 f0d0cb5, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/PlaneCertificates.lean.
-- Adapted from same-tree o014, x0025/x0405 at 04837b3, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/PlaneCertificates.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Polygon.PolygonalSchoenflies
import LeanPool.ClassificationOfSurfaces.Moise.LineSubdivision
import LeanPool.ClassificationOfSurfaces.Moise.FinitePLHomeomorph

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel

open Set Filter Function
open LeanEval.Topology.ClassificationOfSurfaces.Moise
open Piccirillo__collarTriangulatedRegion (Formulas AffineCharts)
open scoped Topology

private theorem zero_of_one_side {a : Plane →ᵃ[ℝ] ℝ} {S : Set Plane} {x : Plane}
    (atX : x ∈ interior S) (zero : a x = 0)
    (sign : (∀ y ∈ S, 0 ≤ a y) ∨ (∀ y ∈ S, a y ≤ 0)) : a = 0 := by
  let b : Plane →ᴬ[ℝ] ℝ := ⟨a,a.continuous_of_finiteDimensional⟩
  have nh := mem_interior_iff_mem_nhds.mp atX
  have lin : b.contLinear = 0 := by
    rcases sign with pos|neg
    · have h : IsLocalMin b x := by
        filter_upwards [nh] with y hy using (show a x ≤ a y from zero ▸ pos y hy)
      exact h.hasFDerivAt_eq_zero b.hasFDerivAt
    · have h : IsLocalMax b x := by
        filter_upwards [nh] with y hy using (show a y ≤ a x from zero ▸ neg y hy)
      exact h.hasFDerivAt_eq_zero b.hasFDerivAt
  exact AffineMap.ext_linear (congrArg ContinuousLinearMap.toLinearMap lin) zero

private abbrev PlaneMap := Plane →ᵃ[ℝ] Plane

private noncomputable def difference (a b : PlaneMap) (i : Fin 2) : Plane →ᵃ[ℝ] ℝ :=
  let p := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap
  p.comp a - p.comp b

private theorem one_formula {h : Plane → Plane} (hc : Continuous h) (F : Finset PlaneMap)
    (sel : ∀ x, ∃ a ∈ F, h x = a x) {T : Set Plane} (cv : Convex ℝ T)
    (nonempty : (interior T).Nonempty) (dense : closure (interior T) = T)
    (distinct : ∀ a b : F, ∀ x ∈ interior T, a.val x = b.val x → a = b) :
    IsAffineOn h T := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨a,ha,atX⟩ := sel x
  let A : F := ⟨a,ha⟩
  let Z (b : F) := {y | h y = b.val y}
  have closed (b : F) : IsClosed (Z b) := isClosed_eq hc b.val.continuous_of_finiteDimensional
  let other := ⋃ b : {b : F // b ≠ A}, Z b.val
  have co : IsClosed other := isClosed_iUnion_of_finite fun b => closed b.val
  have cover : interior T ⊆ Z A ∪ other := by
    intro y _
    obtain ⟨b,hb,eq⟩ := sel y
    by_cases same : (⟨b,hb⟩ : F) = A
    · exact Or.inl (same ▸ (show y ∈ Z ⟨b,hb⟩ from eq))
    · exact Or.inr (mem_iUnion.mpr ⟨⟨⟨b,hb⟩,same⟩,eq⟩)
  have inside : interior T ⊆ Z A := by
    intro y hy
    by_contra hn
    obtain ⟨p,hp,hpa,hpb⟩ := isPreconnected_closed_iff.mp cv.interior.isPreconnected (Z A) other
      (closed A) co cover ⟨x,hx,atX⟩ ⟨y,hy,(cover hy).resolve_left hn⟩
    obtain ⟨b,hb⟩ := mem_iUnion.mp hpb
    exact b.2 (distinct b.val A p hp ((show h p = b.val.val p from hb).symm.trans hpa))
  have cov := closure_minimal inside (closed A)
  rw [dense] at cov
  exact ⟨a,fun _ hy => cov hy⟩

private theorem affine_on_mesh {h : Plane → Plane} (hc : Continuous h) (F : Finset PlaneMap)
    (sel : ∀ x, ∃ a ∈ F, h x = a x) (N : TriangleMesh)
    (cut : ∀ (a b : F) (i : Fin 2), N.IsMonochromatic (difference a b i)) :
    ∀ s ∈ N.toPlaneComplex.simplexes, IsAffineOn h (N.toPlaneComplex.cellCarrier s) := by
  intro s hs
  obtain ⟨_,t,ht,st⟩ := N.mem_faces_iff.mp hs
  let T := N.triangleCarrier t
  have apply_cut (a b : F) (i : Fin 2) :
      (∀ y ∈ T, 0 ≤ difference a b i y) ∨ (∀ y ∈ T, difference a b i y ≤ 0) := by
    let L := difference a b i
    rcases cut a b i t ht with nonneg|nonpos
    · exact Or.inl (show T ⊆ L ⁻¹' Ici 0 from convexHull_min (image_subset_iff.mpr nonneg)
        ((convex_Ici (𝕜 := ℝ) 0).affine_preimage L))
    · exact Or.inr (show T ⊆ L ⁻¹' Iic 0 from convexHull_min (image_subset_iff.mpr nonpos)
        ((convex_Iic (𝕜 := ℝ) 0).affine_preimage L))
  have distinct (a b : F) (x) (hx : x ∈ interior T) (eq : a.val x = b.val x) : a = b := by
    apply Subtype.ext
    apply AffineMap.ext
    intro y
    apply PiLp.ext
    intro i
    have ze : difference a b i x = 0 := sub_eq_zero.mpr (congrArg (fun v : Plane => v i) eq)
    have all := congrArg (fun L : Plane →ᵃ[ℝ] ℝ => L y) (zero_of_one_side hx ze (apply_cut a b i))
    exact sub_eq_zero.mp all
  have cv : Convex ℝ T := convex_convexHull ..
  obtain ⟨a,ha⟩ := one_formula hc F sel cv (N.interior_triangleCarrier_nonempty ⟨t,ht⟩)
    (N.closure_interior_triangleCarrier ⟨t,ht⟩) distinct
  exact ⟨a,fun _ hy => ha (convexHull_mono (image_mono (show (s : Set N.Vertex) ⊆ t from st)) hy)⟩

private theorem mesh_for_cuts (M : TriangleMesh) (L : List (Plane →ᵃ[ℝ] ℝ)) :
    ∃ N : TriangleMesh, N.toPlaneComplex.support = M.toPlaneComplex.support ∧
      ∀ g ∈ L, N.IsMonochromatic g :=
  ⟨M.refineByLines L,M.refineByLines_support L,
    fun _ hg => M.refineByLines_isMonochromatic_of_mem L hg⟩

/-- Cutting a mesh along all coordinate differences of the candidate
formulas turns any continuous finite affine selection into a certified
finite PL homeomorphism on that mesh. -/
theorem certificate_of_formulas (h : Plane ≃ₜ Plane) (selection : Formulas h) (M : TriangleMesh) :
    Nonempty (FinitePLHomeomorphOn h M.toPlaneComplex.support) := by
  classical
  obtain ⟨F,choose⟩ := selection
  let d (p : F × F × Fin 2) := difference p.1.val p.2.1.val p.2.2
  let cuts : Finset (Plane →ᵃ[ℝ] ℝ) := Finset.univ.image d
  obtain ⟨N,supp,all⟩ := mesh_for_cuts M cuts.toList
  have cut (a b : F) (i : Fin 2) : N.IsMonochromatic (difference a.val b.val i) :=
    all (d (a,b,i)) (Finset.mem_toList.mpr (Finset.mem_image_of_mem d (Finset.mem_univ (a,b,i))))
  exact ⟨⟨N.toPlaneComplex,supp,N.toPlaneComplex_isPure2,affine_on_mesh h.continuous F choose N cut⟩⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TerminalModel.DiskModel
