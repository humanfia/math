-- Adapted from this LOT tree, o022/x0272 at e16ff23,
-- Piccirillo__finitePLHomeomorphOfCompactPolygonPair/SpatialMeridian.lean.
import Submission.Lib.PolyhedralPairs
import LeanPool.ClassificationOfSurfaces.Moise.PlaneComplex

open Set Function Topology Filter Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane IsTriangle)
open Submission.Lib.PolyhedralPairs (solid)
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.MeridianParameters
noncomputable section

-- Plane version of the midsection coordinates from same-tree o022, x0075,
-- x0048 commit 6d2d550, MeridianParameters.lean.
private def interpolateVertices {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : AffineBasis ι ℝ E) (v : ι → F) : E →ᵃ[ℝ] F :=
  ∑ i, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (v i)).toAffineMap.comp (a.coord i)

private theorem interpolate_vertex {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : AffineBasis ι ℝ E) (v : ι → F) (j : ι) : interpolateVertices a v (a j) = v j := by
  classical
  simp [interpolateVertices,AffineBasis.coord_apply,ite_smul]

private def sectionVertex (b : AffineBasis (Fin 4) ℝ R3) : Fin 3 → R3 :=
  ![midpoint ℝ (b 0) (b 1),b 2,b 3]

private def sectionWeight (a : AffineBasis (Fin 3) ℝ Plane) : Fin 4 → Plane →ᵃ[ℝ] ℝ :=
  ![(1 / 2 : ℝ) • a.coord 0,(1 / 2 : ℝ) • a.coord 0,a.coord 1,a.coord 2]

private theorem section_coordinate (a : AffineBasis (Fin 3) ℝ Plane) (b : AffineBasis (Fin 4) ℝ R3)
    (i : Fin 4) : (b.coord i).comp (interpolateVertices a (sectionVertex b)) = sectionWeight a i := by
  classical
  apply AffineMap.ext_on a.tot
  rintro _ ⟨j,rfl⟩
  rw [AffineMap.comp_apply,interpolate_vertex]
  fin_cases i <;> fin_cases j <;>
    simp [sectionVertex,sectionWeight,AffineMap.map_midpoint] <;>
    norm_num [midpoint_eq_smul_add]

/-- Affine plane coordinates for the midsection of a tetrahedron.
The frontier in the plane corresponds to the three edges on the boundary of the solid. -/
theorem tetrahedron_meridian_chart (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) :
    ∃ (a : AffineBasis (Fin 3) ℝ Plane) (m : Plane →ᵃ[ℝ] R3), Injective m ∧
      m '' convexHull ℝ (range a) = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) ∧
      ∀ z ∈ convexHull ℝ (range a),
        (m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a))) ∧
        (m z ∈ frontier (solid t) ↔ z ∈ frontier (convexHull ℝ (range a))) := by
  classical
  let b : AffineBasis (Fin 4) ℝ R3 :=
    ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨a⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 3) (k := ℝ) (P := Plane) (by simp)
  let m := interpolateVertices a (sectionVertex b)
  have coord (i : Fin 4) (z : Plane) : b.coord i (m z) = sectionWeight a i z :=
    DFunLike.congr_fun (section_coordinate a b i) z
  have inject : Injective m := by
    intro x y he
    apply a.ext_elem
    intro j
    have h (i : Fin 4) := (coord i x).symm.trans ((congrArg (b.coord i) he).trans (coord i y))
    fin_cases j
    · have h₀ := h 0
      change (1 / 2 : ℝ) * a.coord 0 x = (1 / 2 : ℝ) * a.coord 0 y at h₀
      change a.coord 0 x = a.coord 0 y
      linarith
    · exact h 2
    · exact h 3
  have img : m '' range a = {midpoint ℝ (t 0) (t 1),t 2,t 3} := by
    rw [← range_comp]
    have h : m ∘ a = sectionVertex b := funext (interpolate_vertex a _)
    rw [h]
    change range ![midpoint ℝ (t 0) (t 1),t 2,t 3] = _
    ext x
    simp [Matrix.range_cons,or_comm,or_left_comm,or_assoc]
  have inside (z : Plane) : m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a)) := by
    change m z ∈ interior (convexHull ℝ (range b)) ↔ _
    rw [b.interior_convexHull,a.interior_convexHull]
    change (∀ i, 0 < b.coord i (m z)) ↔ ∀ j, 0 < a.coord j z
    simp_rw [coord]
    simp [Fin.forall_fin_succ,sectionWeight]
  refine ⟨a,m,inject,(m.image_convexHull _).trans (congrArg (convexHull ℝ) img),fun z hz => ⟨inside z,?_⟩⟩
  have mt : m z ∈ solid t := by
    change m z ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    have ha : ∀ j, 0 ≤ a.coord j z := (congrArg (z ∈ ·) a.convexHull_eq_nonneg_coord).mp hz
    change ∀ i, 0 ≤ b.coord i (m z)
    intro i
    rw [coord]
    fin_cases i
    · exact mul_nonneg (by norm_num) (ha 0)
    · exact mul_nonneg (by norm_num) (ha 0)
    · exact ha 1
    · exact ha 2
  have ct := ((finite_range t).isCompact_convexHull ℝ).isClosed
  have ca := ((finite_range a).isCompact_convexHull ℝ).isClosed
  change m z ∈ frontier (convexHull ℝ (range t)) ↔ _
  rw [ct.frontier_eq, ca.frontier_eq]
  change (m z ∈ solid t ∧ m z ∉ interior (solid t)) ↔
    z ∈ convexHull ℝ (range a) ∧ z ∉ interior (convexHull ℝ (range a))
  rw [inside]
  simp [mt,hz]



end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.MeridianParameters
