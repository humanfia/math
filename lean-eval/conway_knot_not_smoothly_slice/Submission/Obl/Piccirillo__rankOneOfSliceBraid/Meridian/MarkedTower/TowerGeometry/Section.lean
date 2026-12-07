-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TowerGeometry/Section.lean.
-- Adapted from o150/x0392 at 715ed45, TowerGeometry/Section.lean.
-- Adapted from this LOT tree, o156/x0441 ac357a2, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Section.lean.
import Submission.Lib.PolyhedralPairs

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def triangle (p : AffineBasis (Fin 3) ℝ Plane) : Set Plane := convexHull ℝ (range p)

def sectionDisk (t : Fin 4 → R3) : Set R3 :=
  convexHull ℝ ({midpoint ℝ (t 0) (t 1), t 2, t 3} : Set R3)

private def interp {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : AffineBasis (Fin n) ℝ E)
    (v : Fin n → F) : E →ᵃ[ℝ] F :=
  (∑ i, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (v i)).toAffineMap.comp
    (AffineMap.pi b.coord)

private theorem interp_vertex {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : AffineBasis (Fin n) ℝ E)
    (v : Fin n → F) (j : Fin n) : interp b v (b j) = v j := by
  simp [interp, AffineBasis.coord_apply, ite_smul]

private theorem affine_eq_of_vertices {n : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (b : AffineBasis (Fin n) ℝ E)
    {f g : E →ᵃ[ℝ] F} (he : ∀ i, f (b i) = g (b i)) : f = g := by
  apply AffineMap.ext
  intro x
  apply AffineMap.eqOn_affineSpan (s := range b) (fun y ⟨i, hi⟩ => hi ▸ he i)
  rw [b.tot]
  trivial

/-- The first planar vertex goes to the midpoint of the split edge. -/
def sectionMap (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane) :
    Plane →ᵃ[ℝ] R3 :=
  interp p ![midpoint ℝ (b 0) (b 1), b 2, b 3]

/-- Collapse the split edge to the first planar vertex. -/
def sectionProjection (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane) :
    R3 →ᵃ[ℝ] Plane := interp b ![p 0, p 0, p 1, p 2]

theorem leftInverse_sectionMap (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane) :
    Function.LeftInverse (sectionProjection b p) (sectionMap b p) := by
  have he : (sectionProjection b p).comp (sectionMap b p) = AffineMap.id ℝ Plane := by
    apply affine_eq_of_vertices p
    intro i
    fin_cases i <;> simp [sectionMap, sectionProjection, interp_vertex, AffineMap.map_midpoint]
  exact fun x => DFunLike.congr_fun he x

theorem sectionMap_image (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane) :
    sectionMap b p '' triangle p = sectionDisk b := by
  rw [triangle, AffineMap.image_convexHull, ← range_comp]
  congr 1
  change range ((sectionMap b p) ∘ p) = {midpoint ℝ (b 0) (b 1), b 2, b 3}
  rw [show (sectionMap b p) ∘ p = ![midpoint ℝ (b 0) (b 1), b 2, b 3] from
    funext (interp_vertex p _)]
  ext x
  simp [Set.range, Fin.exists_fin_succ, eq_comm]

theorem sectionMap_interior (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (x : Plane) : sectionMap b p x ∈ interior (solid b) ↔ x ∈ interior (triangle p) := by
  let w : Fin 4 → (Plane →ᵃ[ℝ] ℝ) := ![(2 : ℝ)⁻¹ • p.coord 0, (2 : ℝ)⁻¹ • p.coord 0,
      p.coord 1, p.coord 2]
  have hc (i : Fin 4) : (b.coord i).comp (sectionMap b p) = w i := by
    apply affine_eq_of_vertices p
    intro j
    fin_cases j <;> fin_cases i <;>
      simp [sectionMap, w, interp_vertex, AffineMap.map_midpoint] <;>
      norm_num [midpoint_eq_smul_add, smul_eq_mul]
  change sectionMap b p x ∈ interior (convexHull ℝ (range b)) ↔
    x ∈ interior (convexHull ℝ (range p))
  rw [b.interior_convexHull, p.interior_convexHull]
  change (∀ i, 0 < b.coord i (sectionMap b p x)) ↔ ∀ j, 0 < p.coord j x
  simp_rw [show ∀ i, b.coord i (sectionMap b p x) = w i x from
    fun i => DFunLike.congr_fun (hc i) x]
  simp [w, Fin.forall_fin_succ]

theorem sectionDisk_subset_solid (t : Fin 4 → R3) : sectionDisk t ⊆ solid t := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  have hv (i : Fin 4) : t i ∈ solid t := subset_convexHull ℝ _ (mem_range_self i)
  rintro x (rfl | rfl | rfl)
  · exact (convex_convexHull ℝ _).midpoint_mem (hv 0) (hv 1)
  · exact hv 2
  · exact hv 3

theorem sectionMap_frontier (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    {x : Plane} (hx : x ∈ triangle p) :
    sectionMap b p x ∈ frontier (solid b) ↔ x ∈ frontier (triangle p) := by
  have hy := sectionDisk_subset_solid b (sectionMap_image b p ▸ mem_image_of_mem (sectionMap b p) hx)
  exact ⟨fun h => ⟨subset_closure hx, fun hi => h.2 ((sectionMap_interior b p x).2 hi)⟩,
    fun h => ⟨subset_closure hy, fun hi => h.2 ((sectionMap_interior b p x).1 hi)⟩⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry
