-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/Section.lean.
import Submission.Lib.PolyhedralPairs

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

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

/-- Within the solid, the section consists of the points with equal weights on the
two ends of the split edge. -/
theorem sectionDisk_eq_weights (b : AffineBasis (Fin 4) ℝ R3) {x : R3} (hx : x ∈ solid b) :
    x ∈ sectionDisk b ↔ b.coord 0 x = b.coord 1 x := by
  let m := midpoint ℝ (b 0) (b 1)
  let S : Set R3 := {m,b 2,b 3}
  constructor
  · intro hxD
    apply AffineMap.eqOn_affineSpan (s := S) _ (convexHull_subset_affineSpan S hxD)
    rintro y (rfl | rfl | rfl)
    · change b.coord 0 (midpoint ℝ (b 0) (b 1)) = b.coord 1 (midpoint ℝ (b 0) (b 1))
      rw [AffineMap.map_midpoint,AffineMap.map_midpoint]
      simp [midpoint_eq_smul_add]
    · simp
    · simp
  · intro h
    let w : Fin 3 → ℝ := ![b.coord 0 x + b.coord 1 x,b.coord 2 x,b.coord 3 x]
    let v : Fin 3 → R3 := ![m,b 2,b 3]
    have hn := (congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).mp hx
    have h₀ (i : Fin 3) : 0 ≤ w i := by
      fin_cases i
      · exact add_nonneg (hn 0) (hn 1)
      · exact hn 2
      · exact hn 3
    have h₁ : ∑ i, w i = 1 := by
      rw [Fin.sum_univ_three]
      exact (Fin.sum_univ_four _).symm.trans (b.sum_coord_apply_eq_one x)
    have hv (i : Fin 3) : v i ∈ sectionDisk b := by
      apply subset_convexHull
      fin_cases i <;> simp [v,m]
    have he : ∑ i, w i • v i = x := by
      conv_rhs => rw [← b.linear_combination_coord_eq_self x,Fin.sum_univ_four]
      rw [Fin.sum_univ_three]
      dsimp [w,v,m]
      simp only [midpoint_eq_smul_add,h,invOf_eq_inv,smul_add,smul_smul]
      module
    exact he ▸ (convex_convexHull ℝ S).sum_mem (fun i _ => h₀ i) h₁ (fun i _ => hv i)

theorem sectionMap_frontier (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    {x : Plane} (hx : x ∈ triangle p) :
    sectionMap b p x ∈ frontier (solid b) ↔ x ∈ frontier (triangle p) := by
  have hy := sectionDisk_subset_solid b (sectionMap_image b p ▸ mem_image_of_mem (sectionMap b p) hx)
  exact ⟨fun h => ⟨subset_closure hx, fun hi => h.2 ((sectionMap_interior b p x).2 hi)⟩,
    fun h => ⟨subset_closure hy, fun hi => h.2 ((sectionMap_interior b p x).1 hi)⟩⟩

/-- Values of the section and its projection on the chosen affine frames. -/
theorem sectionMap_on_vertex (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (i : Fin 3) : sectionMap b p (p i) = ![midpoint ℝ (b 0) (b 1), b 2, b 3] i :=
  interp_vertex p _ i

theorem sectionProjection_on_vertex (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (i : Fin 4) : sectionProjection b p (b i) = ![p 0, p 0, p 1, p 2] i :=
  interp_vertex b _ i

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
