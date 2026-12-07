module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel.Triangles

/-! # Alexander–Whitney evaluations of degree four and six -/

namespace Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel

open Mathoverflow1973 FirstHurewicz SingularMayerVietoris
open scoped ContinuousMap

noncomputable section

private def vertexMap {n m : ℕ} (u : Fin (n+1) → Fin (m+1)) : C(Simplex n, Simplex m) :=
  ⟨SimplexSet.map u, SimplexSet.continuous_map u⟩

private theorem vertexMap_comp {m n p : ℕ} (f : Fin (m+1) → Fin (n+1))
    (g : Fin (n+1) → Fin (p+1)) :
    (vertexMap g).comp (vertexMap f) = vertexMap (g ∘ f) :=
  ContinuousMap.ext (SimplexSet.map_comp_apply f g)

private theorem vertexMap_id (n : ℕ) : vertexMap (id : Fin (n+1) → _) = ContinuousMap.id _ := by
  ext1 s
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ id s.val = s.val
  simp

variable {X : Type} [TopologicalSpace X]

private def atThree (F : SingularSimplex X 2 → ℤ) {n : ℕ} (t : SingularSimplex X n)
    (a b c : Fin (n+1)) := F (t.comp (vertexMap ![a,b,c]))

private lemma atThree_id (F : SingularSimplex X 2 → ℤ) (t : SingularSimplex X 2) :
    atThree F t 0 1 2 = F t := by
  have h : (![0,1,2] : Fin 3 → Fin 3) = id := by decide
  simp [atThree, h, vertexMap_id]

private lemma atThree_comp (F : SingularSimplex X 2 → ℤ) {n m : ℕ} (t : SingularSimplex X n)
    (g : Fin (m+1) → Fin (n+1)) (a b c : Fin (m+1)) :
    atThree F (t.comp (vertexMap g)) a b c = atThree F t (g a) (g b) (g c) := by
  unfold atThree
  rw [ContinuousMap.comp_assoc, vertexMap_comp]
  congr 3
  funext i
  fin_cases i <;> rfl

private def coVal (φ : Chains X 2 →ₗ[ℤ] ℤ) (u : ℤ) (s : SingularSimplex X 2) :=
  φ (simplexChain X 2 s) - u

private theorem tetraRelation (φ : Chains X 2 →ₗ[ℤ] ℤ) (hφ : Closed φ) (u : ℤ)
    {n : ℕ} (s : SingularSimplex X n) (a b c d : Fin (n+1)) :
    let v := atThree (coVal φ u) s
    v b c d - v a c d + v a b d - v a b c = 0 := by
  let t := s.comp (vertexMap ![a,b,c,d])
  have h := hφ (simplexChain X 3 t)
  change φ (((singularComplex X).d 3 2) (simplexChain X 3 t)) = 0 at h
  rw [boundary_simplex] at h
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero] at h
  have face (i : Fin 4) : coVal φ u (t.comp (simplexFace 2 i)) =
      atThree (coVal φ u) s
        ((![a,b,c,d] : Fin 4 → _) (i.succAbove 0))
        ((![a,b,c,d] : Fin 4 → _) (i.succAbove 1))
        ((![a,b,c,d] : Fin 4 → _) (i.succAbove 2)) := by
    rw [← atThree_id (coVal φ u) (t.comp (simplexFace 2 i))]
    change atThree _ (t.comp (vertexMap i.succAbove)) _ _ _ = _
    rw [atThree_comp, atThree_comp]
  have rel : coVal φ u (t.comp (simplexFace 2 0)) - coVal φ u (t.comp (simplexFace 2 1)) +
      coVal φ u (t.comp (simplexFace 2 2)) - coVal φ u (t.comp (simplexFace 2 3)) = 0 := by
    dsimp [coVal]
    norm_num at h
    linarith
  simp only [face] at rel
  exact rel

private def blockVertex {k : ℕ} (j : Fin k) (l : Fin 3) : Fin (2*k+1) :=
  ⟨2*j.val+l.val, by omega⟩

private def cupVal (k : ℕ) (F : SingularSimplex X 2 → ℤ) (s : SingularSimplex X (2*k)) :=
  ∏ j : Fin k, atThree F s (blockVertex j 0) (blockVertex j 1) (blockVertex j 2)

private theorem cupClosed (k : ℕ) (hk : k = 2 ∨ k = 3) (φ : Chains X 2 →ₗ[ℤ] ℤ)
    (hφ : Closed φ) (u : ℤ) : Closed (chainLift X (2*k) (cupVal k (coVal φ u))) := by
  intro b
  let ψ := chainLift X (2*k) (cupVal k (coVal φ u))
  suffices h : ψ.comp (bd X (2*k)) = 0 from LinearMap.congr_fun h b
  apply chainMap_ext
  intro s
  change ψ (((singularComplex X).d _ _) (simplexChain _ _ s)) = 0
  rw [boundary_simplex, map_sum]
  let F := coVal φ u
  have term (i : Fin (2*k+2)) :
      ψ (simplexChain X _ (s.comp (simplexFace _ i))) =
        ∏ j : Fin k, atThree F s (i.succAbove (blockVertex j 0))
          (i.succAbove (blockVertex j 1)) (i.succAbove (blockVertex j 2)) := by
    rw [show ψ = chainLift X (2*k) (cupVal k F) from rfl, chainLift_simplex]
    exact Finset.prod_congr rfl fun j _ ↦ atThree_comp _ _ i.succAbove _ _ _
  simp only [map_zsmul, term]
  rcases hk with rfl | rfl
  · let v := atThree F s
    have h0 := tetraRelation φ hφ u s 0 1 2 3
    have h1 := tetraRelation φ hφ u s 2 3 4 5
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.prod_empty, add_zero, mul_one]
    change (1 : ℤ) • (v 1 2 3 * (v 3 4 5)) +
      ((-1 : ℤ) • (v 0 2 3 * (v 3 4 5)) +
      ((1 : ℤ) • (v 0 1 3 * (v 3 4 5)) +
      ((-1 : ℤ) • (v 0 1 2 * (v 2 4 5)) +
      ((1 : ℤ) • (v 0 1 2 * (v 2 3 5)) +
      ((-1 : ℤ) • (v 0 1 2 * (v 2 3 4))))))) = 0
    change v 1 2 3 - v 0 2 3 + v 0 1 3 - v 0 1 2 = 0 at h0
    change v 3 4 5 - v 2 4 5 + v 2 3 5 - v 2 3 4 = 0 at h1
    simp only [one_zsmul, neg_zsmul]
    linear_combination h0 * v 3 4 5 + v 0 1 2 * h1
  · let v := atThree F s
    have h0 := tetraRelation φ hφ u s 0 1 2 3
    have h1 := tetraRelation φ hφ u s 2 3 4 5
    have h2 := tetraRelation φ hφ u s 4 5 6 7
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.prod_empty, add_zero, mul_one]
    change (1 : ℤ) • (v 1 2 3 * (v 3 4 5 * (v 5 6 7))) +
      ((-1 : ℤ) • (v 0 2 3 * (v 3 4 5 * (v 5 6 7))) +
      ((1 : ℤ) • (v 0 1 3 * (v 3 4 5 * (v 5 6 7))) +
      ((-1 : ℤ) • (v 0 1 2 * (v 2 4 5 * (v 5 6 7))) +
      ((1 : ℤ) • (v 0 1 2 * (v 2 3 5 * (v 5 6 7))) +
      ((-1 : ℤ) • (v 0 1 2 * (v 2 3 4 * (v 4 6 7))) +
      ((1 : ℤ) • (v 0 1 2 * (v 2 3 4 * (v 4 5 7))) +
      ((-1 : ℤ) • (v 0 1 2 * (v 2 3 4 * (v 4 5 6)))))))))) = 0
    change v 1 2 3 - v 0 2 3 + v 0 1 3 - v 0 1 2 = 0 at h0
    change v 3 4 5 - v 2 4 5 + v 2 3 5 - v 2 3 4 = 0 at h1
    change v 5 6 7 - v 4 6 7 + v 4 5 7 - v 4 5 6 = 0 at h2
    simp only [one_zsmul, neg_zsmul]
    linear_combination h0 * v 3 4 5 * v 5 6 7 + v 0 1 2 * h1 * v 5 6 7 + v 0 1 2 * v 2 3 4 * h2

end
end Submission.Obl.LoopSpace__equatorialActionFiniteKernelCokernel
