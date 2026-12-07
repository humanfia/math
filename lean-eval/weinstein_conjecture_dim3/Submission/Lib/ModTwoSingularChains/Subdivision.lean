/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Lib.ModTwoSingularChains.Formal

-- Adapted from: lean-pool:HopfProblem

/-!
Realization of subdivision and its chain homotopy on singular chains.

Adapted from the private simplex and subdivision development in
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`
(LeanPool/HopfProblem/HomologyTheory/SingularMayerVietoris.lean).
-/

noncomputable section

namespace Submission.Lib.ModTwoSingularChains

open Set Function Filter Topology
open scoped SimplexSet

def simplexCenter (p : ℕ) : FormalCenter (Simplex p) :=
  fun _ v => simplexBarycenter v

def affineChainMap (p n : ℕ) :
    FormalChains (Simplex p) (n + 1) →ₗ[F]
      Chains (Simplex p) n :=
  formalLift fun v => simplexChain (Simplex p) n (affineSimplex v)

@[local simp]
theorem affineChainMap_simplex (p n : ℕ)
    (v : Fin (n + 1) → Simplex p) :
    affineChainMap p n (formalSimplex v) =
      simplexChain (Simplex p) n (affineSimplex v) :=
  formalLift_simplex _ _

theorem affineChainMap_boundary (p n : ℕ)
    (c : FormalChains (Simplex p) (n + 2)) :
    (bd (Simplex p) n)
        (affineChainMap p (n + 1) c) =
      affineChainMap p n (formalBoundary (n + 1) c) := by
  have h :
    ((bd (Simplex p) n)).comp
        (affineChainMap p (n + 1)) =
      (affineChainMap p n).comp (formalBoundary (n + 1)) := by
    apply formalChains_ext
    intro v
    change
      (bd (Simplex p) n)
          (affineChainMap p (n + 1) (formalSimplex v)) =
        _
    rw [affineChainMap_simplex, boundary_simplex]
    change _ = affineChainMap p n (formalBoundary (n + 1) (formalSimplex v))
    rw [formalBoundary_simplex, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, affineChainMap_simplex, affineSimplex_face]
    rfl
  exact LinearMap.congr_fun h c

theorem inducedChain_affineChainMap {m n p : ℕ}
    (v : Fin (n + 1) → Simplex p)
    (c : FormalChains (Simplex n) (m + 1)) :
    inducedChain (affineSimplex v) m (affineChainMap n m c) =
      affineChainMap p m (formalMap (affineSimplex v) (m + 1) c) := by
  have h :
    (inducedChain (affineSimplex v) m).comp (affineChainMap n m) =
      (affineChainMap p m).comp (formalMap (affineSimplex v) (m + 1)) := by
    apply formalChains_ext
    intro w
    simp only [LinearMap.comp_apply, affineChainMap_simplex, inducedChain_simplex,
      formalMap_simplex, affineSimplex_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem affineChainMap_stdVertices (n : ℕ) :
    affineChainMap n n (formalSimplex (stdVertices n)) =
      simplexChain (Simplex n) n
        (ContinuousMap.id (Simplex n)) := by
  rw [affineChainMap_simplex, affineSimplex_stdVertices]

theorem affineSimplex_preserves_center {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) (m : ℕ)
    (w : Fin (m + 1) → Simplex n) :
    affineSimplex v (simplexCenter n m w) = simplexCenter p m (affineSimplex v ∘ w) :=
  affineSimplex_simplexBarycenter v w


def subdivision (X : Type*) [TopologicalSpace X] (k n : ℕ) :
    Chains X n →ₗ[F] Chains X n :=
  chainLift X n fun σ =>
    inducedChain σ n
      (affineChainMap n n
        ((formalSubdivision (simplexCenter n) (n + 1))^[k] (formalSimplex (stdVertices n))))

@[local simp]
theorem subdivision_simplex (X : Type*) [TopologicalSpace X] (k n : ℕ)
    (σ : SingularSimplex X n) :
    subdivision X k n (simplexChain X n σ) =
      inducedChain σ n
        (affineChainMap n n
          ((formalSubdivision (simplexCenter n) (n + 1))^[k] (formalSimplex (stdVertices n)))) :=
  chainLift_simplex X n _ σ

theorem inducedChain_subdivision {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (k n : ℕ) (c : Chains X n) :
    inducedChain f n (subdivision X k n c) =
      subdivision Y k n (inducedChain f n c) := by
  have h :
    (inducedChain f n).comp (subdivision X k n) =
      (subdivision Y k n).comp (inducedChain f n) := by
    apply chainMap_ext X n
    intro σ
    simp only [LinearMap.comp_apply, subdivision_simplex, inducedChain_simplex]
    rw [inducedChain_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem affineSimplex_comp_stdVertices {n p : ℕ}
    (v : Fin (n + 1) → Simplex p) : affineSimplex v ∘ stdVertices n = v := by
  funext i
  exact affineSimplex_vertex v i

theorem subdivision_affineChainMap (p k n : ℕ)
    (c : FormalChains (Simplex p) (n + 1)) :
    subdivision (Simplex p) k n (affineChainMap p n c) =
      affineChainMap p n ((formalSubdivision (simplexCenter p) (n + 1))^[k] c) := by
  have h :
    (subdivision (Simplex p) k n).comp (affineChainMap p n) =
      (affineChainMap p n).comp ((formalSubdivision (simplexCenter p) (n + 1)) ^ k) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, affineChainMap_simplex, subdivision_simplex,
      pow_apply_eq_iterate]
    rw [inducedChain_affineChainMap,
      formalMap_subdivision_iterate (simplexCenter n) (simplexCenter p) (affineSimplex v)
        (affineSimplex_preserves_center v),
      formalMap_simplex, affineSimplex_comp_stdVertices]
  simpa only [LinearMap.comp_apply, pow_apply_eq_iterate] using LinearMap.congr_fun h c

theorem subdivision_boundary {X : Type*} [TopologicalSpace X] (k n : ℕ)
    (c : Chains X (n + 1)) :
    (bd X n) (subdivision X k (n + 1) c) =
      subdivision X k n ((bd X n) c) := by
  have h :
    ((bd X n)).comp (subdivision X k (n + 1)) =
      (subdivision X k n).comp (bd X n) := by
    apply chainMap_ext X (n + 1)
    intro σ
    change
      (bd X n)
          (subdivision X k (n + 1) (simplexChain X (n + 1) σ)) =
        _
    rw [subdivision_simplex, ← inducedChain_boundary, affineChainMap_boundary,
      formalBoundary_subdivision_iterate, ← subdivision_affineChainMap, inducedChain_subdivision,
      ← affineChainMap_boundary, inducedChain_boundary, affineChainMap_stdVertices,
      inducedChain_simplex, ContinuousMap.comp_id]
    rfl
  exact LinearMap.congr_fun h c

def subdivisionHomotopy (X : Type*) [TopologicalSpace X] (k n : ℕ) :
    Chains X n →ₗ[F] Chains X (n + 1) :=
  chainLift X n fun σ =>
    inducedChain σ (n + 1)
      (affineChainMap n (n + 1)
        (formalSubdivisionIteratedHomotopy (simplexCenter n) k (n + 1)
          (formalSimplex (stdVertices n))))

@[local simp]
theorem subdivisionHomotopy_simplex (X : Type*) [TopologicalSpace X]
    (k n : ℕ) (σ : SingularSimplex X n) :
    subdivisionHomotopy X k n (simplexChain X n σ) =
      inducedChain σ (n + 1)
        (affineChainMap n (n + 1)
          (formalSubdivisionIteratedHomotopy (simplexCenter n) k (n + 1)
            (formalSimplex (stdVertices n)))) :=
  chainLift_simplex X n _ σ

theorem
    inducedChain_subdivisionHomotopy {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (k n : ℕ) (c : Chains X n) :
    inducedChain f (n + 1) (subdivisionHomotopy X k n c) =
      subdivisionHomotopy Y k n (inducedChain f n c) := by
  have h :
    (inducedChain f (n + 1)).comp (subdivisionHomotopy X k n) =
      (subdivisionHomotopy Y k n).comp (inducedChain f n) := by
    apply chainMap_ext X n
    intro σ
    simp only [LinearMap.comp_apply, subdivisionHomotopy_simplex,
      inducedChain_simplex]
    rw [inducedChain_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem subdivisionHomotopy_affineChainMap (p k n : ℕ)
    (c : FormalChains (Simplex p) (n + 1)) :
    subdivisionHomotopy (Simplex p) k n (affineChainMap p n c) =
      affineChainMap p (n + 1)
        (formalSubdivisionIteratedHomotopy (simplexCenter p) k (n + 1) c) := by
  have h :
    (subdivisionHomotopy (Simplex p) k n).comp (affineChainMap p n) =
      (affineChainMap p (n + 1)).comp
        (formalSubdivisionIteratedHomotopy (simplexCenter p) k (n + 1)) := by
    apply formalChains_ext
    intro v
    simp only [LinearMap.comp_apply, affineChainMap_simplex, subdivisionHomotopy_simplex]
    rw [inducedChain_affineChainMap,
      formalMap_subdivisionIteratedHomotopy (simplexCenter n) (simplexCenter p) (affineSimplex v)
        (affineSimplex_preserves_center v),
      formalMap_simplex, affineSimplex_comp_stdVertices]
  exact LinearMap.congr_fun h c


theorem subdivisionHomotopy_boundary_affineChainMap (p k n : ℕ)
    (c : FormalChains (Simplex p) (n + 2)) :
    (bd (Simplex p) (n + 1))
          (subdivisionHomotopy (Simplex p) k (n + 1) (affineChainMap p (n + 1) c)) +
        subdivisionHomotopy (Simplex p) k n
          ((bd (Simplex p) n)
            (affineChainMap p (n + 1) c)) =
      affineChainMap p (n + 1) c -
        subdivision (Simplex p) k (n + 1) (affineChainMap p (n + 1) c) := by
  rw [subdivisionHomotopy_affineChainMap, affineChainMap_boundary, affineChainMap_boundary,
    subdivisionHomotopy_affineChainMap, subdivision_affineChainMap, ← map_add, ← map_sub]
  exact
    congrArg (affineChainMap p (n + 1))
      (formalSubdivisionIteratedHomotopy_boundary (simplexCenter p) k (n + 1) c)


theorem subdivisionHomotopy_boundary {X : Type*} [TopologicalSpace X]
    (k n : ℕ) (c : Chains X (n + 1)) :
    (bd X (n + 1))
          (subdivisionHomotopy X k (n + 1) c) +
        subdivisionHomotopy X k n ((bd X n) c) =
      c - subdivision X k (n + 1) c := by
  have h :
    ((bd X (n + 1))).comp
          (subdivisionHomotopy X k (n + 1)) +
        (subdivisionHomotopy X k n).comp ((bd X n)) =
      LinearMap.id - subdivision X k (n + 1) := by
    apply chainMap_ext X (n + 1)
    intro σ
    have hstd :=
      subdivisionHomotopy_boundary_affineChainMap (n + 1) k n
        (formalSimplex (stdVertices (n + 1)))
    have hσ := congrArg (inducedChain σ (n + 1)) hstd
    simpa only [map_add, map_sub, inducedChain_boundary,
      inducedChain_subdivisionHomotopy, inducedChain_subdivision, affineChainMap_stdVertices,
      inducedChain_simplex, ContinuousMap.comp_id, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply] using hσ
  exact LinearMap.congr_fun h c

end Submission.Lib.ModTwoSingularChains
