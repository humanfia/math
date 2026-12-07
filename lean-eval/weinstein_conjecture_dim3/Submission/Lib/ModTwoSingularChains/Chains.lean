/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Lib.ModTwoSingularChains.Geometry

-- Adapted from: lean-pool:HopfProblem

/-!
Finite mod-two singular chains and their action on continuous maps.

Adapted from the private simplex and subdivision development in
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris`
(LeanPool/HopfProblem/HomologyTheory/SingularMayerVietoris.lean).
-/

noncomputable section

namespace Submission.Lib.ModTwoSingularChains

open Set Function Filter Topology
open scoped SimplexSet

abbrev F := ZMod 2

abbrev SingularSimplex (X : Type*) [TopologicalSpace X] (n : ℕ) := C(Simplex n, X)
abbrev Chains (X : Type*) [TopologicalSpace X] (n : ℕ) := SingularSimplex X n →₀ F

def simplexChain (X : Type*) [TopologicalSpace X] (n : ℕ) (σ : SingularSimplex X n) :
    Chains X n := Finsupp.single σ 1

def chainLift (X : Type*) [TopologicalSpace X] (n : ℕ) {M : Type*} [AddCommGroup M] [Module F M]
    (f : SingularSimplex X n → M) : Chains X n →ₗ[F] M :=
  Finsupp.linearCombination F f

theorem chainLift_simplex (X : Type*) [TopologicalSpace X] (n : ℕ) {M : Type*}
    [AddCommGroup M] [Module F M] (f : SingularSimplex X n → M) (σ : SingularSimplex X n) :
    chainLift X n f (simplexChain X n σ) = f σ := by
  simp [chainLift, simplexChain]

theorem chainMap_ext (X : Type*) [TopologicalSpace X] (n : ℕ) {M : Type*}
    [AddCommGroup M] [Module F M] {f g : Chains X n →ₗ[F] M}
    (h : ∀ σ, f (simplexChain X n σ) = g (simplexChain X n σ)) : f = g :=
  Finsupp.lhom_ext' (fun σ => LinearMap.ext_ring (h σ))

def bd (X : Type*) [TopologicalSpace X] (n : ℕ) : Chains X (n+1) →ₗ[F] Chains X n :=
  chainLift X (n+1) fun σ => ∑ i : Fin (n+2), (-1 : F)^i.val • simplexChain X n (σ.comp (simplexFace n i))

theorem boundary_simplex (X : Type*) [TopologicalSpace X] (n : ℕ) (σ : SingularSimplex X (n+1)) :
    bd X n (simplexChain X (n+1) σ) = ∑ i : Fin (n+2), (-1 : F)^i.val •
      simplexChain X n (σ.comp (simplexFace n i)) := chainLift_simplex .. 

def inducedChain {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)) (n : ℕ) :
    Chains X n →ₗ[F] Chains Y n := Finsupp.lmapDomain F F (fun σ => f.comp σ)

theorem inducedChain_simplex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (n : ℕ) (σ : SingularSimplex X n) :
    inducedChain f n (simplexChain X n σ) = simplexChain Y n (f.comp σ) := by
  simp [inducedChain, simplexChain]

theorem inducedChain_boundary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    (n : ℕ) (c : Chains X (n+1)) : inducedChain f n (bd X n c) = bd Y n (inducedChain f (n+1) c) := by
  refine LinearMap.congr_fun (chainMap_ext X (n+1) (f := (inducedChain f n).comp (bd X n))
    (g := (bd Y n).comp (inducedChain f (n+1))) (fun σ => ?_)) c
  simp only [LinearMap.comp_apply, boundary_simplex, inducedChain_simplex, map_sum, map_smul]
  rfl
theorem
    inducedChain_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    inducedChain (g.comp f) n = (inducedChain g n).comp (inducedChain f n) := by
  apply chainMap_ext X n
  intro σ
  simp only [LinearMap.comp_apply, inducedChain_simplex]
  rfl

end Submission.Lib.ModTwoSingularChains
