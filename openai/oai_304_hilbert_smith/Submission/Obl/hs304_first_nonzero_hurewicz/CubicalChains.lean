module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1

/-!
# Oriented cubical chains

We use the generic triangulation, adjacent-face cancellation, and sign lemmas
from `LeanPool.HopfProblem.Hurewicz.HigherHurewicz1` by import.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_nonzero_hurewicz

namespace CubicalChains

open Mathoverflow1973
open HigherHurewicz.CubeTriangulation
open scoped BigOperators

/-- The singular fundamental chain of the cube, triangulated by permutations. -/
def fundamentalCubeChain (n : ℕ) : FirstHurewicz.Chains (CubeN n) n :=
  ∑ e : Equiv.Perm (Fin n), cubeOrientation e •
    FirstHurewicz.simplexChain (CubeN n) n (cubeSimplex e)

/-- Internal codimension-one faces cancel in the oriented triangulation. -/
theorem internalFaces_cancel (n : ℕ) (i : Fin n) :
    (∑ e : Equiv.Perm (Fin (n + 1)), cubeOrientation e •
      FirstHurewicz.simplexChain (CubeN (n + 1)) n
        ((cubeSimplex e).comp (FirstHurewicz.simplexFace n i.succ.castSucc))) = 0 := by
  apply FourthHurewicz.CubeSubdivision.signed_sum_eq_zero_of_swap_invariant
    i.castSucc i.succ (by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at this
      omega)
  intro e
  exact congrArg (FirstHurewicz.simplexChain (CubeN (n + 1)) n)
    (cubeSimplex_face_swap e i).symm

/-- Only the external facets remain in the boundary of an oriented cube. -/
theorem fundamentalCubeChain_boundary (n : ℕ) :
    ((FirstHurewicz.singularComplex (CubeN (n + 1))).d (n + 1) n).hom
        (fundamentalCubeChain (n + 1)) =
      ∑ e : Equiv.Perm (Fin (n + 1)), cubeOrientation e •
        (FirstHurewicz.simplexChain (CubeN (n + 1)) n
            ((cubeSimplex e).comp (FirstHurewicz.simplexFace n 0)) +
          (-1 : ℤ) ^ (n + 1) • FirstHurewicz.simplexChain (CubeN (n + 1)) n
            ((cubeSimplex e).comp (FirstHurewicz.simplexFace n (Fin.last (n + 1))))) := by
  have hinterior :
      (∑ e : Equiv.Perm (Fin (n + 1)), cubeOrientation e •
        ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) •
          FirstHurewicz.simplexChain (CubeN (n + 1)) n
            ((cubeSimplex e).comp (FirstHurewicz.simplexFace n i.succ.castSucc))) = 0 := by
    calc
      _ = ∑ e : Equiv.Perm (Fin (n + 1)), ∑ i : Fin n,
          (-1 : ℤ) ^ (i.val + 1) •
            (cubeOrientation e • FirstHurewicz.simplexChain (CubeN (n + 1)) n
              ((cubeSimplex e).comp (FirstHurewicz.simplexFace n i.succ.castSucc))) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.sum_zsmul]
        apply Finset.sum_congr rfl
        intro i _
        exact map_zsmul (zsmulAddGroupHom (cubeOrientation e)) _ _
      _ = ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) •
          ∑ e : Equiv.Perm (Fin (n + 1)), cubeOrientation e •
            FirstHurewicz.simplexChain (CubeN (n + 1)) n
              ((cubeSimplex e).comp (FirstHurewicz.simplexFace n i.succ.castSucc)) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_zsmul]
      _ = 0 := by simp only [internalFaces_cancel, zsmul_zero, Finset.sum_const_zero]
  have hsplit (e : Equiv.Perm (Fin (n + 1))) :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        FirstHurewicz.simplexChain (CubeN (n + 1)) n
          ((cubeSimplex e).comp (FirstHurewicz.simplexFace n i))) =
        FirstHurewicz.simplexChain (CubeN (n + 1)) n
          ((cubeSimplex e).comp (FirstHurewicz.simplexFace n 0)) +
        (∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) •
          FirstHurewicz.simplexChain (CubeN (n + 1)) n
            ((cubeSimplex e).comp (FirstHurewicz.simplexFace n i.succ.castSucc))) +
        (-1 : ℤ) ^ (n + 1) • FirstHurewicz.simplexChain (CubeN (n + 1)) n
          ((cubeSimplex e).comp (FirstHurewicz.simplexFace n (Fin.last (n + 1)))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Fin.val_castSucc,
      Fin.val_last, Fin.succ_last, Fin.castSucc_succ]
    abel
  simp only [fundamentalCubeChain, map_sum, map_zsmul, FirstHurewicz.boundary_simplex]
  simp_rw [hsplit, zsmul_add, Finset.sum_add_distrib]
  rw [hinterior]
  simp

/-- A linear evaluation which is constant on boundary simplices kills the cube boundary. -/
theorem fundamentalCubeChain_boundary_image {A : Type*} [AddCommGroup A] [Module ℤ A]
    (n : ℕ) (L : FirstHurewicz.Chains (CubeN (n + 1)) n →ₗ[ℤ] A) (a : A)
    (hL : ∀ σ : C(FirstHurewicz.Simplex n, CubeN (n + 1)),
      (∀ s, σ s ∈ Cube.boundary (Fin (n + 1))) →
        L (FirstHurewicz.simplexChain (CubeN (n + 1)) n σ) = a) :
    L (((FirstHurewicz.singularComplex (CubeN (n + 1))).d (n + 1) n).hom
      (fundamentalCubeChain (n + 1))) = 0 := by
  rw [fundamentalCubeChain_boundary]
  simp only [map_sum, map_zsmul, map_add]
  have hzero (e : Equiv.Perm (Fin (n + 1))) :
      L (FirstHurewicz.simplexChain (CubeN (n + 1)) n
        ((cubeSimplex e).comp (FirstHurewicz.simplexFace n 0))) = a :=
    hL _ (cubeSimplex_face_zero_boundary e)
  have hlast (e : Equiv.Perm (Fin (n + 1))) :
      L (FirstHurewicz.simplexChain (CubeN (n + 1)) n
        ((cubeSimplex e).comp (FirstHurewicz.simplexFace n (Fin.last (n + 1))))) = a :=
    hL _ (cubeSimplex_face_last_boundary e)
  simp_rw [hzero, hlast]
  cases n with
  | zero => simp [zsmul_zero]
  | succ n => exact FourthHurewicz.CubeSubdivision.signed_sum_constant_eq_zero _

/-- Pushing forward the oriented cube along a based cube gives a singular cycle. -/
def cubicalChain {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (p : GenLoop (Fin n) X x) : FirstHurewicz.Chains X n :=
  FirstHurewicz.inducedChain p.val n (fundamentalCubeChain n)

theorem cubicalChain_boundary {X : Type} [TopologicalSpace X] {x : X} (n : ℕ)
    (p : GenLoop (Fin (n + 1)) X x) :
    ((FirstHurewicz.singularComplex X).d (n + 1) n).hom (cubicalChain p) = 0 := by
  rw [cubicalChain, ← FirstHurewicz.inducedChain_boundary]
  apply fundamentalCubeChain_boundary_image n (FirstHurewicz.inducedChain p.val n)
    (FirstHurewicz.simplexChain X n (ContinuousMap.const _ x))
  intro σ hσ
  rw [FirstHurewicz.inducedChain_simplex]
  congr 1
  ext s
  exact p.property _ (hσ s)

end CubicalChains

end Submission.Obl.hs304_first_nonzero_hurewicz
