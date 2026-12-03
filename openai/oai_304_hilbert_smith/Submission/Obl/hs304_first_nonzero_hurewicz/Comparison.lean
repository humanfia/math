module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology4
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz2
import all Submission.Obl.hs304_first_nonzero_hurewicz.CubicalChains
import all Submission.Obl.hs304_first_nonzero_hurewicz.Equivalence
import all Submission.Obl.hs304_first_nonzero_hurewicz.Forward

/-!
# Comparing suspension with the oriented cube

The prism realization and the vanishing of its discrepancy on based maps are
imported from `LeanPool.HopfProblem`, file `Hurewicz/HigherHurewicz1.lean`,
namespace `FourthHurewicz.CubeSubdivision`. The coordinate and naturality
calculations adapt its fixed-dimensional cube comparison to arbitrary degree.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_nonzero_hurewicz
namespace OrientedHurewicz

open Mathoverflow1973
open HigherHurewicz.CubeTriangulation
open scoped BigOperators

attribute [local instance] PeriodTorusHigherHomology.integerLinearMapModule
  PeriodTorusHigherHomology.integerTensorModule

variable {X : Type} [TopologicalSpace X]

def cubeCoordinates (d : ℕ) : C(unitInterval × CubeN (d + 1), CubeN (d + 2)) where
  toFun z := Cube.insertAt (0 : Fin (d + 2)) (z.1, remainingCoordinates d z.2)
  continuous_toFun := by fun_prop

theorem cubeCoordinates_zero (d : ℕ) (z : unitInterval × CubeN (d + 1)) :
    cubeCoordinates d z 0 = z.1 := by
  simp [cubeCoordinates, Cube.insertAt, Homeomorph.funSplitAt_symm_apply]

theorem cubeCoordinates_succ (d : ℕ) (z : unitInterval × CubeN (d + 1)) (i : Fin (d + 1)) :
    cubeCoordinates d z i.succ = z.2 i := by
  simp [cubeCoordinates, Cube.insertAt, Homeomorph.funSplitAt_symm_apply, remainingCoordinates]

def cubeMap (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x) :
    C(unitInterval × CubeN (d + 1), X) :=
  p.val.comp (cubeCoordinates d)

theorem evaluation_comp_toLoop (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x) :
    (evaluation d x).comp
      ((GenLoop.toLoop (0 : Fin (d + 2)) p).toContinuousMap.prodMap
        (ContinuousMap.id (CubeN (d + 1)))) = cubeMap d p := by
  ext z
  rfl

def productCubeChain (d : ℕ) : FirstHurewicz.Chains (unitInterval × CubeN (d + 1)) (d + 2) :=
  PeriodTorusHigherHomology.crossProductEdge unitInterval (CubeN (d + 1)) (d + 1)
    SecondHurewicz.intervalChain (CubicalChains.fundamentalCubeChain (d + 1))

theorem suspensionOne_toLoop (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x) :
    suspensionOne d x (FirstHurewicz.pathChain (GenLoop.toLoop (0 : Fin (d + 2)) p)) =
      FirstHurewicz.inducedChain (cubeMap d p) (d + 2) (productCubeChain d) := by
  have h := PeriodTorusHigherHomology.crossProductEdge_natural
    (GenLoop.toLoop (0 : Fin (d + 2)) p).toContinuousMap
    (ContinuousMap.id (CubeN (d + 1))) (d + 1)
    SecondHurewicz.intervalChain (CubicalChains.fundamentalCubeChain (d + 1))
  rw [SecondHurewicz.induced_intervalChain, FirstHurewicz.inducedChain_id, LinearMap.id_apply] at h
  change FirstHurewicz.inducedChain (evaluation d x) (d + 2)
    (PeriodTorusHigherHomology.crossProductEdge _ _ (d + 1)
      (FirstHurewicz.pathChain (GenLoop.toLoop (0 : Fin (d + 2)) p))
      (CubicalChains.fundamentalCubeChain (d + 1))) = _
  rw [← h]
  change ((FirstHurewicz.inducedChain (evaluation d x) (d + 2)).comp
    (FirstHurewicz.inducedChain
      ((GenLoop.toLoop (0 : Fin (d + 2)) p).toContinuousMap.prodMap
        (ContinuousMap.id (CubeN (d + 1)))) (d + 2))) (productCubeChain d) = _
  rw [← FirstHurewicz.inducedChain_comp, evaluation_comp_toLoop]

def intervalSimplexChain (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x)
    (e : Equiv.Perm (Fin (d + 1))) : FirstHurewicz.Chains X (d + 2) :=
  FirstHurewicz.inducedChain (cubeMap d p) (d + 2)
    (PeriodTorusHigherHomology.crossProductEdge unitInterval (CubeN (d + 1)) (d + 1)
      SecondHurewicz.intervalChain
      (FirstHurewicz.simplexChain (CubeN (d + 1)) (d + 1) (cubeSimplex e)))

theorem suspensionOne_sum (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x) :
    suspensionOne d x (FirstHurewicz.pathChain (GenLoop.toLoop (0 : Fin (d + 2)) p)) =
      ∑ e : Equiv.Perm (Fin (d + 1)), cubeOrientation e • intervalSimplexChain d p e := by
  rw [suspensionOne_toLoop]
  simp only [productCubeChain, CubicalChains.fundamentalCubeChain, map_sum, map_zsmul,
    intervalSimplexChain]

theorem prismCubeMap_compatible (d : ℕ) (e : Equiv.Perm (Fin (d + 1))) :
    (cubeCoordinates d).comp ((FirstHurewicz.pathSimplex Path.id).prodMap (cubeSimplex e)) =
      FourthHurewicz.CubeSubdivision.prismCubeMap e := by
  apply ContinuousMap.ext
  intro z
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact cubeCoordinates_zero d _
  · change cubeCoordinates d (FirstHurewicz.pathSimplex Path.id z.1, cubeSimplex e z.2) j.succ = _
    rw [cubeCoordinates_succ]
    rfl

theorem intervalSimplexChain_prism (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x)
    (e : Equiv.Perm (Fin (d + 1))) :
    intervalSimplexChain d p e =
      FourthHurewicz.CubeSubdivision.prismCubeRealization p.val e (d + 2)
        (PeriodTorusHigherHomology.formalEdgeCrossProduct (d + 1)
          (SingularMayerVietoris.formalSimplex (fun i : Fin 2 => i))
          (SingularMayerVietoris.formalSimplex (fun j : Fin (d + 2) => j))) := by
  rw [intervalSimplexChain, SecondHurewicz.intervalChain, FirstHurewicz.pathChain,
    PeriodTorusHigherHomology.crossProductEdge_simplex,
    FourthHurewicz.CubeSubdivision.prismCubeRealization_edgeCrossProduct]
  change ((FirstHurewicz.inducedChain (cubeMap d p) (d + 2)).comp
    (FirstHurewicz.inducedChain
      ((FirstHurewicz.pathSimplex Path.id).prodMap (cubeSimplex e)) (d + 2))) _ = _
  rw [← FirstHurewicz.inducedChain_comp]
  change FirstHurewicz.inducedChain
    (p.val.comp ((cubeCoordinates d).comp
      ((FirstHurewicz.pathSimplex Path.id).prodMap (cubeSimplex e)))) (d + 2) _ = _
  rw [prismCubeMap_compatible]

theorem suspensionOne_prism (d : ℕ) {x : X} (p : GenLoop (Fin (d + 2)) X x) :
    suspensionOne d x (FirstHurewicz.pathChain (GenLoop.toLoop (0 : Fin (d + 2)) p)) =
      FourthHurewicz.CubeSubdivision.orientedPrismRealization p.val (d + 2)
        (PeriodTorusHigherHomology.formalEdgeCrossProduct (d + 1)
          (SingularMayerVietoris.formalSimplex (fun i : Fin 2 => i))
          (SingularMayerVietoris.formalSimplex (fun j : Fin (d + 2) => j))) := by
  rw [suspensionOne_sum, FourthHurewicz.CubeSubdivision.orientedPrismRealization_eq_sum]
  simp only [intervalSimplexChain_prism]

/-- For dimensions at least three the cubical suspension is the oriented cube chain. -/
theorem suspensionOne_oriented (n : ℕ) {x : X} (p : GenLoop (Fin (n + 3)) X x) :
    suspensionOne (n + 1) x (FirstHurewicz.pathChain (GenLoop.toLoop (0 : Fin (n + 3)) p)) =
      CubicalChains.cubicalChain p := by
  rw [suspensionOne_prism,
    FourthHurewicz.CubeSubdivision.orientedPrismRealization_edge_eq_standard (n := n) p,
    FourthHurewicz.CubeSubdivision.orientedPrismRealization_standardPrism,
    CubicalChains.cubicalChain_sum]

/-- The constructed homomorphism has the required oriented-cube representative formula. -/
theorem hurewiczHom_represents (n : ℕ) (x : X) :
    HurewiczEquivalence.RepresentsCubes (hurewiczHom (n + 1) x) := by
  intro p
  have hc : pathCubeCycle (n + 1) x (GenLoop.toLoop (0 : Fin (n + 3)) p) =
      CubicalChains.cubeCycle p := by
    apply Subtype.ext
    exact suspensionOne_oriented n p
  change Multiplicative.ofAdd
    (SingularMayerVietoris.ModuleHomology.cycleClass _ _
      (pathCubeCycle (n + 1) x (GenLoop.toLoop (0 : Fin (n + 3)) p))) = _
  rw [hc]

end OrientedHurewicz
end Submission.Obl.hs304_first_nonzero_hurewicz
