module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.Hurewicz.SecondHurewicz
import all LeanPool.HopfProblem.Hurewicz.HigherHurewicz1
import all Submission.Obl.hs304_first_nonzero_hurewicz.Equivalence

/-!
# The degree-two cubical Hurewicz formula

The pinned second Hurewicz map uses the two-triangle square. We identify it
with the oriented cubical cycle used by the arbitrary-dimensional construction.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Submission.Obl.hs304_first_cyclic_homology_comparison

open Mathoverflow1973
open HigherHurewicz.CubeTriangulation
open Submission.Obl.hs304_first_nonzero_hurewicz
open scoped BigOperators

attribute [local instance] PeriodTorusHigherHomology.integerLinearMapModule
  PeriodTorusHigherHomology.integerTensorModule

theorem cubeSimplex_refl_two :
    cubeSimplex (Equiv.refl (Fin 2)) = SecondHurewicz.SimplyConnected.lowerSquareTriangle := by
  ext s i
  fin_cases i <;>
    simp [cubeSimplex, cubeAffineSimplex_coordinate, cubeVertex,
      Fin.sum_univ_succ, SecondHurewicz.SimplyConnected.lowerSquareTriangle_zero,
      SecondHurewicz.SimplyConnected.lowerSquareTriangle_one]

theorem cubeSimplex_swap_two :
    cubeSimplex (Equiv.swap (0 : Fin 2) 1) = SecondHurewicz.SimplyConnected.upperSquareTriangle := by
  ext s i
  fin_cases i <;>
    simp [cubeSimplex, cubeAffineSimplex_coordinate, cubeVertex,
      Fin.sum_univ_succ,
      SecondHurewicz.SimplyConnected.upperSquareTriangle_zero,
      SecondHurewicz.SimplyConnected.upperSquareTriangle_one]

theorem squareChain_eq_cubicalChain {X : Type} [TopologicalSpace X] {x : X}
    (p : GenLoop (Fin 2) X x) :
    SecondHurewicz.squareChain p = CubicalChains.cubicalChain p := by
  classical
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl (Fin 2), Equiv.swap 0 1} := by decide
  rw [SecondHurewicz.SimplyConnected.squareChain_two_triangles,
    CubicalChains.cubicalChain_sum, hperm]
  rw [Finset.sum_pair (show Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 by decide)]
  simp [cubeOrientation, cubeSimplex_refl_two, cubeSimplex_swap_two,
    sub_eq_add_neg]

theorem secondHurewicz_represents {X : Type} [TopologicalSpace X] (x : X) :
    HurewiczEquivalence.RepresentsCubes (SecondHurewicz.hurewiczPi2 x) := by
  intro p
  change Multiplicative.ofAdd
    (SingularMayerVietoris.ModuleHomology.cycleClass (FirstHurewicz.singularComplex X) 2
      (SecondHurewicz.squareCycle p)) = _
  congr 2
  apply Subtype.ext
  exact squareChain_eq_cubicalChain p

end Submission.Obl.hs304_first_cyclic_homology_comparison
