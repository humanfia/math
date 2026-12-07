module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz1

/-! # The first homology of the path fiber

Choose one path from the base point to every vertex. Modulo boundaries, a singular
edge is the difference of the two chosen paths at its endpoints.
-/

namespace Submission.Obl.Sphere__orientationFiberLowHomology

open Mathoverflow1973 Mathoverflow1973.FirstHurewicz
open scoped ContinuousMap

/-- Simple connectivity makes integral first singular homology trivial. -/
public theorem subsingleton_homology_one (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X]
    (b : X) : Subsingleton
      (((TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ)).homology 1) := by
  let r := PathConnectedSpace.somePath b
  let lift : Chains X 0 →ₗ[ℤ] Chains X 1 := chainLift X 0
    (fun σ ↦ pathChain (r (σ (SimplexSet.vertex (S := ℝ) (0 : Fin 1)))))
  have lift_point (x : X) : lift (pointChain x) = pathChain (r x) :=
    chainLift_simplex X 0 _ (ContinuousMap.const (Simplex 0) x)
  have edge {x y : X} (p : Path x y) :
      chainClass X (pathChain p) = chainClass X (lift (boundaryOne X (pathChain p))) := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic ((r x).trans p) (r y)
    rw [boundaryOne_pathChain, map_sub, lift_point, lift_point]
    apply (chainClass_eq_iff X _ _).2
    refine ⟨concatChain (r x) p + correctedHomotopyChain H, ?_⟩
    rw [map_add, boundaryTwo_concatChain, boundaryTwo_correctedHomotopyChain]
    abel
  have eq : chainClass X = (chainClass X).comp (lift.comp (boundaryOne X)) := by
    apply chainMap_ext X 1
    intro σ
    simpa only [pathChain, pathSimplex_simplexPath, LinearMap.comp_apply] using edge (simplexPath σ)
  have zero (a : SingularH1 X) : a = 0 := by
    obtain ⟨c, rfl⟩ := cycleClass_surjective X a
    apply homologyToChainClass_injective X
    rw [homologyToChainClass_cycleClass, map_zero]
    simpa only [LinearMap.comp_apply, cycles1_boundary, map_zero] using LinearMap.congr_fun eq c.1
  exact ⟨fun a c ↦ (zero a).trans (zero c).symm⟩

end Submission.Obl.Sphere__orientationFiberLowHomology
