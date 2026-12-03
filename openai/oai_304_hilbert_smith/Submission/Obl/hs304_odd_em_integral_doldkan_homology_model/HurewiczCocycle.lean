module

public import Mathlib

import all Submission.Obl.hs304_first_nonzero_hurewicz.Normalization
import all Submission.Obl.hs304_rational_em_homology_detection.Cocycle
import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleMap
import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleEvaluation
import all Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleLifting

/-!
# The integral fundamental cocycle from coherent straightening

The accepted first Hurewicz construction assigns a homotopy class to every
straightened simplex and proves that the alternating boundary is annihilated.
Composing it with a specified integral homotopy-group equivalence gives the
chain map needed for the simplicial Dold–Kan comparison.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Limits AlgebraicTopology

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

open Mathoverflow1973
open Submission.Obl.hs304_first_nonzero_hurewicz

noncomputable section

variable {Y : Type} [TopologicalSpace Y]

/-- An integral functional on chains representing the fundamental class. -/
def fundamentalCocycle (d : ℕ) (y : Y) (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ) :
    FirstHurewicz.Chains Y (d + 2) →ₗ[ℤ] ℤ :=
  e.toMonoidHom.toAdditiveLeft.toIntLinearMap.comp D.simplexClassOperator

theorem fundamentalCocycle_boundary (d : ℕ) (y : Y) (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (b : FirstHurewicz.Chains Y (d + 3)) :
    fundamentalCocycle d y D e (((FirstHurewicz.singularComplex Y).d (d + 3) (d + 2)).hom b) = 0 := by
  simp only [fundamentalCocycle, LinearMap.comp_apply, D.simplexClassOperator_boundary, map_zero]

/-- On the triangulated cycle of a based cube, the cocycle is the specified generator map. -/
theorem fundamentalCocycle_cube_sum (d : ℕ) (y : Y) (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (p : GenLoop (Fin (d + 2)) Y y) :
    fundamentalCocycle d y D e
      (∑ s : Equiv.Perm (Fin (d + 2)), HigherHurewicz.CubeTriangulation.cubeOrientation s •
        FirstHurewicz.simplexChain Y (d + 2)
          (p.val.comp (HigherHurewicz.CubeTriangulation.cubeSimplex s))) =
      Multiplicative.toAdd (e (⟦p⟧ : HomotopyGroup.Pi (d + 2) Y y)) := by
  rw [fundamentalCocycle, LinearMap.comp_apply, D.simplexClassOperator_cube_sum]
  rfl

/-- Repackage the two-level straightening with its canonical extension. -/
def straighteningData {n : ℕ} {y : Y} (D : Straightening y n) :
    Submission.Obl.hs304_rational_em_homology_detection.StraighteningData y n where
  lower := D.lower
  middle := D.upper
  upper := D.extension
  lower_zero := D.lower_zero
  middle_zero := D.upper_zero
  upper_zero := D.extension_zero
  lower_const := D.lower_const
  middle_const := D.upper_const
  upper_const := D.extension_const
  lower_face := D.face
  upper_face := D.extension_face
  lower_one smp := ContinuousMap.ext (D.lower_one smp)

/-- The unnormalized fundamental cocycle already has the prescribed based value. -/
theorem fundamentalCocycle_basedSimplex (d : ℕ) (y : Y) (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (d + 2) y) :
    fundamentalCocycle d y D e (FirstHurewicz.simplexChain Y (d + 2) τ.val) =
      Multiplicative.toAdd (e (⟦HigherHurewicz.SimplexGeometry.basedSimplexLoop τ⟧ :
        HomotopyGroup.Pi (d + 2) Y y)) := by
  rw [fundamentalCocycle, LinearMap.comp_apply, D.simplexClassOperator_simplex]
  have h : HigherHurewicz.SimplexGeometry.basedSimplexClass (D.normalizedSimplex τ.val) =
      HigherHurewicz.SimplexGeometry.basedSimplexClass τ :=
    (straighteningData D).normalizedSimplex_class τ
  rw [h]
  rfl

/-- The cocycle as a morphism to the complex concentrated in degree `d + 2`. -/
def fundamentalCocycleChainMap (d : ℕ) (y : Y) (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ) :
    FirstHurewicz.singularComplex Y ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) (d + 2)).obj (ModuleCat.of ℤ ℤ) :=
  HomologicalComplex.mkHomToSingle (ModuleCat.ofHom (fundamentalCocycle d y D e)) (by
    intro i hi
    change d + 2 + 1 = i at hi
    have hi' : i = d + 3 := by simpa [Nat.add_assoc] using hi.symm
    subst i
    ext b
    exact fundamentalCocycle_boundary d y D e b)

/-- A based simplex of odd dimension represents an ordinary singular cycle. -/
theorem basedSimplex_chain_cycle (d : ℕ) (y : Y)
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (d + 2) y) (hodd : Odd (d + 2)) :
    ((FirstHurewicz.singularComplex Y).d (d + 2) (d + 1))
      (FirstHurewicz.simplexChain Y (d + 2) τ.val) = 0 := by
  rw [FirstHurewicz.boundary_simplex]
  have hs : (∑ i : Fin (d + 3), (-1 : ℤ) ^ i.val) = 0 := by
    rw [Fin.sum_neg_one_pow]
    exact ite_eq_left hodd.add_one
  simp only [HigherHurewicz.SimplexGeometry.basedSimplex_face τ]
  -- Integer-multiples argument from LeanPool.HopfProblem.Hurewicz.HigherHurewicz1,
  -- in its private boundary_constantSimplexChain proof.
  simpa only [hs, map_zero, zmultiplesHom_apply] using
    (map_sum (zmultiplesHom (FirstHurewicz.Chains Y (d + 1))
      (FirstHurewicz.simplexChain Y (d + 1) (ContinuousMap.const _ y)))
      (fun i : Fin (d + 3) => (-1 : ℤ) ^ i.val) Finset.univ).symm

/-- The normalized cochain retains the specified value on based odd-dimensional simplices. -/
theorem normalizedFundamentalCocycle_basedSimplex (d : ℕ) (y : Y)
    (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ)
    (τ : HigherHurewicz.SimplexGeometry.BasedSimplex (d + 2) y) (hodd : Odd (d + 2)) :
    normalizedFunctional (d + 2) (fundamentalCocycleChainMap d y D e)
      (FirstHurewicz.simplexChain Y (d + 2) τ.val) =
      Multiplicative.toAdd (e (⟦HigherHurewicz.SimplexGeometry.basedSimplexLoop τ⟧ :
        HomotopyGroup.Pi (d + 2) Y y)) := by
  rw [normalizedFunctional_cycle_coordinate (d + 1) _ _ (basedSimplex_chain_cycle d y τ hodd)]
  simp only [fundamentalCocycleChainMap, HomologicalComplex.mkHomToSingle_f,
    ModuleCat.comp_apply]
  change (HomologicalComplex.singleObjXSelf (.down ℕ) (d + 2) (ModuleCat.of ℤ ℤ)).hom
    ((HomologicalComplex.singleObjXSelf (.down ℕ) (d + 2) (ModuleCat.of ℤ ℤ)).inv
      (fundamentalCocycle d y D e (FirstHurewicz.simplexChain Y (d + 2) τ.val))) = _
  rw [ModuleCat.hom_inv_apply]
  exact fundamentalCocycle_basedSimplex d y D e τ

/-- The normalized fundamental functional has the cocycle hypothesis used for filling. -/
theorem normalizedFundamentalCocycle_boundary (d : ℕ) (y : Y)
    (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ) :
    (normalizedFunctional (d + 2) (fundamentalCocycleChainMap d y D e)).comp
      ((FirstHurewicz.singularComplex Y).d (d + 3) (d + 2)).hom = 0 := by
  ext b
  exact normalizedFunctional_boundary (d + 2) (fundamentalCocycleChainMap d y D e) b

/-- The normalized fundamental functional has the based-value hypothesis used for filling. -/
theorem normalizedFundamentalCocycle_isNormalized (d : ℕ) (y : Y)
    (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ) (hodd : Odd (d + 2)) :
    TopLifting.IsNormalized y e
      (normalizedFunctional (d + 2) (fundamentalCocycleChainMap d y D e)) := by
  intro τ
  exact normalizedFundamentalCocycle_basedSimplex d y D e τ hodd

/-- The singular simplicial comparison associated to the chosen fundamental cocycle. -/
def fundamentalComparisonMap (d : ℕ) (y : Y) (D : Straightening y (d + 1))
    (e : HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℤ) :
    TopCat.toSSet.obj (TopCat.of Y) ⟶ (Abelian.DoldKan.Γ.obj
      ((HomologicalComplex.single AddCommGrpCat (.down ℕ) (d + 2)).obj
        (AddCommGrpCat.of ℤ))) ⋙ forget AddCommGrpCat :=
  cocycleMap (d + 2) (fundamentalCocycleChainMap d y D e)


end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
