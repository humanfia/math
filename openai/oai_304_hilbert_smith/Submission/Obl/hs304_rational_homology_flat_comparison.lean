import Mathlib
import ChallengeDeps

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section
namespace Submission.Obl.hs304_rational_homology_flat_comparison

abbrev rationalize : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.extendScalars (Int.castRingHom ℚ)

local instance : rationalize.IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).isLeftAdjoint

local instance : PreservesFiniteLimits rationalize := by
  apply ModuleCat.preservesFiniteLimits_extendScalars_of_flat
  change (algebraMap ℤ ℚ).Flat
  rw [RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)

local instance : rationalize.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Extension of scalars sends the integral coefficient module to the rational one. -/
def coefficientIso : rationalize.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ := by
  letI : Module ℤ ℚ := Module.compHom ℚ (Int.castRingHom ℚ)
  exact (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso

/-- Rational simplicial chains are obtained from integral chains by extension of scalars. -/
def rationalChainIso :
    (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) ⋙
      rationalize.mapHomologicalComplex (ComplexShape.down ℕ) ≅
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ) :=
  SSet.chainComplexFunctorObjCompMapIso rationalize (ModuleCat.of ℤ ℤ) ≪≫
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso coefficientIso

/-- Flat extension of scalars detects the same homology isomorphisms as tensoring homology. -/
theorem rationalize_homology_isIso_iff {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (φ : K ⟶ L) (n : ℕ) :
    IsIso (rationalize.map (HomologicalComplex.homologyMap φ n)) ↔
      IsIso (HomologicalComplex.homologyMap
        ((rationalize.mapHomologicalComplex _).map φ) n) := by
  exact (NatIso.isIso_map_iff (ShortComplex.homologyFunctorIso rationalize)
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).map φ)).symm

end Submission.Obl.hs304_rational_homology_flat_comparison

open Submission.Obl.hs304_rational_homology_flat_comparison in
theorem Submission.hs304_rational_homology_flat_comparison : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (q : ℕ), Function.Bijective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (f)))).hom)) ↔ Function.Bijective (((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom (f)))).hom) := by
  intro X Y _ _ f q
  let sg := TopCat.toSSet.map (TopCat.ofHom f)
  have hi := rationalize_homology_isIso_iff
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map sg) q
  have hc := NatIso.isIso_map_iff
    (Functor.isoWhiskerRight rationalChainIso
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q)) sg
  have h := hi.trans hc
  rw [ConcreteCategory.isIso_iff_bijective, ConcreteCategory.isIso_iff_bijective] at h
  exact h
