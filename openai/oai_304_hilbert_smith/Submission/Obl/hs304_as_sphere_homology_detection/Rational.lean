module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-!
# From integral to rational singular homology

If a continuous map sends every integral singular `n`-cycle to an integral boundary, then the
map it induces on Mathlib's rational singular homology in degree `n`
(`AlgebraicTopology.singularHomologyFunctor` with coefficients `ℚ` in `ModuleCat ℚ`) is zero.

The rational singular chain complex is the extension of scalars along `ℤ → ℚ` of the integral
one (`SSet.chainComplexFunctorObjCompMapIso`), and extension of scalars along the flat map
`ℤ → ℚ` commutes with homology.  The integral chains are those of `LeanPool.HopfProblem`
(`FirstHurewicz.singularComplex`); the cycle-class API of
`LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris` is used through `import all`.
-/

set_option autoImplicit false

open CategoryTheory Limits Mathoverflow1973

noncomputable section

namespace Submission.Obl.hs304_as_sphere_homology_detection

/-- Extension of scalars along `ℤ → ℚ`. -/
private abbrev extQ : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.extendScalars (Int.castRingHom ℚ)

local instance : extQ.IsLeftAdjoint :=
  (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom ℚ)).isLeftAdjoint

private theorem flat_intCast : (Int.castRingHom ℚ).Flat := by
  have h : Int.castRingHom ℚ = algebraMap ℤ ℚ := rfl
  rw [h, RingHom.flat_algebraMap_iff]
  exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)

local instance : PreservesFiniteLimits extQ :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat_intCast

local instance : extQ.Additive := Functor.additive_of_preserves_binary_products _

/-- `ℚ ⊗[ℤ] ℤ ≅ ℚ`. -/
private def extQInt : extQ.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ := by
  letI : Module ℤ ℚ := Module.compHom ℚ (Int.castRingHom ℚ)
  exact LinearEquiv.toModuleIso (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)

/-- The rational simplicial chain functor is the extension of scalars of the integral one. -/
private def chainIso : (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ) ⋙
    extQ.mapHomologicalComplex (ComplexShape.down ℕ) ≅
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ) :=
  SSet.chainComplexFunctorObjCompMapIso extQ (ModuleCat.of ℤ ℤ) ≪≫
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso extQInt

/-- Extension of scalars to `ℚ` of a chain map that is zero on homology is zero on homology. -/
private theorem homologyMap_extQ_eq_zero {K L : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : K ⟶ L)
    (n : ℕ) (h : HomologicalComplex.homologyMap φ n = 0) :
    HomologicalComplex.homologyMap ((extQ.mapHomologicalComplex _).map φ) n = 0 := by
  have hnat := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map φ)
    extQ
  have h' : ShortComplex.homologyMap
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).map φ)
      = 0 := h
  rw [h', Functor.map_zero, Limits.comp_zero] at hnat
  have : HomologicalComplex.homologyMap ((extQ.mapHomologicalComplex _).map φ) n =
      ShortComplex.homologyMap (extQ.mapShortComplex.map
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
          (ComplexShape.down ℕ) n).map φ)) := rfl
  rw [this]
  exact (cancel_mono _).mp (hnat.trans Limits.zero_comp.symm)

/-- A map which is zero on integral singular homology in degree `n` is zero on rational
singular homology in degree `n`. -/
theorem rational_map_eq_zero_of_integral {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (n : ℕ)
    (h : HomologicalComplex.homologyMap (FirstHurewicz.singularChainMap g) n = 0) :
    ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) = 0 := by
  let sg := TopCat.toSSet.map (TopCat.ofHom g)
  have hQ : ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) =
      HomologicalComplex.homologyMap
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map sg) n := rfl
  rw [hQ, ← NatIso.naturality_1 chainIso sg, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp]
  have h0 : HomologicalComplex.homologyMap
      ((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)) ⋙
        extQ.mapHomologicalComplex (ComplexShape.down ℕ)).map sg) n = 0 :=
    homologyMap_extQ_eq_zero (FirstHurewicz.singularChainMap g) n h
  rw [h0, Limits.zero_comp, Limits.comp_zero]
  rfl

attribute [local instance] FirstHurewicz.ChainHomology.shortCycleModule in
/-- A map sending every integral `n`-cycle to an integral boundary is zero on integral singular
homology in degree `n`. -/
theorem integral_map_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (n : ℕ)
    (h : ∀ z : FirstHurewicz.Chains X n, ((FirstHurewicz.singularComplex X).d n (n - 1)).hom z = 0 →
      ∃ b : FirstHurewicz.Chains Y (n + 1),
        ((FirstHurewicz.singularComplex Y).d (n + 1) n).hom b =
          ((FirstHurewicz.singularChainMap g).f n).hom z) :
    HomologicalComplex.homologyMap (FirstHurewicz.singularChainMap g) n = 0 := by
  ext x
  obtain ⟨c, rfl⟩ := SingularMayerVietoris.ModuleHomology.cycleClass_surjective _ n x
  rw [SingularMayerVietoris.ModuleHomology.homologyMap_cycleClass]
  refine (SingularMayerVietoris.ModuleHomology.cycleClass_eq_zero_iff _ n _).mpr ?_
  rw [SingularMayerVietoris.ModuleHomology.mapCycles_val]
  exact h c.1 (SingularMayerVietoris.ModuleHomology.cycle_condition _ n c)

/-- **Integral to rational.** A map sending every integral singular `n`-cycle to an integral
boundary is zero on Mathlib's rational singular homology in degree `n`. -/
public theorem rational_map_eq_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (n : ℕ)
    (h : ∀ z : FirstHurewicz.Chains X n, ((FirstHurewicz.singularComplex X).d n (n - 1)).hom z = 0 →
      ∃ b : FirstHurewicz.Chains Y (n + 1),
        ((FirstHurewicz.singularComplex Y).d (n + 1) n).hom b =
          ((FirstHurewicz.singularChainMap g).f n).hom z) :
    ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom g) = 0 :=
  rational_map_eq_zero_of_integral g n (integral_map_eq_zero g n h)

end Submission.Obl.hs304_as_sphere_homology_detection
