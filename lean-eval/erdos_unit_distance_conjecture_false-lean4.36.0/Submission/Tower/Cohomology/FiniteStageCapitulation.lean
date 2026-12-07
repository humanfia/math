import Submission.Tower.Cohomology.FiniteStageIdealDescent
import Mathlib.RingTheory.ClassGroup.ExtendedHom

/-!
# The finite-stage capitulation class and its kernel

The Hilbert-90 generator of a finite-stage unit cocycle gives a descended
fractional ideal of the base field.  This file packages its ideal class and
proves the injectivity direction needed for the tower argument: if that class
is principal, then the original continuous cocycle is a tower-unit
coboundary.
-/

open NumberField
open scoped NumberField nonZeroDivisors

namespace Submission.Tower.TowerUnits

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

noncomputable def finiteStageHilbert90DescendedClass
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    ClassGroup (𝓞 F) :=
  ClassGroup.mk F
    (Units.mk0
      (finiteStageHilbert90DescendedIdeal F hcubic f hf L hvalues)
      (finiteStageHilbert90DescendedIdeal_ne_zero F hcubic f hf L hvalues))

theorem exists_finiteStageUnit_coboundary_of_descendedClass_eq_one
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (hclass : finiteStageHilbert90DescendedClass F hcubic f hf L hvalues = 1) :
    ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
      ∀ σ : L.field ≃ₐ[F] L.field,
        Units.map σ (stageUnitToFieldUnit F L uL) /
            stageUnitToFieldUnit F L uL =
          finiteStageFieldOneCocycleValue F f L hvalues σ := by
  let I := finiteStageHilbert90DescendedIdeal F hcubic f hf L hvalues
  let β := finiteStageHilbert90Generator F hcubic f hf L hvalues
  have hprincipal :
      ((Units.mk0 I
          (finiteStageHilbert90DescendedIdeal_ne_zero
            F hcubic f hf L hvalues) :
        (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule (𝓞 F) F).IsPrincipal := by
    exact ClassGroup.mk_eq_one_iff.mp hclass
  obtain ⟨a, ha⟩ :=
    @Submodule.IsPrincipal.principal
      (𝓞 F) F _ _ _ _ hprincipal
  change (I : Submodule (𝓞 F) F) = (𝓞 F) ∙ a at ha
  have hI : I = FractionalIdeal.spanSingleton (𝓞 F)⁰ a := by
    apply FractionalIdeal.coeToSubmodule_injective
    simpa only [FractionalIdeal.coe_spanSingleton] using ha
  have ha0 : a ≠ 0 := by
    intro ha0
    have hIz : I = 0 := by
      rw [hI, ha0, FractionalIdeal.spanSingleton_zero]
    exact (finiteStageHilbert90DescendedIdeal_ne_zero
      F hcubic f hf L hvalues) hIz
  have hext :=
    extendedHom_finiteStageHilbert90DescendedIdeal
      F hcubic f hf L hvalues
  have hfractionMap :
      IsFractionRing.map
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L.field)) =
        (algebraMap F L.field : F →+* L.field) := by
    apply IsLocalization.ringHom_ext (𝓞 F)⁰
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply]
    calc
      IsFractionRing.map
            (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L.field))
            (algebraMap (𝓞 F) F x) =
          algebraMap (𝓞 L.field) L.field
            (algebraMap (𝓞 F) (𝓞 L.field) x) :=
        IsLocalization.map_eq _ x
      _ = algebraMap (𝓞 F) L.field x :=
        (IsScalarTower.algebraMap_apply
          (𝓞 F) (𝓞 L.field) L.field x).symm
      _ = algebraMap F L.field (algebraMap (𝓞 F) F x) :=
        IsScalarTower.algebraMap_apply (𝓞 F) F L.field x
  have hspan :
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰
          (algebraMap F L.field a) =
        FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (β : L.field) := by
    calc
      _ = FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ a) := by
        rw [FractionalIdeal.extendedHom_spanSingleton]
        rw [hfractionMap]
      _ = FractionalIdeal.extendedHom L.field (𝓞 L.field) I := by
        rw [hI]
      _ = (finiteStageHilbert90PrincipalIdeal
            F hcubic f hf L hvalues :
              FractionalIdeal (𝓞 L.field)⁰ L.field) := by
        exact hext
      _ = _ := by rfl
  obtain ⟨uL, huL⟩ :=
    FractionalIdeal.spanSingleton_eq_spanSingleton.mp hspan
  refine ⟨uL, ?_⟩
  intro σ
  rw [← finiteStageHilbert90Generator_spec F hcubic f hf L hvalues σ]
  rw [← Units.val_inj]
  simp only [div_eq_mul_inv, Units.coe_map, Units.val_mul,
    Units.val_inv_eq_inv_val,
    stageUnitToFieldUnit_coe]
  change σ (uL.val : L.field) / (uL.val : L.field) =
    σ (β : L.field) / (β : L.field)
  have hβ : (uL.val : L.field) * algebraMap F L.field a = (β : L.field) := by
    simpa only [Units.smul_def, Algebra.smul_def] using huL
  rw [← hβ, map_mul, σ.commutes a]
  have hne : algebraMap F L.field a ≠ 0 := (map_ne_zero (algebraMap F L.field)).2 ha0
  rw [mul_div_mul_right _ _ hne]

/-- A cocycle value at an arbitrary tower automorphism is represented by
the finite-stage value at its restriction. -/
theorem stageUnitMap_finiteStageOneCocycleValue_restrict
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (g : TowerGaloisGroup F) :
    stageUnitMap F L
        (finiteStageOneCocycleValue F f L hvalues
          (AlgEquiv.restrictNormalHom L.field g)) = f g := by
  let σ := AlgEquiv.restrictNormalHom L.field g
  let h : L.field.fixingSubgroup :=
    ⟨(stageAutomorphismLift F L σ)⁻¹ * g, by
      rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker]
      simp [σ]⟩
  have hconst := oneCocycle_mul_fixing_eq
    F hcubic f hf L hvalues (stageAutomorphismLift F L σ) h
  have hmul : stageAutomorphismLift F L σ *
      (h : TowerGaloisGroup F) = g := by
    dsimp only [h]
    group
  calc
    stageUnitMap F L
          (finiteStageOneCocycleValue F f L hvalues
            (AlgEquiv.restrictNormalHom L.field g)) =
        f (stageAutomorphismLift F L σ) := by
      simpa only [σ] using
        (stageUnitMap_finiteStageOneCocycleValue
          F f L hvalues σ)
    _ = f (stageAutomorphismLift F L σ * h) := hconst.symm
    _ = f g := congrArg f hmul

theorem stageUnitToFieldUnit_injective
    (L : FiniteStageUnitNorms.Stage F) :
    Function.Injective (stageUnitToFieldUnit F L) := by
  apply Units.map_injective
  exact IsFractionRing.injective (𝓞 L.field) L.field

theorem restrictedStageUnitMap_eq_smul
    (L : FiniteStageUnitNorms.Stage F)
    (g : TowerGaloisGroup F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    restrictedStageUnitMap F L g u =
      AlgEquiv.restrictNormalHom L.field g • u := by
  apply Units.ext
  rfl

/-- If the finite-stage descended ideal class is trivial, the original
continuous tower-unit cocycle is a global unit coboundary. -/
theorem isContinuousOneCoboundary_of_descendedClass_eq_one
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (hclass : finiteStageHilbert90DescendedClass F hcubic f hf L hvalues = 1) :
    ∃ u : TowerUnitGroup F,
      ∀ g : TowerGaloisGroup F, g • u / u = f g := by
  obtain ⟨uL, huL⟩ :=
    exists_finiteStageUnit_coboundary_of_descendedClass_eq_one
      F hcubic f hf L hvalues hclass
  refine ⟨stageUnitMap F L uL, ?_⟩
  intro g
  let σ := AlgEquiv.restrictNormalHom L.field g
  have hfinite : σ • uL / uL =
      finiteStageOneCocycleValue F f L hvalues σ := by
    apply stageUnitToFieldUnit_injective F L
    simpa only [finiteStageFieldOneCocycleValue, map_div,
      stageUnitToFieldUnit_smul] using huL σ
  calc
    g • stageUnitMap F L uL / stageUnitMap F L uL =
        stageUnitMap F L (σ • uL) / stageUnitMap F L uL := by
      rw [smul_stageUnitMap,
        restrictedStageUnitMap_eq_smul]
    _ = stageUnitMap F L (σ • uL / uL) := by
      rw [map_div]
    _ = stageUnitMap F L
          (finiteStageOneCocycleValue F f L hvalues σ) := by rw [hfinite]
    _ = f g :=
      stageUnitMap_finiteStageOneCocycleValue_restrict
        F hcubic f hf L hvalues g

end Submission.Tower.TowerUnits
