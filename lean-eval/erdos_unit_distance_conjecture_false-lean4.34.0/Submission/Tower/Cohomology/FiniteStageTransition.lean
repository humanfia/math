import Submission.Tower.Cohomology.FiniteStageCapitulation

/-!
# Independence of the finite stage in unit-cocycle ideal descent

A continuous tower-unit cocycle can have its values contained in many finite
normal stages.  This file compares the Hilbert-90 generators in the common
infinite tower, proves that their quotient is a nonzero base-field scalar,
and deduces that the descended fractional ideals differ by a principal ideal.
Consequently the associated base ideal class is independent of the stage.
-/

open NumberField
open scoped NumberField nonZeroDivisors

namespace Submission.Tower.TowerUnits

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- A finite-stage field unit included in the full tower field. -/
noncomputable def stageFieldUnitMap
    (L : FiniteStageUnitNorms.Stage F) :
    L.fieldˣ →* (TowerField F)ˣ :=
  Units.map (L.field.val : L.field →+* TowerField F).toMonoidHom

/-- A tower integral unit, regarded as a unit of the tower field. -/
noncomputable def towerUnitToFieldUnit :
    TowerUnitGroup F →* (TowerField F)ˣ :=
  Units.map
    (SubringClass.subtype (integralClosure ℤ (TowerField F))).toMonoidHom

@[simp]
theorem towerUnitToFieldUnit_stageUnitMap
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    towerUnitToFieldUnit F (stageUnitMap F L u) =
      stageFieldUnitMap F L (stageUnitToFieldUnit F L u) := by
  apply Units.ext
  rfl

/-- The Hilbert-90 generator embedded in the common tower has coboundary
equal to the original continuous cocycle. -/
theorem stageFieldUnitMap_hilbert90Generator_quotient
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (g : TowerGaloisGroup F) :
    Units.map g.toMonoidHom
          (stageFieldUnitMap F L
            (finiteStageHilbert90Generator F hcubic f hf L hvalues)) /
        stageFieldUnitMap F L
          (finiteStageHilbert90Generator F hcubic f hf L hvalues) =
      towerUnitToFieldUnit F (f g) := by
  let σ := AlgEquiv.restrictNormalHom L.field g
  calc
    Units.map g.toMonoidHom
          (stageFieldUnitMap F L
            (finiteStageHilbert90Generator F hcubic f hf L hvalues)) /
        stageFieldUnitMap F L
          (finiteStageHilbert90Generator F hcubic f hf L hvalues) =
        stageFieldUnitMap F L
          (Units.map σ.toMonoidHom
              (finiteStageHilbert90Generator F hcubic f hf L hvalues) /
            finiteStageHilbert90Generator F hcubic f hf L hvalues) := by
      apply Units.ext
      simp only [stageFieldUnitMap, div_eq_mul_inv, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.coe_map]
      change
        g ((finiteStageHilbert90Generator
              F hcubic f hf L hvalues : L.field) : TowerField F) *
            (((finiteStageHilbert90Generator
              F hcubic f hf L hvalues : L.field) : TowerField F))⁻¹ =
          ((σ (finiteStageHilbert90Generator
                F hcubic f hf L hvalues : L.field) *
              (finiteStageHilbert90Generator
                F hcubic f hf L hvalues : L.field)⁻¹ : L.field) : TowerField F)
      have hrestrict :
          ((σ (finiteStageHilbert90Generator
                F hcubic f hf L hvalues : L.field) : L.field) :
              TowerField F) =
            g ((finiteStageHilbert90Generator
                F hcubic f hf L hvalues : L.field) : TowerField F) := by
        dsimp only [σ]
        exact AlgEquiv.restrictNormalHom_apply L.field g _
      have hmap :
          ((σ (finiteStageHilbert90Generator
                  F hcubic f hf L hvalues : L.field) *
                (finiteStageHilbert90Generator
                  F hcubic f hf L hvalues : L.field)⁻¹ : L.field) :
              TowerField F) =
            ((σ (finiteStageHilbert90Generator
                F hcubic f hf L hvalues : L.field) : L.field) :
              TowerField F) *
            (((finiteStageHilbert90Generator
                F hcubic f hf L hvalues : L.field) : TowerField F))⁻¹ := by
        rfl
      rw [hmap, hrestrict]
    _ = stageFieldUnitMap F L
          (finiteStageFieldOneCocycleValue F f L hvalues σ) := by
      exact congrArg (stageFieldUnitMap F L)
        (finiteStageHilbert90Generator_spec
          F hcubic f hf L hvalues σ)
    _ = towerUnitToFieldUnit F
          (stageUnitMap F L
            (finiteStageOneCocycleValue F f L hvalues σ)) := by
      exact (towerUnitToFieldUnit_stageUnitMap
        F L (finiteStageOneCocycleValue F f L hvalues σ)).symm
    _ = towerUnitToFieldUnit F (f g) := by
      rw [stageUnitMap_finiteStageOneCocycleValue_restrict
        F hcubic f hf L hvalues g]

/-- Hilbert-90 generators chosen at nested stages differ by a nonzero
base-field scalar after both are viewed in the larger stage. -/
theorem exists_base_scalar_between_hilbert90Generators
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L M : FiniteStageUnitNorms.Stage F)
    (hLM : L.field ≤ M.field)
    (hvaluesL : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (hvaluesM : ∀ g : TowerGaloisGroup F,
      ∃ uM : FiniteStageUnitNorms.UnitGroup M.field,
        stageUnitMap F M uM = f g) :
    ∃ a : F, a ≠ 0 ∧
      (finiteStageHilbert90Generator F hcubic f hf M hvaluesM : M.field) =
        algebraMap F M.field a *
          IntermediateField.inclusion hLM
            (finiteStageHilbert90Generator
              F hcubic f hf L hvaluesL : L.field) := by
  let xL : (TowerField F)ˣ :=
    stageFieldUnitMap F L
      (finiteStageHilbert90Generator F hcubic f hf L hvaluesL)
  let xM : (TowerField F)ˣ :=
    stageFieldUnitMap F M
      (finiteStageHilbert90Generator F hcubic f hf M hvaluesM)
  let q : (TowerField F)ˣ := xM / xL
  have hqfixUnits : ∀ g : TowerGaloisGroup F,
      Units.map g.toMonoidHom q = q := by
    intro g
    let c : (TowerField F)ˣ := towerUnitToFieldUnit F (f g)
    have hxL := stageFieldUnitMap_hilbert90Generator_quotient
      F hcubic f hf L hvaluesL g
    have hxM := stageFieldUnitMap_hilbert90Generator_quotient
      F hcubic f hf M hvaluesM g
    change Units.map g.toMonoidHom xL / xL = c at hxL
    change Units.map g.toMonoidHom xM / xM = c at hxM
    have hxLmul : Units.map g.toMonoidHom xL = c * xL := by
      calc
        Units.map g.toMonoidHom xL =
            (Units.map g.toMonoidHom xL / xL) * xL :=
          (div_mul_cancel _ _).symm
        _ = c * xL := by rw [hxL]
    have hxMmul : Units.map g.toMonoidHom xM = c * xM := by
      calc
        Units.map g.toMonoidHom xM =
            (Units.map g.toMonoidHom xM / xM) * xM :=
          (div_mul_cancel _ _).symm
        _ = c * xM := by rw [hxM]
    change Units.map g.toMonoidHom (xM / xL) = xM / xL
    rw [map_div, hxMmul, hxLmul]
    exact mul_div_mul_left_eq_div xM xL c
  letI : Normal F (TowerField F) := by
    exact MaxUnramifiedProPGaloisGroup.normal_maximalUnramifiedProPF F 3
  letI : IsGalois F (TowerField F) := by
    rw [isGalois_iff]
    exact ⟨inferInstance, inferInstance⟩
  have hqfix : ∀ g : TowerGaloisGroup F, g (q : TowerField F) = q := by
    intro g
    exact congrArg Units.val (hqfixUnits g)
  obtain ⟨a, ha⟩ :=
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (q : TowerField F)).mpr hqfix
  have ha0 : a ≠ 0 := by
    intro ha0
    have hq0 : (q : TowerField F) = 0 := by
      rw [← ha, ha0, map_zero]
    exact Units.ne_zero q hq0
  refine ⟨a, ha0, ?_⟩
  have htower : (xM : TowerField F) =
      algebraMap F (TowerField F) a * (xL : TowerField F) := by
    rw [ha]
    change (xM : TowerField F) =
      ((xM / xL : (TowerField F)ˣ) : TowerField F) *
        (xL : TowerField F)
    exact congrArg Units.val (div_mul_cancel xM xL).symm
  apply M.field.val.injective
  change (xM : TowerField F) =
    algebraMap F (TowerField F) a * (xL : TowerField F)
  exact htower

/-- The localization map induced from rings of integers is the specified
field algebra map. -/
theorem fractionRingMap_ringOfIntegers_eq_algebraMap
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] :
    IsFractionRing.map
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) =
      (algebraMap K L : K →+* L) := by
  apply IsLocalization.ringHom_ext (𝓞 K)⁰
  apply RingHom.ext
  intro x
  simp only [RingHom.comp_apply]
  calc
    IsFractionRing.map
          (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
          (algebraMap (𝓞 K) K x) =
        algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x) :=
      IsLocalization.map_eq _ x
    _ = algebraMap (𝓞 K) L x :=
      (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L x).symm
    _ = algebraMap K L (algebraMap (𝓞 K) K x) :=
      IsScalarTower.algebraMap_apply (𝓞 K) K L x

/-- Extending a base fractional ideal first to a nested stage and then to
the larger stage agrees with extending it directly. -/
theorem extendedHom_nestedStage
    (L M : FiniteStageUnitNorms.Stage F)
    (hLM : L.field ≤ M.field)
    (I : FractionalIdeal (𝓞 F)⁰ F) :
    let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
    letI : Algebra L.field M.field := iLM.toAlgebra
    letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
    FractionalIdeal.extendedHom M.field (𝓞 M.field) I =
      FractionalIdeal.extendedHom M.field (𝓞 M.field)
        (FractionalIdeal.extendedHom L.field (𝓞 L.field) I) := by
  dsimp only
  let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
  letI : Algebra L.field M.field := iLM.toAlgebra
  letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
  let fFL : 𝓞 F →+* 𝓞 L.field := algebraMap (𝓞 F) (𝓞 L.field)
  let fLM : 𝓞 L.field →+* 𝓞 M.field :=
    algebraMap (𝓞 L.field) (𝓞 M.field)
  let fFM : 𝓞 F →+* 𝓞 M.field := algebraMap (𝓞 F) (𝓞 M.field)
  let hFL := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
    fFL (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L.field))
  let hLM' := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
    fLM (FaithfulSMul.algebraMap_injective (𝓞 L.field) (𝓞 M.field))
  let hFM := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective
    fFM (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 M.field))
  have hmaps : fLM.comp fFL = fFM := by
    apply RingHom.ext
    intro x
    apply RingOfIntegers.ext
    rfl
  have hcomp := congrArg (fun φ ↦ φ I)
    (FractionalIdeal.extendedHom'_comp
      (L := L.field) (W := M.field) (f := fFL) (g := fLM)
      hFL hLM')
  change
    (FractionalIdeal.extendedHom' M.field hFM) I =
      (FractionalIdeal.extendedHom' M.field hLM')
        ((FractionalIdeal.extendedHom' L.field hFL) I)
  rw [RingHom.comp_apply] at hcomp
  simpa only [hmaps] using hcomp.symm

/-- Extending the ideal descended at `L` directly to a larger stage `M`
gives the principal ideal generated by the included Hilbert-90 generator. -/
theorem extendedHom_finiteStageHilbert90DescendedIdeal_nested
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L M : FiniteStageUnitNorms.Stage F)
    (hLM : L.field ≤ M.field)
    (hvaluesL : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
    letI : Algebra L.field M.field := iLM.toAlgebra
    letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
    FractionalIdeal.extendedHom M.field (𝓞 M.field)
        (finiteStageHilbert90DescendedIdeal
          F hcubic f hf L hvaluesL) =
      FractionalIdeal.spanSingleton (𝓞 M.field)⁰
        (iLM (finiteStageHilbert90Generator
          F hcubic f hf L hvaluesL : L.field)) := by
  dsimp only
  let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
  letI : Algebra L.field M.field := iLM.toAlgebra
  letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
  rw [extendedHom_nestedStage F L M hLM]
  rw [extendedHom_finiteStageHilbert90DescendedIdeal
    F hcubic f hf L hvaluesL]
  rw [finiteStageHilbert90PrincipalIdeal_coe]
  rw [FractionalIdeal.extendedHom_spanSingleton]
  rw [fractionRingMap_ringOfIntegers_eq_algebraMap L.field M.field]
  rfl

/-- At nested stages the two descended base ideals differ by the principal
ideal of the base scalar relating their Hilbert-90 generators. -/
theorem exists_descendedIdeal_eq_spanSingleton_mul_of_le
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L M : FiniteStageUnitNorms.Stage F)
    (hLM : L.field ≤ M.field)
    (hvaluesL : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (hvaluesM : ∀ g : TowerGaloisGroup F,
      ∃ uM : FiniteStageUnitNorms.UnitGroup M.field,
        stageUnitMap F M uM = f g) :
    ∃ a : F, a ≠ 0 ∧
      finiteStageHilbert90DescendedIdeal F hcubic f hf M hvaluesM =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ a *
          finiteStageHilbert90DescendedIdeal F hcubic f hf L hvaluesL := by
  obtain ⟨a, ha0, hβ⟩ :=
    exists_base_scalar_between_hilbert90Generators
      F hcubic f hf L M hLM hvaluesL hvaluesM
  refine ⟨a, ha0, ?_⟩
  let iLM : L.field →ₐ[F] M.field := IntermediateField.inclusion hLM
  letI : Algebra L.field M.field := iLM.toAlgebra
  letI : IsScalarTower F L.field M.field := IsScalarTower.of_algHom iLM
  apply FractionalIdeal.extendedHom_injective
    (𝓞 F) F (L := M.field) (B := 𝓞 M.field)
  calc
    FractionalIdeal.extendedHom M.field (𝓞 M.field)
          (finiteStageHilbert90DescendedIdeal
            F hcubic f hf M hvaluesM) =
        FractionalIdeal.spanSingleton (𝓞 M.field)⁰
          (finiteStageHilbert90Generator
            F hcubic f hf M hvaluesM : M.field) := by
      simpa only [finiteStageHilbert90PrincipalIdeal_coe] using
        extendedHom_finiteStageHilbert90DescendedIdeal
          F hcubic f hf M hvaluesM
    _ = FractionalIdeal.spanSingleton (𝓞 M.field)⁰
          (algebraMap F M.field a *
            iLM (finiteStageHilbert90Generator
              F hcubic f hf L hvaluesL : L.field)) := by
      rw [hβ]
    _ = FractionalIdeal.spanSingleton (𝓞 M.field)⁰
            (algebraMap F M.field a) *
          FractionalIdeal.spanSingleton (𝓞 M.field)⁰
            (iLM (finiteStageHilbert90Generator
              F hcubic f hf L hvaluesL : L.field)) := by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
    _ = FractionalIdeal.extendedHom M.field (𝓞 M.field)
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ a) *
          FractionalIdeal.extendedHom M.field (𝓞 M.field)
            (finiteStageHilbert90DescendedIdeal
              F hcubic f hf L hvaluesL) := by
      rw [FractionalIdeal.extendedHom_spanSingleton,
        fractionRingMap_ringOfIntegers_eq_algebraMap F M.field]
      rw [extendedHom_finiteStageHilbert90DescendedIdeal_nested
        F hcubic f hf L M hLM hvaluesL]
    _ = FractionalIdeal.extendedHom M.field (𝓞 M.field)
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ a *
            finiteStageHilbert90DescendedIdeal
              F hcubic f hf L hvaluesL) := by
      rw [map_mul]

/-- The ideal class attached to a continuous cocycle is independent of the
nested finite stage used to contain its values. -/
theorem finiteStageHilbert90DescendedClass_eq_of_le
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L M : FiniteStageUnitNorms.Stage F)
    (hLM : L.field ≤ M.field)
    (hvaluesL : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (hvaluesM : ∀ g : TowerGaloisGroup F,
      ∃ uM : FiniteStageUnitNorms.UnitGroup M.field,
        stageUnitMap F M uM = f g) :
    finiteStageHilbert90DescendedClass F hcubic f hf L hvaluesL =
      finiteStageHilbert90DescendedClass F hcubic f hf M hvaluesM := by
  obtain ⟨a, ha0, hI⟩ :=
    exists_descendedIdeal_eq_spanSingleton_mul_of_le
      F hcubic f hf L M hLM hvaluesL hvaluesM
  let IL := finiteStageHilbert90DescendedIdeal F hcubic f hf L hvaluesL
  let IM := finiteStageHilbert90DescendedIdeal F hcubic f hf M hvaluesM
  let uL : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 IL
      (finiteStageHilbert90DescendedIdeal_ne_zero
        F hcubic f hf L hvaluesL)
  let uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 IM
      (finiteStageHilbert90DescendedIdeal_ne_zero
        F hcubic f hf M hvaluesM)
  let ua : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ a)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha0)
  have hua : ClassGroup.mk F ua = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    exact (FractionalIdeal.isPrincipal_iff
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ a)).mpr ⟨a, rfl⟩
  have huM : uM = ua * uL := by
    apply Units.ext
    exact hI
  change ClassGroup.mk F uL = ClassGroup.mk F uM
  rw [huM, map_mul, hua, one_mul]

/-- If all cocycle values lie in a stage, they also lie in every larger
stage. -/
theorem finiteStageValues_of_le
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L M : FiniteStageUnitNorms.Stage F)
    (hLM : L.field ≤ M.field)
    (hvaluesL : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    ∀ g : TowerGaloisGroup F,
      ∃ uM : FiniteStageUnitNorms.UnitGroup M.field,
        stageUnitMap F M uM = f g := by
  intro g
  obtain ⟨uL, huL⟩ := hvaluesL g
  refine ⟨stageUnitInclusion F hLM uL, ?_⟩
  calc
    stageUnitMap F M (stageUnitInclusion F hLM uL) =
        stageUnitMap F L uL := by
      exact DFunLike.congr_fun
        (stageUnitMap_comp_stageUnitInclusion F hLM) uL
    _ = f g := huL

/-- The descended class is independent of any two finite stages containing
all values of the continuous cocycle. -/
theorem finiteStageHilbert90DescendedClass_eq
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L M : FiniteStageUnitNorms.Stage F)
    (hvaluesL : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (hvaluesM : ∀ g : TowerGaloisGroup F,
      ∃ uM : FiniteStageUnitNorms.UnitGroup M.field,
        stageUnitMap F M uM = f g) :
    finiteStageHilbert90DescendedClass F hcubic f hf L hvaluesL =
      finiteStageHilbert90DescendedClass F hcubic f hf M hvaluesM := by
  let N := FiniteStageUnitNorms.Stage.sup F L M
  let hLN : L.field ≤ N.field :=
    FiniteStageUnitNorms.Stage.le_sup_left F L M
  let hMN : M.field ≤ N.field :=
    FiniteStageUnitNorms.Stage.le_sup_right F L M
  let hvaluesN := finiteStageValues_of_le F f L N hLN hvaluesL
  calc
    finiteStageHilbert90DescendedClass F hcubic f hf L hvaluesL =
        finiteStageHilbert90DescendedClass F hcubic f hf N hvaluesN :=
      finiteStageHilbert90DescendedClass_eq_of_le
        F hcubic f hf L N hLN hvaluesL hvaluesN
    _ = finiteStageHilbert90DescendedClass F hcubic f hf M hvaluesM :=
      (finiteStageHilbert90DescendedClass_eq_of_le
        F hcubic f hf M N hMN hvaluesM hvaluesN).symm

end Submission.Tower.TowerUnits
