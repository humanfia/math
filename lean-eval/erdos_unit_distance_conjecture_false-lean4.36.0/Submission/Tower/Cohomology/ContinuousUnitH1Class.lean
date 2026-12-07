import Submission.Tower.Cohomology.FiniteStageClassPower

/-!
# Continuous tower-unit `H¹` and the base class group

This file completes the elementary finite-stage-to-continuous passage in
degree one.  It proves multiplicativity of Hilbert-90 ideal descent, packages
the descended class as a homomorphism on continuous one-cocycles, identifies
its kernel exactly with unit coboundaries, and obtains an injective map from
continuous tower-unit `H¹` to the three-primary base ideal class group.
-/

open NumberField
open scoped NumberField nonZeroDivisors

namespace Submission.Tower.TowerUnits

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- Pointwise multiplication of two continuous tower-unit cochains. -/
noncomputable def continuousOneCochainMul
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F)) :
    ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F) :=
  f * k

@[simp]
theorem continuousOneCochainMul_apply
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (g : TowerGaloisGroup F) :
    continuousOneCochainMul F f k g = f g * k g :=
  rfl

theorem continuousOneCochainMul_isCocycle
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (hk : IsContinuousOneCocycle F k) :
    IsContinuousOneCocycle F (continuousOneCochainMul F f k) := by
  intro g h
  change f (g * h) * k (g * h) =
    f g * k g * g • (f h * k h)
  rw [hf g h, hk g h, smul_mul']
  ac_rfl

/-- A common value stage for two cocycles is also a value stage for their
pointwise product. -/
theorem finiteStageValues_mul
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvaluesF : ∀ g : TowerGaloisGroup F,
      ∃ uF : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uF = f g)
    (hvaluesK : ∀ g : TowerGaloisGroup F,
      ∃ uK : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uK = k g) :
    ∀ g : TowerGaloisGroup F,
      ∃ u : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L u = continuousOneCochainMul F f k g := by
  intro g
  obtain ⟨uF, huF⟩ := hvaluesF g
  obtain ⟨uK, huK⟩ := hvaluesK g
  refine ⟨uF * uK, ?_⟩
  rw [map_mul, huF, huK]
  rfl

/-- Finite-stage values commute with pointwise multiplication of tower
cocycles. -/
theorem finiteStageOneCocycleValue_mul
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvaluesF : ∀ g : TowerGaloisGroup F,
      ∃ uF : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uF = f g)
    (hvaluesK : ∀ g : TowerGaloisGroup F,
      ∃ uK : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uK = k g)
    (hvaluesMul := finiteStageValues_mul F f k L hvaluesF hvaluesK)
    (σ : L.field ≃ₐ[F] L.field) :
    finiteStageOneCocycleValue F (continuousOneCochainMul F f k)
        L hvaluesMul σ =
      finiteStageOneCocycleValue F f L hvaluesF σ *
        finiteStageOneCocycleValue F k L hvaluesK σ := by
  apply stageUnitMap_injective F L
  rw [map_mul]
  simp only [stageUnitMap_finiteStageOneCocycleValue]
  rfl

theorem finiteStageFieldOneCocycleValue_mul
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvaluesF : ∀ g : TowerGaloisGroup F,
      ∃ uF : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uF = f g)
    (hvaluesK : ∀ g : TowerGaloisGroup F,
      ∃ uK : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uK = k g)
    (hvaluesMul := finiteStageValues_mul F f k L hvaluesF hvaluesK)
    (σ : L.field ≃ₐ[F] L.field) :
    finiteStageFieldOneCocycleValue F (continuousOneCochainMul F f k)
        L hvaluesMul σ =
      finiteStageFieldOneCocycleValue F f L hvaluesF σ *
        finiteStageFieldOneCocycleValue F k L hvaluesK σ := by
  change stageUnitToFieldUnit F L
      (finiteStageOneCocycleValue F (continuousOneCochainMul F f k)
        L hvaluesMul σ) =
    stageUnitToFieldUnit F L
      (finiteStageOneCocycleValue F f L hvaluesF σ) *
    stageUnitToFieldUnit F L
      (finiteStageOneCocycleValue F k L hvaluesK σ)
  rw [finiteStageOneCocycleValue_mul F f k L hvaluesF hvaluesK
    (hvaluesMul := hvaluesMul) σ, map_mul]

/-- Two nonzero elements of a finite Galois extension with the same
multiplicative coboundary differ by a nonzero base-field scalar. -/
theorem exists_base_scalar_of_same_finite_coboundary
    (L : FiniteStageUnitNorms.Stage F)
    (x y : L.fieldˣ)
    (hxy : ∀ σ : L.field ≃ₐ[F] L.field,
      Units.map σ.toMonoidHom x / x = Units.map σ.toMonoidHom y / y) :
    ∃ a : F, a ≠ 0 ∧ (x : L.field) = algebraMap F L.field a * (y : L.field) := by
  let q : L.fieldˣ := x / y
  have hqfixUnits : ∀ σ : L.field ≃ₐ[F] L.field,
      Units.map σ.toMonoidHom q = q := by
    intro σ
    let c : L.fieldˣ := Units.map σ.toMonoidHom x / x
    have hx : Units.map σ.toMonoidHom x = c * x := by
      calc
        Units.map σ.toMonoidHom x =
            (Units.map σ.toMonoidHom x / x) * x :=
          (div_mul_cancel _ _).symm
        _ = c * x := by rfl
    have hyq : Units.map σ.toMonoidHom y / y = c := by
      exact (hxy σ).symm
    have hy : Units.map σ.toMonoidHom y = c * y := by
      calc
        Units.map σ.toMonoidHom y =
            (Units.map σ.toMonoidHom y / y) * y :=
          (div_mul_cancel _ _).symm
        _ = c * y := by rw [hyq]
    change Units.map σ.toMonoidHom (x / y) = x / y
    rw [map_div, hx, hy]
    exact mul_div_mul_left_eq_div x y c
  have hqfix : ∀ σ : L.field ≃ₐ[F] L.field,
      σ (q : L.field) = q := by
    intro σ
    exact congrArg Units.val (hqfixUnits σ)
  obtain ⟨a, ha⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (q : L.field)).mpr hqfix
  have ha0 : a ≠ 0 := by
    intro ha0
    have hq0 : (q : L.field) = 0 := by
      rw [← ha, ha0, map_zero]
    exact Units.ne_zero q hq0
  refine ⟨a, ha0, ?_⟩
  rw [ha]
  exact congrArg Units.val (div_mul_cancel x y).symm

/-- A Hilbert-90 generator chosen for the product cocycle differs from the
product of the two chosen generators by a nonzero base scalar. -/
theorem exists_base_scalar_hilbert90Generator_mul
    (hcubic : Module.finrank ℚ F = 3)
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (hk : IsContinuousOneCocycle F k)
    (L : FiniteStageUnitNorms.Stage F)
    (hvaluesF : ∀ g : TowerGaloisGroup F,
      ∃ uF : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uF = f g)
    (hvaluesK : ∀ g : TowerGaloisGroup F,
      ∃ uK : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uK = k g)
    (hvaluesMul := finiteStageValues_mul F f k L hvaluesF hvaluesK) :
    ∃ a : F, a ≠ 0 ∧
      (finiteStageHilbert90Generator F hcubic
          (continuousOneCochainMul F f k)
          (continuousOneCochainMul_isCocycle F f k hf hk)
          L hvaluesMul : L.field) =
        algebraMap F L.field a *
          ((finiteStageHilbert90Generator F hcubic f hf L hvaluesF : L.field) *
            (finiteStageHilbert90Generator F hcubic k hk L hvaluesK : L.field)) := by
  let βf := finiteStageHilbert90Generator F hcubic f hf L hvaluesF
  let βk := finiteStageHilbert90Generator F hcubic k hk L hvaluesK
  let βmul := finiteStageHilbert90Generator F hcubic
    (continuousOneCochainMul F f k)
    (continuousOneCochainMul_isCocycle F f k hf hk) L hvaluesMul
  apply exists_base_scalar_of_same_finite_coboundary F L βmul (βf * βk)
  intro σ
  have hmul := finiteStageHilbert90Generator_spec F hcubic
    (continuousOneCochainMul F f k)
    (continuousOneCochainMul_isCocycle F f k hf hk) L hvaluesMul σ
  have hfgen := finiteStageHilbert90Generator_spec
    F hcubic f hf L hvaluesF σ
  have hkgen := finiteStageHilbert90Generator_spec
    F hcubic k hk L hvaluesK σ
  change Units.map σ.toMonoidHom βmul / βmul =
    finiteStageFieldOneCocycleValue F (continuousOneCochainMul F f k)
      L hvaluesMul σ at hmul
  change Units.map σ.toMonoidHom βf / βf =
    finiteStageFieldOneCocycleValue F f L hvaluesF σ at hfgen
  change Units.map σ.toMonoidHom βk / βk =
    finiteStageFieldOneCocycleValue F k L hvaluesK σ at hkgen
  change Units.map σ.toMonoidHom βmul / βmul =
    Units.map σ.toMonoidHom (βf * βk) / (βf * βk)
  calc
    Units.map σ.toMonoidHom βmul / βmul =
        finiteStageFieldOneCocycleValue F (continuousOneCochainMul F f k)
          L hvaluesMul σ := hmul
    _ = finiteStageFieldOneCocycleValue F f L hvaluesF σ *
          finiteStageFieldOneCocycleValue F k L hvaluesK σ :=
      finiteStageFieldOneCocycleValue_mul
        F f k L hvaluesF hvaluesK (hvaluesMul := hvaluesMul) σ
    _ = (Units.map σ.toMonoidHom βf / βf) *
          (Units.map σ.toMonoidHom βk / βk) := by
      rw [hfgen, hkgen]
    _ = Units.map σ.toMonoidHom (βf * βk) / (βf * βk) := by
      rw [map_mul, div_mul_div_comm]

/-- The ideal descended from a product cocycle differs by a base principal
ideal from the product of the two descended ideals. -/
theorem exists_descendedIdeal_mul_eq_spanSingleton_mul
    (hcubic : Module.finrank ℚ F = 3)
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (hk : IsContinuousOneCocycle F k)
    (L : FiniteStageUnitNorms.Stage F)
    (hvaluesF : ∀ g : TowerGaloisGroup F,
      ∃ uF : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uF = f g)
    (hvaluesK : ∀ g : TowerGaloisGroup F,
      ∃ uK : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uK = k g)
    (hvaluesMul := finiteStageValues_mul F f k L hvaluesF hvaluesK) :
    ∃ a : F, a ≠ 0 ∧
      finiteStageHilbert90DescendedIdeal F hcubic
          (continuousOneCochainMul F f k)
          (continuousOneCochainMul_isCocycle F f k hf hk)
          L hvaluesMul =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ a *
          (finiteStageHilbert90DescendedIdeal F hcubic f hf L hvaluesF *
            finiteStageHilbert90DescendedIdeal F hcubic k hk L hvaluesK) := by
  obtain ⟨a, ha0, hβ⟩ := exists_base_scalar_hilbert90Generator_mul
    F hcubic f k hf hk L hvaluesF hvaluesK (hvaluesMul := hvaluesMul)
  refine ⟨a, ha0, ?_⟩
  apply FractionalIdeal.extendedHom_injective
    (𝓞 F) F (L := L.field) (B := 𝓞 L.field)
  calc
    FractionalIdeal.extendedHom L.field (𝓞 L.field)
          (finiteStageHilbert90DescendedIdeal F hcubic
            (continuousOneCochainMul F f k)
            (continuousOneCochainMul_isCocycle F f k hf hk)
            L hvaluesMul) =
        FractionalIdeal.spanSingleton (𝓞 L.field)⁰
          (finiteStageHilbert90Generator F hcubic
            (continuousOneCochainMul F f k)
            (continuousOneCochainMul_isCocycle F f k hf hk)
            L hvaluesMul : L.field) := by
      simpa only [finiteStageHilbert90PrincipalIdeal_coe] using
        extendedHom_finiteStageHilbert90DescendedIdeal F hcubic
          (continuousOneCochainMul F f k)
          (continuousOneCochainMul_isCocycle F f k hf hk)
          L hvaluesMul
    _ = FractionalIdeal.spanSingleton (𝓞 L.field)⁰
          (algebraMap F L.field a *
            ((finiteStageHilbert90Generator F hcubic f hf L hvaluesF : L.field) *
              (finiteStageHilbert90Generator F hcubic k hk L hvaluesK : L.field))) := by
      rw [hβ]
    _ = FractionalIdeal.spanSingleton (𝓞 L.field)⁰
            (algebraMap F L.field a) *
          (FractionalIdeal.spanSingleton (𝓞 L.field)⁰
              (finiteStageHilbert90Generator F hcubic f hf L hvaluesF : L.field) *
            FractionalIdeal.spanSingleton (𝓞 L.field)⁰
              (finiteStageHilbert90Generator F hcubic k hk L hvaluesK : L.field)) := by
      rw [FractionalIdeal.spanSingleton_mul_spanSingleton,
        FractionalIdeal.spanSingleton_mul_spanSingleton]
    _ = FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ a) *
          (FractionalIdeal.extendedHom L.field (𝓞 L.field)
              (finiteStageHilbert90DescendedIdeal F hcubic f hf L hvaluesF) *
            FractionalIdeal.extendedHom L.field (𝓞 L.field)
              (finiteStageHilbert90DescendedIdeal F hcubic k hk L hvaluesK)) := by
      rw [FractionalIdeal.extendedHom_spanSingleton,
        fractionRingMap_ringOfIntegers_eq_algebraMap F L.field]
      rw [extendedHom_finiteStageHilbert90DescendedIdeal
        F hcubic f hf L hvaluesF,
        extendedHom_finiteStageHilbert90DescendedIdeal
          F hcubic k hk L hvaluesK]
      rfl
    _ = FractionalIdeal.extendedHom L.field (𝓞 L.field)
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ a *
            (finiteStageHilbert90DescendedIdeal F hcubic f hf L hvaluesF *
              finiteStageHilbert90DescendedIdeal F hcubic k hk L hvaluesK)) := by
      rw [map_mul, map_mul]

/-- At a common value stage, the descended-class construction is
multiplicative in continuous one-cocycles. -/
theorem finiteStageHilbert90DescendedClass_mul
    (hcubic : Module.finrank ℚ F = 3)
    (f k : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (hk : IsContinuousOneCocycle F k)
    (L : FiniteStageUnitNorms.Stage F)
    (hvaluesF : ∀ g : TowerGaloisGroup F,
      ∃ uF : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uF = f g)
    (hvaluesK : ∀ g : TowerGaloisGroup F,
      ∃ uK : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uK = k g)
    (hvaluesMul := finiteStageValues_mul F f k L hvaluesF hvaluesK) :
    finiteStageHilbert90DescendedClass F hcubic
        (continuousOneCochainMul F f k)
        (continuousOneCochainMul_isCocycle F f k hf hk)
        L hvaluesMul =
      finiteStageHilbert90DescendedClass F hcubic f hf L hvaluesF *
        finiteStageHilbert90DescendedClass F hcubic k hk L hvaluesK := by
  obtain ⟨a, ha0, hI⟩ := exists_descendedIdeal_mul_eq_spanSingleton_mul
    F hcubic f k hf hk L hvaluesF hvaluesK (hvaluesMul := hvaluesMul)
  let If := finiteStageHilbert90DescendedIdeal F hcubic f hf L hvaluesF
  let Ik := finiteStageHilbert90DescendedIdeal F hcubic k hk L hvaluesK
  let Imul := finiteStageHilbert90DescendedIdeal F hcubic
    (continuousOneCochainMul F f k)
    (continuousOneCochainMul_isCocycle F f k hf hk) L hvaluesMul
  let uf : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 If
      (finiteStageHilbert90DescendedIdeal_ne_zero F hcubic f hf L hvaluesF)
  let uk : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 Ik
      (finiteStageHilbert90DescendedIdeal_ne_zero F hcubic k hk L hvaluesK)
  let umul : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 Imul
      (finiteStageHilbert90DescendedIdeal_ne_zero F hcubic
        (continuousOneCochainMul F f k)
        (continuousOneCochainMul_isCocycle F f k hf hk) L hvaluesMul)
  let ua : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ a)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha0)
  have hua : ClassGroup.mk F ua = 1 := by
    apply ClassGroup.mk_eq_one_iff.mpr
    exact (FractionalIdeal.isPrincipal_iff
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ a)).mpr ⟨a, rfl⟩
  have humul : umul = ua * (uf * uk) := by
    apply Units.ext
    exact hI
  change ClassGroup.mk F umul = ClassGroup.mk F uf * ClassGroup.mk F uk
  rw [humul, map_mul, hua, one_mul, map_mul]

/-- Continuous multiplicative one-cocycles form a subgroup of the group of
continuous one-cochains. -/
noncomputable def continuousOneCocycles :
    Subgroup (ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F)) where
  carrier := {f | IsContinuousOneCocycle F f}
  one_mem' := by
    intro g h
    simp
  mul_mem' := by
    intro f k hf hk
    exact continuousOneCochainMul_isCocycle F f k hf hk
  inv_mem' := by
    intro f hf g h
    change (f (g * h))⁻¹ = (f g)⁻¹ * g • (f h)⁻¹
    rw [hf g h, mul_inv_rev, smul_inv']
    exact mul_comm _ _

noncomputable abbrev ContinuousOneCocycleGroup := continuousOneCocycles F

/-- A chosen finite normal stage containing all values of a continuous
one-cocycle. -/
noncomputable def chosenOneCocycleValueStage
    (c : ContinuousOneCocycleGroup F) :
    FiniteStageUnitNorms.Stage F :=
  Classical.choose (exists_oneCocycle_valueStage F c.1)

theorem chosenOneCocycleValueStage_spec
    (c : ContinuousOneCocycleGroup F) :
    ∀ g : TowerGaloisGroup F,
      ∃ u : FiniteStageUnitNorms.UnitGroup
          (chosenOneCocycleValueStage F c).field,
        stageUnitMap F (chosenOneCocycleValueStage F c) u = c.1 g :=
  Classical.choose_spec (exists_oneCocycle_valueStage F c.1)

/-- The base ideal class obtained by descending the Hilbert-90 ideal at a
chosen value stage.  Stage independence makes the choice immaterial. -/
noncomputable def continuousOneCocycleDescendedClass
    (hcubic : Module.finrank ℚ F = 3)
    (c : ContinuousOneCocycleGroup F) : ClassGroup (𝓞 F) :=
  finiteStageHilbert90DescendedClass F hcubic c.1 c.2
    (chosenOneCocycleValueStage F c)
    (chosenOneCocycleValueStage_spec F c)

theorem continuousOneCocycleDescendedClass_mul
    (hcubic : Module.finrank ℚ F = 3)
    (c d : ContinuousOneCocycleGroup F) :
    continuousOneCocycleDescendedClass F hcubic (c * d) =
      continuousOneCocycleDescendedClass F hcubic c *
        continuousOneCocycleDescendedClass F hcubic d := by
  let Lc := chosenOneCocycleValueStage F c
  let Ld := chosenOneCocycleValueStage F d
  let Lmul := chosenOneCocycleValueStage F (c * d)
  let N := FiniteStageUnitNorms.Stage.sup F Lc Ld
  let hLcN : Lc.field ≤ N.field :=
    FiniteStageUnitNorms.Stage.le_sup_left F Lc Ld
  let hLdN : Ld.field ≤ N.field :=
    FiniteStageUnitNorms.Stage.le_sup_right F Lc Ld
  let hvaluesC := chosenOneCocycleValueStage_spec F c
  let hvaluesD := chosenOneCocycleValueStage_spec F d
  let hvaluesMul := chosenOneCocycleValueStage_spec F (c * d)
  let hvaluesCN := finiteStageValues_of_le F c.1 Lc N hLcN hvaluesC
  let hvaluesDN := finiteStageValues_of_le F d.1 Ld N hLdN hvaluesD
  let hvaluesProductN := finiteStageValues_mul
    F c.1 d.1 N hvaluesCN hvaluesDN
  change
    finiteStageHilbert90DescendedClass F hcubic (c * d).1 (c * d).2
        Lmul hvaluesMul =
      finiteStageHilbert90DescendedClass F hcubic c.1 c.2 Lc hvaluesC *
        finiteStageHilbert90DescendedClass F hcubic d.1 d.2 Ld hvaluesD
  calc
    finiteStageHilbert90DescendedClass F hcubic (c * d).1 (c * d).2
          Lmul hvaluesMul =
        finiteStageHilbert90DescendedClass F hcubic
          (continuousOneCochainMul F c.1 d.1)
          (continuousOneCochainMul_isCocycle F c.1 d.1 c.2 d.2)
          N hvaluesProductN := by
      exact finiteStageHilbert90DescendedClass_eq F hcubic
        (continuousOneCochainMul F c.1 d.1)
        (continuousOneCochainMul_isCocycle F c.1 d.1 c.2 d.2)
        Lmul N hvaluesMul hvaluesProductN
    _ = finiteStageHilbert90DescendedClass F hcubic c.1 c.2 N hvaluesCN *
          finiteStageHilbert90DescendedClass F hcubic d.1 d.2 N hvaluesDN :=
      finiteStageHilbert90DescendedClass_mul F hcubic
        c.1 d.1 c.2 d.2 N hvaluesCN hvaluesDN
        (hvaluesMul := hvaluesProductN)
    _ = finiteStageHilbert90DescendedClass F hcubic c.1 c.2 Lc hvaluesC *
          finiteStageHilbert90DescendedClass F hcubic d.1 d.2 Ld hvaluesD := by
      rw [finiteStageHilbert90DescendedClass_eq F hcubic c.1 c.2
          N Lc hvaluesCN hvaluesC,
        finiteStageHilbert90DescendedClass_eq F hcubic d.1 d.2
          N Ld hvaluesDN hvaluesD]

theorem continuousOneCocycleDescendedClass_one
    (hcubic : Module.finrank ℚ F = 3) :
    continuousOneCocycleDescendedClass F hcubic 1 = 1 := by
  have h := continuousOneCocycleDescendedClass_mul F hcubic 1 1
  simp only [one_mul] at h
  exact (mul_left_cancel (show
    continuousOneCocycleDescendedClass F hcubic 1 * 1 =
      continuousOneCocycleDescendedClass F hcubic 1 *
        continuousOneCocycleDescendedClass F hcubic 1 by
          simpa only [mul_one] using h)).symm

/-- The descended-class construction is a homomorphism on continuous
one-cocycles. -/
noncomputable def continuousOneCocycleDescendedClassHom
    (hcubic : Module.finrank ℚ F = 3) :
    ContinuousOneCocycleGroup F →* ClassGroup (𝓞 F) where
  toFun := continuousOneCocycleDescendedClass F hcubic
  map_one' := continuousOneCocycleDescendedClass_one F hcubic
  map_mul' := continuousOneCocycleDescendedClass_mul F hcubic

/-- The finite-stage cocycle value of a tower coboundary is the corresponding
finite-stage unit coboundary. -/
theorem finiteStageOneCocycleValue_eq_of_stage_coboundary
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ v : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L v = f g)
    (u : FiniteStageUnitNorms.UnitGroup L.field)
    (hcob : ∀ g : TowerGaloisGroup F,
      g • stageUnitMap F L u / stageUnitMap F L u = f g)
    (σ : L.field ≃ₐ[F] L.field) :
    finiteStageOneCocycleValue F f L hvalues σ = σ • u / u := by
  apply stageUnitMap_injective F L
  calc
    stageUnitMap F L (finiteStageOneCocycleValue F f L hvalues σ) =
        f (stageAutomorphismLift F L σ) :=
      stageUnitMap_finiteStageOneCocycleValue F f L hvalues σ
    _ = stageAutomorphismLift F L σ • stageUnitMap F L u /
          stageUnitMap F L u := (hcob (stageAutomorphismLift F L σ)).symm
    _ = stageUnitMap F L (σ • u / u) := by
      rw [smul_stageUnitMap,
        restrictedStageUnitMap_stageAutomorphismLift, map_div]

/-- If a cocycle is the coboundary of a unit already in its value stage,
its descended ideal class is principal. -/
theorem finiteStageHilbert90DescendedClass_eq_one_of_stage_coboundary
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ v : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L v = f g)
    (u : FiniteStageUnitNorms.UnitGroup L.field)
    (hcob : ∀ g : TowerGaloisGroup F,
      g • stageUnitMap F L u / stageUnitMap F L u = f g) :
    finiteStageHilbert90DescendedClass F hcubic f hf L hvalues = 1 := by
  let β := finiteStageHilbert90Generator F hcubic f hf L hvalues
  let uField := stageUnitToFieldUnit F L u
  have hsame : ∀ σ : L.field ≃ₐ[F] L.field,
      Units.map σ.toMonoidHom β / β =
        Units.map σ.toMonoidHom uField / uField := by
    intro σ
    have hβ := finiteStageHilbert90Generator_spec
      F hcubic f hf L hvalues σ
    change Units.map σ.toMonoidHom β / β =
      finiteStageFieldOneCocycleValue F f L hvalues σ at hβ
    rw [hβ]
    change stageUnitToFieldUnit F L
        (finiteStageOneCocycleValue F f L hvalues σ) =
      Units.map σ.toMonoidHom (stageUnitToFieldUnit F L u) /
        stageUnitToFieldUnit F L u
    rw [finiteStageOneCocycleValue_eq_of_stage_coboundary
      F f L hvalues u hcob, map_div, stageUnitToFieldUnit_smul]
    apply congrArg
      (fun z : L.fieldˣ ↦ z / stageUnitToFieldUnit F L u)
    apply Units.ext
    rfl
  obtain ⟨a, ha0, hβu⟩ :=
    exists_base_scalar_of_same_finite_coboundary F L β uField hsame
  let I := finiteStageHilbert90DescendedIdeal F hcubic f hf L hvalues
  have hunitSpan :
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (u : L.field) = 1 := by
    rw [← FractionalIdeal.spanSingleton_one,
      FractionalIdeal.spanSingleton_eq_spanSingleton]
    refine ⟨u⁻¹, ?_⟩
    rw [Units.smul_def, Algebra.smul_def]
    set_option synthInstance.maxHeartbeats 200000 in
    simp
  have hI : I = FractionalIdeal.spanSingleton (𝓞 F)⁰ a := by
    apply FractionalIdeal.extendedHom_injective
      (𝓞 F) F (L := L.field) (B := 𝓞 L.field)
    calc
      FractionalIdeal.extendedHom L.field (𝓞 L.field) I =
          FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (β : L.field) := by
        simpa only [finiteStageHilbert90PrincipalIdeal_coe] using
          extendedHom_finiteStageHilbert90DescendedIdeal
            F hcubic f hf L hvalues
      _ = FractionalIdeal.spanSingleton (𝓞 L.field)⁰
            (algebraMap F L.field a * (u : L.field)) := by
        exact congrArg (FractionalIdeal.spanSingleton (𝓞 L.field)⁰) hβu
      _ = FractionalIdeal.spanSingleton (𝓞 L.field)⁰
            (algebraMap F L.field a) *
          FractionalIdeal.spanSingleton (𝓞 L.field)⁰ (u : L.field) := by
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton]
      _ = FractionalIdeal.spanSingleton (𝓞 L.field)⁰
            (algebraMap F L.field a) := by rw [hunitSpan, mul_one]
      _ = FractionalIdeal.extendedHom L.field (𝓞 L.field)
            (FractionalIdeal.spanSingleton (𝓞 F)⁰ a) := by
        rw [FractionalIdeal.extendedHom_spanSingleton,
          fractionRingMap_ringOfIntegers_eq_algebraMap F L.field]
  apply ClassGroup.mk_eq_one_iff.mpr
  exact (FractionalIdeal.isPrincipal_iff I).mpr ⟨a, hI⟩

/-- The usual multiplicative coboundary predicate for a continuous
tower-unit one-cocycle. -/
def IsContinuousOneCoboundary (c : ContinuousOneCocycleGroup F) : Prop :=
  ∃ u : TowerUnitGroup F,
    ∀ g : TowerGaloisGroup F, g • u / u = c.1 g

/-- The kernel of the descended-class homomorphism is exactly the subgroup
of continuous unit coboundaries. -/
theorem continuousOneCocycleDescendedClass_eq_one_iff_coboundary
    (hcubic : Module.finrank ℚ F = 3)
    (c : ContinuousOneCocycleGroup F) :
    continuousOneCocycleDescendedClass F hcubic c = 1 ↔
      IsContinuousOneCoboundary F c := by
  constructor
  · intro hclass
    exact isContinuousOneCoboundary_of_descendedClass_eq_one
      F hcubic c.1 c.2
        (chosenOneCocycleValueStage F c)
        (chosenOneCocycleValueStage_spec F c) hclass
  · rintro ⟨u, hcob⟩
    obtain ⟨Lu, uLu, huLu⟩ := exists_stageUnit_preimage F u
    let Lc := chosenOneCocycleValueStage F c
    let N := FiniteStageUnitNorms.Stage.sup F Lc Lu
    let hLcN : Lc.field ≤ N.field :=
      FiniteStageUnitNorms.Stage.le_sup_left F Lc Lu
    let hLuN : Lu.field ≤ N.field :=
      FiniteStageUnitNorms.Stage.le_sup_right F Lc Lu
    let hvaluesC := chosenOneCocycleValueStage_spec F c
    let hvaluesN := finiteStageValues_of_le F c.1 Lc N hLcN hvaluesC
    let uN := stageUnitInclusion F hLuN uLu
    have huN : stageUnitMap F N uN = u := by
      calc
        stageUnitMap F N uN = stageUnitMap F Lu uLu := by
          exact DFunLike.congr_fun
            (stageUnitMap_comp_stageUnitInclusion F hLuN) uLu
        _ = u := huLu
    have hcobN : ∀ g : TowerGaloisGroup F,
        g • stageUnitMap F N uN / stageUnitMap F N uN = c.1 g := by
      intro g
      rw [huN]
      exact hcob g
    have hN : finiteStageHilbert90DescendedClass
        F hcubic c.1 c.2 N hvaluesN = 1 :=
      finiteStageHilbert90DescendedClass_eq_one_of_stage_coboundary
        F hcubic c.1 c.2 N hvaluesN uN hcobN
    change finiteStageHilbert90DescendedClass
      F hcubic c.1 c.2 Lc hvaluesC = 1
    rw [finiteStageHilbert90DescendedClass_eq F hcubic c.1 c.2
      Lc N hvaluesC hvaluesN]
    exact hN

/-- The actual subgroup of continuous unit coboundaries, identified as the
kernel of the descended-class homomorphism. -/
noncomputable def continuousOneCoboundaries
    (hcubic : Module.finrank ℚ F = 3) :
    Subgroup (ContinuousOneCocycleGroup F) :=
  (continuousOneCocycleDescendedClassHom F hcubic).ker

theorem mem_continuousOneCoboundaries_iff
    (hcubic : Module.finrank ℚ F = 3)
    (c : ContinuousOneCocycleGroup F) :
    c ∈ continuousOneCoboundaries F hcubic ↔
      IsContinuousOneCoboundary F c := by
  rw [continuousOneCoboundaries, MonoidHom.mem_ker]
  exact continuousOneCocycleDescendedClass_eq_one_iff_coboundary
    F hcubic c

/-- First continuous cohomology of the tower-unit module, in explicit
multiplicative degree-one form. -/
noncomputable abbrev ContinuousUnitH1
    (hcubic : Module.finrank ℚ F = 3) :=
  ContinuousOneCocycleGroup F ⧸ continuousOneCoboundaries F hcubic

/-- The descended ideal class map on continuous unit `H¹`. -/
noncomputable def continuousUnitH1ToClassGroup
    (hcubic : Module.finrank ℚ F = 3) :
    ContinuousUnitH1 F hcubic →* ClassGroup (𝓞 F) :=
  QuotientGroup.kerLift
    (continuousOneCocycleDescendedClassHom F hcubic)

theorem continuousUnitH1ToClassGroup_injective
    (hcubic : Module.finrank ℚ F = 3) :
    Function.Injective (continuousUnitH1ToClassGroup F hcubic) :=
  QuotientGroup.kerLift_injective
    (continuousOneCocycleDescendedClassHom F hcubic)

/-- Every class in continuous tower-unit `H¹` maps to a class killed by a
power of three. -/
theorem exists_three_power_killing_continuousUnitH1ToClassGroup
    (hcubic : Module.finrank ℚ F = 3)
    (x : ContinuousUnitH1 F hcubic) :
    ∃ k : ℕ, (continuousUnitH1ToClassGroup F hcubic x) ^ (3 ^ k) = 1 := by
  induction x using Quotient.inductionOn' with
  | _ c =>
      obtain ⟨k, hk⟩ :=
        exists_three_power_killing_finiteStageHilbert90DescendedClass
          F hcubic c.1 c.2
            (chosenOneCocycleValueStage F c)
            (chosenOneCocycleValueStage_spec F c)
      refine ⟨k, ?_⟩
      exact hk

end Submission.Tower.TowerUnits

