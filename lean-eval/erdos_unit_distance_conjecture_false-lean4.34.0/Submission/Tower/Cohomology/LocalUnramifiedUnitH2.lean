import Submission.External.CFT.LocalClassFieldTheory.Finite.Unramified.Norm
import Submission.External.CFT.LocalClassFieldTheory.ClassFormation.Valuation
import Submission.Tower.Cohomology.CyclicH2NormVanishing

/-!
# Degree-two cohomology of units in an unramified local extension

This file connects the audited local norm-surjectivity theorem to Mathlib's
finite-cyclic group cohomology.  The precise norm statement is surjectivity
onto invariant upstairs units.  We prove that a Galois-invariant valuation
unit descends to a base valuation unit, identify the orbit norm with the
integer-unit field norm, and conclude that degree-two cohomology vanishes.
-/

namespace Submission.Tower.Cohomology

open CategoryTheory Limits
open scoped ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

set_option linter.style.haveILetI false

/-- The integral-closure restriction of the Galois action to valuation-ring
units. -/
@[instance_reducible]
noncomputable def galoisIntegerUnitAction
    (K L : Type) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    MulDistribMulAction (Gal(L/K)) 𝒪[L]ˣ := {
  smul := fun σ u => Units.mapEquiv
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv u
  one_smul := by intro u; apply Units.ext; rfl
  mul_smul := by intro σ τ u; apply Units.ext; rfl
  smul_one := by
    intro σ
    apply Units.ext
    change galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ 1 = 1
    exact map_one _
  smul_mul := by
    intro σ u v
    apply Units.ext
    change galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
        ((u : 𝒪[L]) * (v : 𝒪[L])) =
      galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ (u : 𝒪[L]) *
        galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ (v : 𝒪[L])
    exact map_mul _ _ _ }

/-- A Galois-fixed unit of the extension's valuation ring comes from a unit
of the base valuation ring. -/
theorem exists_base_integerUnit_of_galois_fixed
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (y : 𝒪[L]ˣ)
    (hy : ∀ σ : Gal(L/K),
      Units.mapEquiv
        (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv y = y) :
    ∃ x : 𝒪[K]ˣ, integerUnitsMapOfValuationExtension K L x = y := by
  have hyfield : ∀ σ : Gal(L/K),
      σ ((((y : 𝒪[L]ˣ) : 𝒪[L]) : L)) = (((y : 𝒪[L]ˣ) : 𝒪[L]) : L) := by
    intro σ
    have h := congrArg (fun z : 𝒪[L]ˣ => (((z : 𝒪[L]ˣ) : 𝒪[L]) : L)) (hy σ)
    simpa [galoisGroupIntegerRingEquivOfIsIntegralClosure_apply] using h
  obtain ⟨x, hx⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed
      ((((y : 𝒪[L]ˣ) : 𝒪[L]) : L))).2 hyfield
  have hx0 : x ≠ 0 := by
    intro hzero
    have : ((((y : 𝒪[L]ˣ) : 𝒪[L]) : L)) = 0 := by
      rw [← hx, hzero, map_zero]
    apply Units.ne_zero y
    apply Subtype.ext
    exact this
  have hyval : ValuativeRel.valuation L (algebraMap K L x) = 1 := by
    rw [hx]
    have h := Valuation.Integers.valuation_unit
      (Valuation.integer.integers (ValuativeRel.valuation L)) y
    change ValuativeRel.valuation L ((((y : 𝒪[L]ˣ) : 𝒪[L]) : L)) = 1 at h
    exact h
  have hxval : ValuativeRel.valuation K x = 1 :=
    (Valuation.HasExtension.val_map_eq_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation L) x).1 hyval
  let uK : 𝒪[K]ˣ := {
    val := ⟨x, (Valuation.mem_integer_iff (ValuativeRel.valuation K) x).2 hxval.le⟩
    inv := ⟨x⁻¹, (Valuation.mem_integer_iff (ValuativeRel.valuation K) x⁻¹).2 (by
      simp [hxval])⟩
    val_inv := by ext; exact mul_inv_cancel₀ hx0
    inv_val := by ext; exact inv_mul_cancel₀ hx0 }
  refine ⟨uK, ?_⟩
  apply Units.ext
  apply Subtype.ext
  exact hx

/-- In a finite unramified Galois extension of nonarchimedean local fields,
every invariant valuation-ring unit is an orbit norm. -/
theorem integerUnit_orbitNorm_surjective_on_invariants
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    letI := galoisIntegerUnitAction K L
    ∀ y : 𝒪[L]ˣ, (∀ σ : Gal(L/K), σ • y = y) →
      ∃ z : 𝒪[L]ˣ, ∏ σ : Gal(L/K), σ • z = y := by
  intro y hy
  obtain ⟨uK, huK⟩ := exists_base_integerUnit_of_galois_fixed K L y (fun σ => by
    exact hy σ)
  obtain ⟨z, hz⟩ :=
    LocalClassFieldTheory.normIntegerUnits_surjective_unramified_of_isIntegralClosure K L uK
  refine ⟨z, ?_⟩
  change (∏ σ : Gal(L/K), Units.mapEquiv
    (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ).toMulEquiv z) = y
  have hprod :=
    LocalClassFieldTheory.integerUnitsMap_normIntegerUnits_eq_galoisGroup_prod_of_isIntegralClosure
      K L z
  rw [hz] at hprod
  exact hprod.symm.trans huK

/-- Degree-two cohomology of the valuation-ring unit representation vanishes
for a finite unramified Galois extension of nonarchimedean local fields. -/
theorem localIntegerUnits_hTwo_isZero_of_unramified
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    letI := galoisIntegerUnitAction K L
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ) 2) := by
  letI : IsCyclic Gal(L/K) :=
    isCyclic_of_injective
      (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L)
      (galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation K L)
  letI : CommGroup Gal(L/K) := IsCyclic.commGroup
  letI := galoisIntegerUnitAction K L
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  exact hTwo_isZero_of_cyclic_invariant_multiplicative_norm_surjective
    g hg (integerUnit_orbitNorm_surjective_on_invariants K L)

/-- The same vanishing statement for the integer-unit action used by the
ported class-formation and idèle decomposition APIs. -/
theorem localIntegerUnits_hTwo_isZero_of_unramified_classFormationAction
    (K L : Type)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [IsUnramifiedValuedExtension K L] :
    letI := LocalClassFieldTheory.galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure
      K L
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ) 2) := by
  change
    letI := galoisIntegerUnitAction K L
    IsZero (groupCohomology
      (Rep.ofMulDistribMulAction Gal(L/K) 𝒪[L]ˣ) 2)
  exact localIntegerUnits_hTwo_isZero_of_unramified K L

end Submission.Tower.Cohomology
