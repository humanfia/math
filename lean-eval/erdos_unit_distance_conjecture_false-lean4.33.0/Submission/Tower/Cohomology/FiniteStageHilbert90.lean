import Submission.Tower.Cohomology.FiniteStageOneCocycles
import Submission.Tower.Cohomology.FractionalIdealExponents
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-!
# Hilbert 90 for finite-stage tower-unit cocycles

This file carries the finite-stage unit cocycles constructed in
`FiniteStageOneCocycles` into the multiplicative group of the stage field.
Noether's Hilbert theorem 90 then supplies a field element whose principal
fractional ideal is Galois invariant.  This is the first half of the standard
injection from unit `H¹` into the capitulation kernel of the base class group.
-/

namespace Submission.Tower.TowerUnits

open NumberField
open scoped NumberField Pointwise nonZeroDivisors

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- Pin the intended generic action instance on field units.  This avoids an
expensive search through the several general actions on `Units`. -/
local instance (priority := 10000) fieldUnitMulDistribMulAction
    {K L : Type*} [CommSemiring K] [Semiring L] [Algebra K L] :
    MulDistribMulAction (L ≃ₐ[K] L) Lˣ :=
  AlgEquiv.instMulDistribMulActionUnits

/-- Inclusion of the units of a stage's ring of integers into the units of
the stage field. -/
noncomputable def stageUnitToFieldUnit
    (L : FiniteStageUnitNorms.Stage F) :
    FiniteStageUnitNorms.UnitGroup L.field →* L.fieldˣ :=
  Units.map (algebraMap (𝓞 L.field) L.field).toMonoidHom

@[simp]
theorem stageUnitToFieldUnit_coe
    (L : FiniteStageUnitNorms.Stage F)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    ((stageUnitToFieldUnit F L u : L.fieldˣ) : L.field) =
      (u : L.field) :=
  rfl

/-- Inclusion of integral units into field units commutes with the natural
finite Galois action. -/
theorem stageUnitToFieldUnit_smul
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field)
    (u : FiniteStageUnitNorms.UnitGroup L.field) :
    stageUnitToFieldUnit F L (σ • u) =
      Units.map σ (stageUnitToFieldUnit F L u) := by
  apply Units.ext
  rfl

/-- A stage-unit cocycle, viewed as a field-unit cocycle. -/
noncomputable def finiteStageFieldOneCocycleValue
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field) : L.fieldˣ :=
  stageUnitToFieldUnit F L
    (finiteStageOneCocycleValue F f L hvalues σ)

/-- The field-unit value function retains the one-cocycle identity. -/
theorem finiteStageFieldOneCocycleValue_isMulCocycle
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    @groupCohomology.IsMulCocycle₁
      (L.field ≃ₐ[F] L.field) L.fieldˣ
      inferInstance inferInstance
      (AlgEquiv.instMulDistribMulActionUnits.toSMul)
      (finiteStageFieldOneCocycleValue F f L hvalues) := by
  intro σ τ
  change stageUnitToFieldUnit F L
      (finiteStageOneCocycleValue F f L hvalues (σ * τ)) =
    Units.map σ
        (stageUnitToFieldUnit F L
          (finiteStageOneCocycleValue F f L hvalues τ)) *
      stageUnitToFieldUnit F L
        (finiteStageOneCocycleValue F f L hvalues σ)
  rw [finiteStageOneCocycleValue_isMulCocycle F hcubic f hf L hvalues,
    map_mul, stageUnitToFieldUnit_smul]

/-- A Hilbert-90 generator for the field-unit cocycle associated to a
finite-stage tower-unit cocycle. -/
noncomputable def finiteStageHilbert90Generator
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) : L.fieldˣ :=
  Classical.choose
    (groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      (finiteStageFieldOneCocycleValue F f L hvalues)
      (finiteStageFieldOneCocycleValue_isMulCocycle
        F hcubic f hf L hvalues))

/-- The defining Hilbert-90 quotient identity. -/
theorem finiteStageHilbert90Generator_spec
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field) :
    Units.map σ (finiteStageHilbert90Generator F hcubic f hf L hvalues) /
        finiteStageHilbert90Generator F hcubic f hf L hvalues =
      finiteStageFieldOneCocycleValue F f L hvalues σ :=
  Classical.choose_spec
    (groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      (finiteStageFieldOneCocycleValue F f L hvalues)
      (finiteStageFieldOneCocycleValue_isMulCocycle
        F hcubic f hf L hvalues)) σ

/-- Rearranged Hilbert-90 identity. -/
theorem smul_finiteStageHilbert90Generator
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field) :
    Units.map σ (finiteStageHilbert90Generator F hcubic f hf L hvalues) =
      finiteStageFieldOneCocycleValue F f L hvalues σ *
        finiteStageHilbert90Generator F hcubic f hf L hvalues := by
  rw [← finiteStageHilbert90Generator_spec F hcubic f hf L hvalues σ]
  exact div_mul_cancel _ _ |>.symm

/-- The action of a stage automorphism on fractional ideals, obtained by
transporting both its ring of integers and its fraction field. -/
noncomputable def stageFractionalIdealAction
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field) :
    FractionalIdeal (𝓞 L.field)⁰ L.field ≃+*
      FractionalIdeal (𝓞 L.field)⁰ L.field :=
  FractionalIdeal.ringEquivOfRingEquiv L.field L.field
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv)

/-- Extending the restriction of a field automorphism from the ring of
integers back to its fraction field recovers the original automorphism. -/
theorem fractionRingEquiv_mapRingEquiv_eq
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field) :
    IsFractionRing.ringEquivOfRingEquiv (K := L.field) (L := L.field)
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv) =
      σ.toRingEquiv := by
  apply RingEquiv.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := 𝓞 L.field)
  intro x
  change
    IsFractionRing.ringEquivOfRingEquiv
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
        (algebraMap (𝓞 L.field) L.field x) =
      σ (algebraMap (𝓞 L.field) L.field x)
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl

/-- The principal fractional ideal of the Hilbert-90 generator is fixed by
every finite-stage Galois automorphism. -/
theorem stageFractionalIdealAction_spanHilbert90Generator
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field) :
    stageFractionalIdealAction F L σ
        (FractionalIdeal.spanSingleton (𝓞 L.field)⁰
          (finiteStageHilbert90Generator F hcubic f hf L hvalues : L.field)) =
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰
        (finiteStageHilbert90Generator F hcubic f hf L hvalues : L.field) := by
  rw [stageFractionalIdealAction,
    FractionalIdeal.ringEquivOfRingEquiv_spanSingleton,
    fractionRingEquiv_mapRingEquiv_eq F L σ]
  rw [eq_comm, FractionalIdeal.spanSingleton_eq_spanSingleton]
  refine ⟨finiteStageOneCocycleValue F f L hvalues σ, ?_⟩
  rw [Units.smul_def, Algebra.smul_def]
  exact (congrArg Units.val
    (smul_finiteStageHilbert90Generator F hcubic f hf L hvalues σ)).symm

/-- The nonzero principal fractional ideal associated to the Hilbert-90
generator, bundled as a unit in the fractional-ideal monoid. -/
noncomputable def finiteStageHilbert90PrincipalIdeal
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    (FractionalIdeal (𝓞 L.field)⁰ L.field)ˣ :=
  Units.mk0
    (FractionalIdeal.spanSingleton (𝓞 L.field)⁰
      (finiteStageHilbert90Generator F hcubic f hf L hvalues : L.field))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (Units.ne_zero
        (finiteStageHilbert90Generator F hcubic f hf L hvalues)))

@[simp]
theorem finiteStageHilbert90PrincipalIdeal_coe
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g) :
    (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
        FractionalIdeal (𝓞 L.field)⁰ L.field) =
      FractionalIdeal.spanSingleton (𝓞 L.field)⁰
        (finiteStageHilbert90Generator F hcubic f hf L hvalues : L.field) :=
  rfl

/-- The prime exponent of the Hilbert-90 principal ideal is constant under
the natural action of every stage automorphism on height-one primes. -/
theorem count_finiteStageHilbert90PrincipalIdeal_equiv
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (σ : L.field ≃ₐ[F] L.field)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field)) :
    FractionalIdeal.count L.field
        (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv) v)
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field) =
      FractionalIdeal.count L.field v
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field) := by
  have h := _root_.Submission.Tower.FractionalIdealExponents.count_ringEquivOfRingEquiv
    (K := L.field) (L := L.field)
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
    (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues) v
  change FractionalIdeal.count L.field _
      (stageFractionalIdealAction F L σ
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field)) = _ at h
  rw [finiteStageHilbert90PrincipalIdeal_coe,
    stageFractionalIdealAction_spanHilbert90Generator] at h
  exact h

/-- The two standard descriptions of the action of a stage automorphism on
its ring of integers agree: restriction through integral closure is the
restriction supplied directly by `RingOfIntegers.mapRingEquiv`. -/
theorem mapRingEquiv_eq_galRestrict
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field) :
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom =
      (galRestrict (𝓞 F) F L.field (𝓞 L.field) σ).toRingHom := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change σ (algebraMap (𝓞 L.field) L.field x) =
    algebraMap (𝓞 L.field) L.field
      (galRestrict (𝓞 F) F L.field (𝓞 L.field) σ x)
  exact algebraMap_galRestrict_apply (𝓞 F) σ x |>.symm

/-- Transporting a height-one prime by the ring-of-integers restriction of
a stage automorphism agrees with the standard action on primes above a base
prime. -/
theorem equiv_heightOne_eq_smul
    (L : FiniteStageUnitNorms.Stage F)
    (σ : L.field ≃ₐ[F] L.field)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (P : p.asIdeal.primesOver (𝓞 L.field)) :
    (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
        (RingOfIntegers.mapRingEquiv σ.toRingEquiv)
        ⟨P.1, P.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩).asIdeal =
      (σ • P).1 := by
  change Ideal.comap
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv).symm.toRingHom P.1 =
    Ideal.map
      (galRestrict (𝓞 F) F L.field (𝓞 L.field) σ).toRingHom P.1
  rw [← mapRingEquiv_eq_galRestrict F L σ]
  exact Ideal.comap_symm (RingOfIntegers.mapRingEquiv σ.toRingEquiv)

/-- The prime exponent of the invariant Hilbert-90 ideal is constant on all
primes of the stage lying over a fixed height-one prime of the base. -/
theorem count_finiteStageHilbert90PrincipalIdeal_constant_over
    (hcubic : Module.finrank ℚ F = 3)
    (f : ContinuousMap (TowerGaloisGroup F) (TowerUnitGroup F))
    (hf : IsContinuousOneCocycle F f)
    (L : FiniteStageUnitNorms.Stage F)
    (hvalues : ∀ g : TowerGaloisGroup F,
      ∃ uL : FiniteStageUnitNorms.UnitGroup L.field,
        stageUnitMap F L uL = f g)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    (P Q : p.asIdeal.primesOver (𝓞 L.field)) :
    FractionalIdeal.count L.field
        ⟨P.1, P.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field) =
      FractionalIdeal.count L.field
        ⟨Q.1, Q.2.1,
          Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
        (finiteStageHilbert90PrincipalIdeal F hcubic f hf L hvalues :
          FractionalIdeal (𝓞 L.field)⁰ L.field) := by
  let vP : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field) :=
    ⟨P.1, P.2.1,
      Ideal.ne_bot_of_mem_primesOver p.ne_bot P.2⟩
  let vQ : IsDedekindDomain.HeightOneSpectrum (𝓞 L.field) :=
    ⟨Q.1, Q.2.1,
      Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq
    (𝓞 F) F L.field (𝓞 L.field) Q.2 P.2
  have hmap : Ideal.map
      (galRestrict (𝓞 F) F L.field (𝓞 L.field) σ).toRingHom P.1 = Q.1 := by
    rw [← hσ]
    exact Ideal.map_comap_eq_self_of_equiv _ _
  have hv : IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
      (RingOfIntegers.mapRingEquiv σ.toRingEquiv) vP = vQ := by
    apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
    calc
      (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv
          (RingOfIntegers.mapRingEquiv σ.toRingEquiv) vP).asIdeal =
          (σ • P).1 := equiv_heightOne_eq_smul F L σ p P
      _ = Q.1 := hmap
      _ = vQ.asIdeal := rfl
  change FractionalIdeal.count L.field vP _ =
    FractionalIdeal.count L.field vQ _
  rw [← hv]
  exact (count_finiteStageHilbert90PrincipalIdeal_equiv
    F hcubic f hf L hvalues σ vP).symm

end Submission.Tower.TowerUnits
