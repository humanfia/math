import Submission.ShafarevichKoch.PrincipalIdealSequence

/-!
# Canonical and actual field-unit representations

The principal-ideal sequence is most naturally built using Mathlib's
canonical fraction field of `ᵊ_L`, while the idèle sequence uses `Lˣ` itself.
This file proves that the two Galois representations are equivariantly
isomorphic. Thus later arithmetic maps can use either presentation without
silently changing the action at their common endpoint.
-/

namespace Submission.ShafarevichKoch

open CategoryTheory
open NumberField

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

/-- The natural relative-Galois action on `Lˣ`. -/
@[reducible]
def fieldUnitAction : MulDistribMulAction (L ≃ₐ[F] L) Lˣ where
  smul sigma x := Units.mapEquiv sigma.toRingEquiv.toMulEquiv x
  one_smul x := by
    apply Units.ext
    rfl
  mul_smul sigma tau x := by
    apply Units.ext
    rfl
  smul_one sigma := map_one (Units.mapEquiv sigma.toRingEquiv.toMulEquiv)
  smul_mul sigma x y := map_mul (Units.mapEquiv sigma.toRingEquiv.toMulEquiv) x y

/-- The integral representation carried by `Lˣ`. -/
@[reducible]
def fieldUnitRep : Rep ℤ (L ≃ₐ[F] L) := by
  letI : MulDistribMulAction (L ≃ₐ[F] L) Lˣ := fieldUnitAction F L
  exact Rep.ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ

/-- The canonical fraction field of `ᵊ_L` is isomorphic to `L`. -/
def canonicalFractionRingEquiv :
    FractionRing (NumberField.RingOfIntegers L) ≃+* L :=
  (FractionRing.algEquiv (NumberField.RingOfIntegers L) L).toRingEquiv

/-- The canonical fraction-field equivalence commutes with relative Galois
conjugation. -/
theorem canonicalFractionRingEquiv_conjugation
    (sigma : L ≃ₐ[F] L)
    (x : FractionRing (NumberField.RingOfIntegers L)) :
    canonicalFractionRingEquiv L
        (IsFractionRing.ringEquivOfRingEquiv
          (ringOfIntegersEquiv F L sigma) x) =
      sigma (canonicalFractionRingEquiv L x) := by
  let left : FractionRing (NumberField.RingOfIntegers L) →+* L :=
    (canonicalFractionRingEquiv L).toRingHom.comp
      (IsFractionRing.ringEquivOfRingEquiv
        (K := FractionRing (NumberField.RingOfIntegers L))
        (L := FractionRing (NumberField.RingOfIntegers L))
        (ringOfIntegersEquiv F L sigma)).toRingHom
  let right : FractionRing (NumberField.RingOfIntegers L) →+* L :=
    sigma.toRingEquiv.toRingHom.comp
      (canonicalFractionRingEquiv L).toRingHom
  have h : left = right := by
    apply IsFractionRing.ringHom_ext
      (A := NumberField.RingOfIntegers L)
      (K := FractionRing (NumberField.RingOfIntegers L))
    intro r
    dsimp only [left, right, RingHom.comp_apply]
    change canonicalFractionRingEquiv L
        (IsFractionRing.ringEquivOfRingEquiv
          (ringOfIntegersEquiv F L sigma)
          (algebraMap (NumberField.RingOfIntegers L)
            (FractionRing (NumberField.RingOfIntegers L)) r)) =
      sigma (canonicalFractionRingEquiv L
        (algebraMap (NumberField.RingOfIntegers L)
          (FractionRing (NumberField.RingOfIntegers L)) r))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change (FractionRing.algEquiv (NumberField.RingOfIntegers L) L)
        (algebraMap (NumberField.RingOfIntegers L)
          (FractionRing (NumberField.RingOfIntegers L))
          (ringOfIntegersEquiv F L sigma r)) =
      sigma ((FractionRing.algEquiv (NumberField.RingOfIntegers L) L)
        (algebraMap (NumberField.RingOfIntegers L)
          (FractionRing (NumberField.RingOfIntegers L)) r))
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
    rfl
  exact RingHom.congr_fun h x

/-- Units of the canonical fraction field and units of `L` are isomorphic
as integral Galois representations. -/
def fractionFieldUnitIso :
    fractionFieldUnitRep F L ≅ fieldUnitRep F L := by
  let eMul : (FractionRing (NumberField.RingOfIntegers L))ˣ ≃* Lˣ :=
    Units.mapEquiv (canonicalFractionRingEquiv L).toMulEquiv
  let eLin : Additive (FractionRing (NumberField.RingOfIntegers L))ˣ ≃ₗ[ℤ]
      Additive Lˣ := eMul.toAdditive.toIntLinearEquiv
  apply Rep.mkIso
  apply Representation.Equiv.mk eLin
  intro sigma
  apply LinearMap.ext
  intro x
  apply Additive.ext
  apply Units.ext
  exact canonicalFractionRingEquiv_conjugation F L sigma x.toMul

/-- The principal-ideal sequence with its middle term presented as the actual
field-unit group `Lˣ`. -/
def fieldPrincipalIdealShortComplex :
    ShortComplex (Rep ℤ (L ≃ₐ[F] L)) :=
  ShortComplex.mk
    (integerUnitInclusion F L ≫ (fractionFieldUnitIso F L).hom)
    ((fractionFieldUnitIso F L).inv ≫ toPrincipalFractionalIdeal F L)
    (by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      exact (principalIdealShortComplex F L).zero)

/-- Replacing the canonical fraction field by `L` does not change the
equivariant principal-ideal sequence. -/
def principalIdealShortComplexIso :
    principalIdealShortComplex F L ≅ fieldPrincipalIdealShortComplex F L :=
  ShortComplex.isoMk (Iso.refl _) (fractionFieldUnitIso F L) (Iso.refl _)
    (by simp [fieldPrincipalIdealShortComplex, principalIdealShortComplex])
    (by simp [fieldPrincipalIdealShortComplex, principalIdealShortComplex])

/-- The actual-field-unit presentation of the principal-ideal sequence is
short exact. -/
theorem fieldPrincipalIdealShortExact :
    (fieldPrincipalIdealShortComplex F L).ShortExact :=
  ShortComplex.shortExact_of_iso (principalIdealShortComplexIso F L)
    (principalIdealShortExact F L)

end

end Submission.ShafarevichKoch
