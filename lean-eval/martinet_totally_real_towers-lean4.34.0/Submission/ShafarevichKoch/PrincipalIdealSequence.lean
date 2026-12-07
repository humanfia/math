import Submission.ShafarevichKoch.IdealClassSequence
import Submission.ShafarevichKoch.UnitTate

/-!
# The equivariant unit--principal-ideal sequence

This file constructs the canonical Galois-equivariant short exact sequence

`1 → ᵊ_Lˣ → Frac(ᵊ_L)ˣ → Prin(ᵊ_L) → 1`.

The first term is definitionally the integral-unit representation used by
the concrete Tate degree-zero norm quotient, and the last term is the
principal-fractional-ideal representation used by the ideal-class sequence.
-/

namespace Submission.ShafarevichKoch

open CategoryTheory NumberField
open scoped nonZeroDivisors

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

attribute [local instance 10000] Rep.hV1 Rep.hV2

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

private abbrev FracIntegers := FractionRing (NumberField.RingOfIntegers L)

@[instance_reducible]
private def ringOfIntegersAction :
    MulSemiringAction (L ≃ₐ[F] L) (NumberField.RingOfIntegers L) where
  smul sigma x := ringOfIntegersEquiv F L sigma x
  one_smul x := by
    change ringOfIntegersEquiv F L 1 x = x
    rw [ringOfIntegersEquiv_one]
    rfl
  mul_smul sigma tau x := by
    change ringOfIntegersEquiv F L (sigma * tau) x = _
    rw [ringOfIntegersEquiv_mul]
    rfl
  smul_zero sigma := map_zero (ringOfIntegersEquiv F L sigma)
  smul_add sigma x y := map_add (ringOfIntegersEquiv F L sigma) x y
  smul_one sigma := map_one (ringOfIntegersEquiv F L sigma)
  smul_mul sigma x y := map_mul (ringOfIntegersEquiv F L sigma) x y

private local instance :
    MulSemiringAction (L ≃ₐ[F] L) (NumberField.RingOfIntegers L) :=
  ringOfIntegersAction F L

private local instance fractionFieldAction :
    MulSemiringAction (L ≃ₐ[F] L) (FracIntegers L) :=
  IsFractionRing.mulSemiringAction
    (L ≃ₐ[F] L) (NumberField.RingOfIntegers L) (FracIntegers L)

private local instance fractionFieldUnitsAction :
    MulDistribMulAction (L ≃ₐ[F] L) (FracIntegers L)ˣ :=
  Units.mulDistribMulActionRight

private local instance fractionalIdealsAction :
    MulDistribMulAction (L ≃ₐ[F] L) (FractionalIdealGroup L) :=
  fractionalIdealAction F L

/-- Units of the canonical fraction field, with the Galois action extended
from the ring of integers. -/
abbrev fractionFieldUnitRep : Rep ℤ (L ≃ₐ[F] L) :=
  Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (FracIntegers L)ˣ

/-- Extension of an algebraic-integer unit to the canonical fraction field. -/
def integerUnitInclusion :
    (integerUnitRep F L) ⟶ fractionFieldUnitRep F L := by
  let f : Additive (FieldUnits L) →ₗ[ℤ] Additive (FracIntegers L)ˣ :=
    (MonoidHom.toAdditive
      (Units.map (algebraMap (NumberField.RingOfIntegers L)
        (FracIntegers L)).toMonoidHom)).toIntLinearMap
  exact Rep.ofHom
    (f.intertwiningMap_of_isIntertwiningMap _ _ fun sigma u => by
      change Additive.ofMul
          (Units.map (algebraMap (NumberField.RingOfIntegers L)
            (FracIntegers L)).toMonoidHom
            (integerUnitsEquiv F L sigma u.toMul)) =
        Additive.ofMul
          (sigma • Units.map (algebraMap (NumberField.RingOfIntegers L)
            (FracIntegers L)).toMonoidHom u.toMul)
      apply Additive.ext
      apply Units.ext
      change algebraMap (NumberField.RingOfIntegers L) (FracIntegers L)
          (ringOfIntegersEquiv F L sigma u.toMul) =
        IsFractionRing.ringEquivOfRingEquiv
          (K := FracIntegers L) (L := FracIntegers L)
          (ringOfIntegersEquiv F L sigma)
          (algebraMap (NumberField.RingOfIntegers L) (FracIntegers L) u.toMul)
      exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap
        (K := FracIntegers L) (L := FracIntegers L)
        (ringOfIntegersEquiv F L sigma) u.toMul).symm)

/-- A fraction-field unit determines its principal fractional ideal. -/
def toPrincipalFractionalIdeal :
    fractionFieldUnitRep F L ⟶ principalFractionalIdealRep F L := by
  let f : Additive (FracIntegers L)ˣ →ₗ[ℤ]
      Additive (principalFractionalIdealSubgroup L) :=
    (MonoidHom.toAdditive
      (toPrincipalIdeal (NumberField.RingOfIntegers L)
        (FracIntegers L)).rangeRestrict).toIntLinearMap
  exact Rep.ofHom
    (f.intertwiningMap_of_isIntertwiningMap _ _ fun sigma x => by
      change Additive.ofMul
          ((toPrincipalIdeal (NumberField.RingOfIntegers L)
            (FracIntegers L)).rangeRestrict
              (Units.mapEquiv
                (IsFractionRing.ringEquivOfRingEquiv
                  (ringOfIntegersEquiv F L sigma)).toMulEquiv x.toMul)) =
        Additive.ofMul
          ⟨fractionalIdealEquiv F L sigma
              ((toPrincipalIdeal (NumberField.RingOfIntegers L)
                (FracIntegers L)) x.toMul),
            principalFractionalIdeal_stable F L sigma _
              (by
                change (toPrincipalIdeal (NumberField.RingOfIntegers L)
                  (FractionRing (NumberField.RingOfIntegers L))) x.toMul ∈
                    (toPrincipalIdeal (NumberField.RingOfIntegers L)
                      (FractionRing (NumberField.RingOfIntegers L))).range
                exact ⟨x.toMul, rfl⟩)⟩
      apply Additive.ext
      apply Subtype.ext
      apply Units.ext
      simp only [toMul_ofMul, Subtype.coe_mk]
      change (toPrincipalIdeal (NumberField.RingOfIntegers L)
          (FracIntegers L)
          (Units.mapEquiv
            (IsFractionRing.ringEquivOfRingEquiv
              (ringOfIntegersEquiv F L sigma)).toMulEquiv x.toMul) :
            FractionalIdeal (NumberField.RingOfIntegers L)⁰ (FracIntegers L)) =
        (fractionalIdealEquiv F L sigma
          (toPrincipalIdeal (NumberField.RingOfIntegers L)
            (FracIntegers L) x.toMul) :
              FractionalIdeal (NumberField.RingOfIntegers L)⁰ (FracIntegers L))
      simpa only [fractionalIdealEquiv, Units.coe_mapEquiv,
        RingEquiv.coe_toMulEquiv, RingEquiv.toMulEquiv_eq_coe,
        coe_toPrincipalIdeal] using
        (FractionalIdeal.ringEquivOfRingEquiv_spanSingleton
          (K := FracIntegers L) (L := FracIntegers L)
          (ringOfIntegersEquiv F L sigma)
          (x.toMul : FracIntegers L)).symm)

private theorem toPrincipalIdeal_map_integerUnit_eq_one
    (u : (NumberField.RingOfIntegers L)ˣ) :
    toPrincipalIdeal (NumberField.RingOfIntegers L) (FracIntegers L)
        (Units.map (algebraMap (NumberField.RingOfIntegers L)
          (FracIntegers L)).toMonoidHom u) = 1 := by
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.coe_map, Units.val_one]
  apply FractionalIdeal.coeToSubmodule_injective
  simp only [FractionalIdeal.coe_spanSingleton, FractionalIdeal.coe_one]
  exact Submodule.span_singleton_eq_one_iff.mpr ⟨u, rfl⟩

@[simp]
theorem integerUnitInclusion_apply (u : Additive (FieldUnits L)) :
    integerUnitInclusion F L u =
      Additive.ofMul
        (Units.map (algebraMap (NumberField.RingOfIntegers L)
          (FracIntegers L)).toMonoidHom u.toMul) :=
  rfl

@[simp]
theorem toPrincipalFractionalIdeal_apply (x : Additive (FracIntegers L)ˣ) :
    toPrincipalFractionalIdeal F L x =
      Additive.ofMul
        ((toPrincipalIdeal (NumberField.RingOfIntegers L)
          (FracIntegers L)).rangeRestrict x.toMul) :=
  rfl

/-- The kernel of the principal-ideal map consists exactly of integral
units. -/
theorem toPrincipalIdeal_ker :
    (toPrincipalIdeal (NumberField.RingOfIntegers L)
      (FracIntegers L)).ker =
      (Units.map (algebraMap (NumberField.RingOfIntegers L)
        (FracIntegers L)).toMonoidHom).range := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  rw [Units.ext_iff, coe_toPrincipalIdeal]
  constructor
  · intro hx
    have hx' : Submodule.span (NumberField.RingOfIntegers L)
        ({(x : FracIntegers L)} : Set _) = 1 := by
      simpa only [FractionalIdeal.coe_spanSingleton, Units.val_one,
        FractionalIdeal.coe_one] using
        congrArg
          (fun I : FractionalIdeal
              (NumberField.RingOfIntegers L)⁰ (FracIntegers L) =>
            (I : Submodule (NumberField.RingOfIntegers L) (FracIntegers L))) hx
    obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_one_iff.mp hx'
    exact ⟨u, Units.ext hu.symm⟩
  · rintro ⟨u, rfl⟩
    change FractionalIdeal.spanSingleton
      (NumberField.RingOfIntegers L)⁰
      (algebraMap (NumberField.RingOfIntegers L)
        (FracIntegers L) (u : NumberField.RingOfIntegers L)) = 1
    have hu := Submodule.span_singleton_algebraMap_of_isUnit
      (A := FracIntegers L) u.isUnit
    apply FractionalIdeal.coeToSubmodule_injective
    simpa only [Units.coe_map, RingHom.coe_coe, Units.val_one,
      FractionalIdeal.coe_spanSingleton, FractionalIdeal.coe_one] using hu

/-- The equivariant complex of integral units, fraction-field units, and
principal fractional ideals. -/
def principalIdealShortComplex : ShortComplex (Rep ℤ (L ≃ₐ[F] L)) :=
  ShortComplex.mk (integerUnitInclusion F L)
    (toPrincipalFractionalIdeal F L) (by
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro u
      change (integerUnitInclusion F L ≫ toPrincipalFractionalIdeal F L) u =
        (0 : integerUnitRep F L ⟶ principalFractionalIdealRep F L) u
      rw [Rep.comp_apply]
      change Additive.ofMul
          ((toPrincipalIdeal (NumberField.RingOfIntegers L)
            (FracIntegers L)).rangeRestrict
              (Units.map (algebraMap (NumberField.RingOfIntegers L)
                (FracIntegers L)).toMonoidHom u.toMul)) = 0
      apply Additive.ext
      apply Subtype.ext
      let u' : (NumberField.RingOfIntegers L)ˣ :=
        (show Additive (NumberField.RingOfIntegers L)ˣ from u).toMul
      have h : toPrincipalIdeal (NumberField.RingOfIntegers L)
          (FracIntegers L)
          (Units.map (algebraMap (NumberField.RingOfIntegers L)
            (FracIntegers L)).toMonoidHom u') = 1 := by
        exact toPrincipalIdeal_map_integerUnit_eq_one L u'
      exact h)

set_option backward.isDefEq.respectTransparency false in
/-- The unit--principal-ideal complex is short exact. -/
theorem principalIdealShortExact :
    (principalIdealShortComplex F L).ShortExact := by
  refine
    { exact := ?_
      mono_f := (Rep.mono_iff_injective _).2 ?_
      epi_g := (Rep.epi_iff_surjective _).2 ?_ }
  · exact (forget₂ (Rep.{0} ℤ (L ≃ₐ[F] L)) (ModuleCat.{0} ℤ)).reflects_exact_of_faithful _ <|
      (ShortComplex.moduleCat_exact_iff _).2 (by
        intro x hx
        change Additive (FracIntegers L)ˣ at x
        change (toPrincipalIdeal (NumberField.RingOfIntegers L)
          (FracIntegers L)).rangeRestrict x.toMul = 1 at hx
        have hxker : x.toMul ∈
            (toPrincipalIdeal (NumberField.RingOfIntegers L)
              (FracIntegers L)).ker := by
          exact congrArg
            (fun I : principalFractionalIdealSubgroup L =>
              (I : FractionalIdealGroup L)) hx
        rw [toPrincipalIdeal_ker L] at hxker
        obtain ⟨u, hu⟩ := hxker
        exact ⟨Additive.ofMul u, by
          apply Additive.ext
          exact hu⟩)
  · change Function.Injective
      (MonoidHom.toAdditive
        (Units.map (algebraMap (NumberField.RingOfIntegers L)
          (FracIntegers L)).toMonoidHom)).toIntLinearMap
    intro x y hxy
    apply Additive.ext
    apply Units.ext
    apply IsFractionRing.injective
      (R := NumberField.RingOfIntegers L) (K := FracIntegers L)
    exact congrArg (fun z => ((z.toMul : (FracIntegers L)ˣ) : FracIntegers L)) hxy
  · change Function.Surjective
      (MonoidHom.toAdditive
        (toPrincipalIdeal (NumberField.RingOfIntegers L)
          (FracIntegers L)).rangeRestrict).toIntLinearMap
    intro I
    obtain ⟨x, hx⟩ :=
      (toPrincipalIdeal (NumberField.RingOfIntegers L)
        (FracIntegers L)).rangeRestrict_surjective I.toMul
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩

end

end Submission.ShafarevichKoch
