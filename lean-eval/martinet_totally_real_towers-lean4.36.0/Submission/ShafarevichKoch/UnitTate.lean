import Submission.ShafarevichKoch.UnitBound
import Mathlib.RepresentationTheory.Invariants

/-!
# Galois invariants and the integral-unit norm

This file equips the top field's algebraic-integer units with their natural
Galois action.  It then identifies the fixed units with the base-field units
and proves that the representation-theoretic norm is the restriction of the
number-field norm used by `unitNorm`.
-/

namespace Submission.ShafarevichKoch

open NumberField

noncomputable section

set_option linter.unusedSectionVars false

variable (F L : Type)
  [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]

/-- The automorphism of algebraic-integer units induced by a relative Galois
automorphism. -/
def integerUnitsEquiv (σ : L ≃ₐ[F] L) : FieldUnits L ≃* FieldUnits L :=
  Units.mapEquiv
    (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).toMulEquiv

private theorem integerUnitsEquiv_one (u : FieldUnits L) :
    integerUnitsEquiv F L (1 : L ≃ₐ[F] L) u = u := by
  apply Units.ext
  rfl

private theorem integerUnitsEquiv_mul (σ τ : L ≃ₐ[F] L)
    (u : FieldUnits L) :
    integerUnitsEquiv F L (σ * τ) u =
      integerUnitsEquiv F L σ (integerUnitsEquiv F L τ u) := by
  apply Units.ext
  rfl

/-- The natural multiplicative Galois action on algebraic-integer units. -/
@[reducible]
def integerUnitsAction :
    MulDistribMulAction (L ≃ₐ[F] L) (FieldUnits L) where
  smul σ u := integerUnitsEquiv F L σ u
  one_smul := integerUnitsEquiv_one F L
  mul_smul := integerUnitsEquiv_mul F L
  smul_one σ := map_one (integerUnitsEquiv F L σ)
  smul_mul σ u v := map_mul (integerUnitsEquiv F L σ) u v

/-- The integral representation carried by the algebraic-integer unit group. -/
@[reducible]
def integerUnitRep : Rep ℤ (L ≃ₐ[F] L) := by
  letI : MulDistribMulAction (L ≃ₐ[F] L) (FieldUnits L) :=
    integerUnitsAction F L
  exact Rep.ofMulDistribMulAction (L ≃ₐ[F] L) (FieldUnits L)

@[simp]
theorem integerUnitRep_rho_apply (σ : L ≃ₐ[F] L)
    (u : Additive (FieldUnits L)) :
    (integerUnitRep F L).ρ σ u =
      Additive.ofMul (integerUnitsEquiv F L σ u.toMul) := by
  rfl

/-- Extension of a base-field algebraic-integer unit to the top field. -/
def baseUnitMap : FieldUnits F →* FieldUnits L :=
  Units.map (algebraMap (NumberField.RingOfIntegers F)
    (NumberField.RingOfIntegers L))

theorem baseUnitMap_injective : Function.Injective (baseUnitMap F L) := by
  intro u v huv
  apply Units.ext
  apply NumberField.RingOfIntegers.ext
  apply (algebraMap F L).injective
  exact congrArg (fun z => (((z : FieldUnits L) : 𝓞 L) : L)) huv

/-- An algebraic integer of the top field is fixed by every relative Galois
automorphism exactly when it comes from the base ring of integers. -/
theorem ringOfIntegers_fixed_iff [IsGalois F L]
    (x : NumberField.RingOfIntegers L) :
    (∀ σ : L ≃ₐ[F] L,
      NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x = x) ↔
      ∃ y : NumberField.RingOfIntegers F,
        algebraMap (NumberField.RingOfIntegers F)
          (NumberField.RingOfIntegers L) y = x := by
  constructor
  · intro hx
    have hfield : ∀ σ : L ≃ₐ[F] L, σ (x : L) = (x : L) := by
      intro σ
      exact congrArg Subtype.val (hx σ)
    obtain ⟨y, hy⟩ :=
      (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (E := L) (x : L)).2 hfield
    have hyint : IsIntegral ℤ y := by
      rw [← isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := L)]
      rw [hy]
      exact x.isIntegral_coe
    refine ⟨⟨y, hyint⟩, ?_⟩
    apply NumberField.RingOfIntegers.ext
    exact hy
  · rintro ⟨y, rfl⟩ σ
    apply NumberField.RingOfIntegers.ext
    change σ (algebraMap F L (y : F)) = algebraMap F L (y : F)
    exact σ.commutes (y : F)

/-- A top-field algebraic-integer unit is Galois-fixed exactly when it is the
extension of a base-field unit. -/
theorem integerUnits_fixed_iff [IsGalois F L] (u : FieldUnits L) :
    (∀ σ : L ≃ₐ[F] L, integerUnitsEquiv F L σ u = u) ↔
      ∃ v : FieldUnits F, baseUnitMap F L v = u := by
  have hfixed : (∀ σ : L ≃ₐ[F] L, integerUnitsEquiv F L σ u = u) ↔
      ∀ σ : L ≃ₐ[F] L,
        NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv (u : 𝓞 L) = u := by
    constructor
    · intro h σ
      exact congrArg Units.val (h σ)
    · intro h σ
      exact Units.ext (h σ)
  rw [hfixed]
  rw [ringOfIntegers_fixed_iff F L]
  constructor
  · rintro ⟨y, hy⟩
    have hyunit : IsUnit y := by
      apply IsUnit.of_map (algebraMap (𝓞 F) (𝓞 L))
      rw [hy]
      exact u.isUnit
    exact ⟨hyunit.unit, Units.ext hy⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, congrArg Units.val hv⟩

/-- Base units embedded in the invariant submodule of top-field units. -/
def baseUnitToInvariant [IsGalois F L] :
    Additive (FieldUnits F) →+ (integerUnitRep F L).ρ.invariants where
  toFun u := ⟨Additive.ofMul (baseUnitMap F L u.toMul), by
    change ∀ σ : L ≃ₐ[F] L,
      (integerUnitRep F L).ρ σ
        (Additive.ofMul (baseUnitMap F L u.toMul)) =
          Additive.ofMul (baseUnitMap F L u.toMul)
    intro σ
    change Additive.ofMul
      (integerUnitsEquiv F L σ (baseUnitMap F L u.toMul)) =
        Additive.ofMul (baseUnitMap F L u.toMul)
    apply Additive.ext
    exact (integerUnits_fixed_iff F L (baseUnitMap F L u.toMul)).2
      ⟨u.toMul, rfl⟩ σ⟩
  map_zero' := by
    apply Subtype.ext
    apply Additive.ext
    exact map_one (baseUnitMap F L)
  map_add' x y := by
    apply Subtype.ext
    apply Additive.ext
    exact map_mul (baseUnitMap F L) x.toMul y.toMul

theorem baseUnitToInvariant_bijective [IsGalois F L] :
    Function.Bijective (baseUnitToInvariant F L) := by
  constructor
  · intro x y hxy
    apply Additive.ext
    apply Units.ext
    apply NumberField.RingOfIntegers.ext
    apply (algebraMap F L).injective
    exact congrArg (fun z => (((z.1.toMul : FieldUnits L) : 𝓞 L) : L)) hxy
  · intro x
    have hx : ∀ σ : L ≃ₐ[F] L,
        integerUnitsEquiv F L σ x.1.toMul = x.1.toMul := by
      intro σ
      have h := x.2 σ
      change Additive.ofMul (integerUnitsEquiv F L σ x.1.toMul) = x.1 at h
      exact congrArg Additive.toMul h
    obtain ⟨v, hv⟩ := (integerUnits_fixed_iff F L x.1.toMul).1 hx
    refine ⟨Additive.ofMul v, ?_⟩
    apply Subtype.ext
    exact congrArg Additive.ofMul hv

/-- Fixed algebraic-integer units of `L/F` are additively equivalent to the
base-field units. -/
def baseUnitInvariantAddEquiv [IsGalois F L] :
    Additive (FieldUnits F) ≃+ (integerUnitRep F L).ρ.invariants :=
  AddEquiv.ofBijective (baseUnitToInvariant F L)
    (baseUnitToInvariant_bijective F L)

set_option backward.isDefEq.respectTransparency false in
/-- The representation norm on top-field algebraic-integer units is exactly
the number-field unit norm, followed by extension back to `L`. -/
theorem integerUnitRep_norm_eq_unitNorm [IsGalois F L]
    (u : Additive (FieldUnits L)) :
    Additive.toMul ((integerUnitRep F L).ρ.norm u) =
      baseUnitMap F L (unitNorm F L u.toMul) := by
  let _ : MulDistribMulAction (L ≃ₐ[F] L) (FieldUnits L) :=
    integerUnitsAction F L
  change Additive.toMul
      ((Representation.ofMulDistribMulAction
        (L ≃ₐ[F] L) (FieldUnits L)).norm u) = _
  rw [Representation.norm_ofMulDistribMulAction_eq]
  change (∏ σ : L ≃ₐ[F] L, integerUnitsEquiv F L σ u.toMul) = _
  apply Units.ext
  apply NumberField.RingOfIntegers.ext
  simp [integerUnitsEquiv, baseUnitMap, unitNorm]
  rw [NumberField.RingOfIntegers.coe_algebraMap_norm]
  rw [Algebra.norm_eq_prod_automorphisms]

end


end Submission.ShafarevichKoch
