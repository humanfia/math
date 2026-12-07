import Submission.Tower.Cohomology.RationalCoefficientSequence
import Submission.Tower.Cohomology.LocallyConstantHOne
import Submission.Tower.Cohomology.WingbergEndpointControl

/-!
# Wingberg endpoints in `ℚ/ℤ` coordinates

The checked rational dimension shifts are transported through quotient by
three, three-torsion, and linear duality.  This leaves endpoint hypotheses
stated directly in the traditional `ℚ/ℤ` cohomology coordinates while
producing the exact integral endpoint maps used by the numerical reduction.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace Submission.Tower.RationalEndpointCoordinates

open NumberField
open scoped NumberField
open RationalCoefficientSequence
open LocallyConstantCochains
open LocallyConstantHOne
open IntegralCoefficientSequence
open WingbergNumericalBridge

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- An additive map induces a `ZMod 3`-linear map after quotienting source
and target by threefold multiples. -/
noncomputable def modThreeMap (f : A →+ B) :
    ModN A 3 →ₗ[ZMod 3] ModN B 3 :=
  (ModN.liftEquiv').symm
    ⟨(ModN.mkQ 3).comp f, fun a => by
      exact ZModModule.char_nsmul_eq_zero 3 _⟩

@[simp]
theorem modThreeMap_mkQ (f : A →+ B) (a : A) :
    modThreeMap f (ModN.mkQ 3 a) = ModN.mkQ 3 (f a) := rfl

theorem modThreeMap_symm_apply_apply (e : A ≃+ B) (x : ModN A 3) :
    modThreeMap e.symm.toAddMonoidHom
      (modThreeMap e.toAddMonoidHom x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
      change ModN.mkQ 3 (e.symm (e a)) = ModN.mkQ 3 a
      rw [e.symm_apply_apply]

theorem modThreeMap_apply_symm_apply (e : A ≃+ B) (x : ModN B 3) :
    modThreeMap e.toAddMonoidHom
      (modThreeMap e.symm.toAddMonoidHom x) = x := by
  induction x using QuotientAddGroup.induction_on with
  | _ b =>
      change ModN.mkQ 3 (e (e.symm b)) = ModN.mkQ 3 b
      rw [e.apply_symm_apply]

/-- An additive equivalence induces a linear equivalence modulo three. -/
noncomputable def modThreeLinearEquiv (e : A ≃+ B) :
    ModN A 3 ≃ₗ[ZMod 3] ModN B 3 :=
  LinearEquiv.ofBijective (modThreeMap e.toAddMonoidHom)
    ⟨by
      intro x y h
      have h' := congrArg (modThreeMap e.symm.toAddMonoidHom) h
      calc
        x = modThreeMap e.symm.toAddMonoidHom
            (modThreeMap e.toAddMonoidHom x) :=
          (modThreeMap_symm_apply_apply e x).symm
        _ = modThreeMap e.symm.toAddMonoidHom
            (modThreeMap e.toAddMonoidHom y) := h'
        _ = y := modThreeMap_symm_apply_apply e y,
     by
      intro y
      exact ⟨modThreeMap e.symm.toAddMonoidHom y,
        modThreeMap_apply_symm_apply e y⟩⟩

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Continuous cohomology with discrete `ℚ/ℤ` coefficients in the explicit
locally constant model. -/
noncomputable abbrev RatModIntCohomology (n : ℕ) : ModuleCat ℤ :=
  (complex G RatModInt).homology n

/-- The three-torsion subgroup of `H^n(G,ℚ/ℤ)`. -/
noncomputable def ratModIntCohomologyThreeTorsion (n : ℕ) :
    AddSubgroup (RatModIntCohomology G n) where
  carrier := {x | 3 • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change 3 • (x + y) = 0
    rw [nsmul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simpa using congrArg Neg.neg hx

noncomputable abbrev RatModIntCohomologyThreeTorsion (n : ℕ) :=
  ratModIntCohomologyThreeTorsion G n

noncomputable instance ratModIntCohomologyThreeTorsionZModModule (n : ℕ) :
    Module (ZMod 3) (RatModIntCohomologyThreeTorsion G n) :=
  AddCommGroup.zmodModule fun x => by
    apply Subtype.ext
    exact x.property

/-- The first dimension shift transported through quotient by three. -/
noncomputable def dimensionShiftOneModThree :
    ModN (RatModIntCohomology G 1) 3 ≃ₗ[ZMod 3]
      IntegralCohomologyModThree G 2 :=
  modThreeLinearEquiv
    (RationalCoefficientSequence.dimensionShiftOne G).toLinearEquiv.toAddEquiv

/-- The second dimension shift restricted to three-torsion. -/
noncomputable def dimensionShiftTwoThreeTorsionAddEquiv :
    RatModIntCohomologyThreeTorsion G 2 ≃+
      IntegralCohomologyThreeTorsion G 3 := by
  let e :=
    (RationalCoefficientSequence.dimensionShiftTwo G).toLinearEquiv.toAddEquiv
  exact
    { toFun := fun x => ⟨e x, by
          change 3 • e x = 0
          calc
            3 • e x = e (3 • (x : RatModIntCohomology G 2)) :=
              (map_nsmul e.toAddMonoidHom 3
                (x : RatModIntCohomology G 2)).symm
            _ = e 0 := by rw [x.property]
            _ = 0 := map_zero e⟩
      invFun := fun y => ⟨e.symm y, by
          change 3 • e.symm y = 0
          calc
            3 • e.symm y = e.symm (3 • (y : IntegralCohomology G 3)) :=
              (map_nsmul e.symm.toAddMonoidHom 3
                (y : IntegralCohomology G 3)).symm
            _ = e.symm 0 := by rw [y.property]
            _ = 0 := map_zero e.symm⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact e.symm_apply_apply x
      right_inv := fun y => by
        apply Subtype.ext
        exact e.apply_symm_apply y
      map_add' := fun x y => by
        apply Subtype.ext
        exact e.map_add x y }

/-- The second dimension shift on three-torsion as a `ZMod 3`-linear
equivalence. -/
noncomputable def dimensionShiftTwoThreeTorsion :
    RatModIntCohomologyThreeTorsion G 2 ≃ₗ[ZMod 3]
      IntegralCohomologyThreeTorsion G 3 :=
  LinearEquiv.ofBijective
    ((dimensionShiftTwoThreeTorsionAddEquiv G).toAddMonoidHom.toZModLinearMap 3)
    (dimensionShiftTwoThreeTorsionAddEquiv G).bijective

/-- Dual orientation needed to turn an integral degree-two endpoint map into
one whose source is `H¹(G,ℚ/ℤ)/3`. -/
noncomputable def dualDimensionShiftOneModThree :
    Module.Dual (ZMod 3) (IntegralCohomologyModThree G 2) ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3) (ModN (RatModIntCohomology G 1) 3) :=
  (dimensionShiftOneModThree G).dualMap

/-- Dual orientation needed to turn an integral degree-three endpoint map
into one whose source is `H²(G,ℚ/ℤ)[3]`. -/
noncomputable def dualDimensionShiftTwoThreeTorsion :
    Module.Dual (ZMod 3) (IntegralCohomologyThreeTorsion G 3) ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3) (RatModIntCohomologyThreeTorsion G 2) :=
  (dimensionShiftTwoThreeTorsion G).dualMap

/-- The degree-one `ℚ/ℤ` cohomology object as concrete locally constant
additive characters. -/
noncomputable abbrev RatModIntCharacter :=
  Character G RatModInt

/-- The checked identification of first `ℚ/ℤ` cohomology with locally
constant characters, transported modulo three. -/
noncomputable def ratModIntHOneCharacterModThree :
    ModN (RatModIntCohomology G 1) 3 ≃ₗ[ZMod 3]
      ModN (RatModIntCharacter G) 3 :=
  modThreeLinearEquiv
    (hOneLinearEquivCharacter G RatModInt).toAddEquiv

/-- Dual orientation from the abstract first cohomology quotient to the
concrete locally constant-character quotient. -/
noncomputable def dualRatModIntHOneCharacterModThree :
    Module.Dual (ZMod 3) (ModN (RatModIntCohomology G 1) 3) ≃ₗ[ZMod 3]
      Module.Dual (ZMod 3) (ModN (RatModIntCharacter G) 3) :=
  (ratModIntHOneCharacterModThree G).dualMap.symm

variable (F : Type) [Field F] [NumberField F]

/-- The weakest arithmetic endpoints after all coefficient dimension shifting
has been performed. -/
structure RatModIntEndpointControl
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwoToUniversalNorm :
    Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeTwo_injective : Function.Injective degreeTwoToUniversalNorm
  degreeOneToClass :
    Module.Dual (ZMod 3)
        (ModN
          (RatModIntCohomology (MaxUnramifiedProPGaloisGroup F 3) 1) 3) →ₗ[ZMod 3]
      UnramifiedKummer.classThreeTorsionAdd (𝓞 F)
  degreeOne_injective : Function.Injective degreeOneToClass

namespace RatModIntEndpointControl

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Transport the `ℚ/ℤ` endpoint maps to the exact integral endpoint types
used by `WingbergEndpointControl`. -/
noncomputable def toWingbergEndpointControl
    (D : RatModIntEndpointControl F hcubic) :
    WingbergEndpointControl F hcubic where
  degreeZeroToUniversalNorm :=
    D.degreeTwoToUniversalNorm.comp
      (dualDimensionShiftTwoThreeTorsion
        (MaxUnramifiedProPGaloisGroup F 3)).toLinearMap
  degreeZero_injective :=
    D.degreeTwo_injective.comp
      (dualDimensionShiftTwoThreeTorsion
        (MaxUnramifiedProPGaloisGroup F 3)).injective
  degreeOneToClass :=
    D.degreeOneToClass.comp
      (dualDimensionShiftOneModThree
        (MaxUnramifiedProPGaloisGroup F 3)).toLinearMap
  degreeOne_injective :=
    D.degreeOne_injective.comp
      (dualDimensionShiftOneModThree
        (MaxUnramifiedProPGaloisGroup F 3)).injective

end RatModIntEndpointControl

/-- The weakest endpoint formulation with degree one written as actual
locally constant `ℚ/ℤ`-valued characters.  The remaining quotient by three
records characters modulo those admitting a threefold lift. -/
structure RatModIntCharacterEndpointControl
    [NumberField.IsTotallyReal F]
    (hcubic : Module.finrank ℚ F = 3) where
  degreeTwoToUniversalNorm :
    Module.Dual (ZMod 3)
        (RatModIntCohomologyThreeTorsion
          (MaxUnramifiedProPGaloisGroup F 3) 2) →ₗ[ZMod 3]
      UniversalNormQuotientAdd F
  degreeTwo_injective : Function.Injective degreeTwoToUniversalNorm
  degreeOneCharacterToClass :
    Module.Dual (ZMod 3)
        (ModN
          (RatModIntCharacter (MaxUnramifiedProPGaloisGroup F 3)) 3) →ₗ[ZMod 3]
      UnramifiedKummer.classThreeTorsionAdd (𝓞 F)
  degreeOne_injective : Function.Injective degreeOneCharacterToClass

namespace RatModIntCharacterEndpointControl

variable [NumberField.IsTotallyReal F]
variable {hcubic : Module.finrank ℚ F = 3}

/-- Replace the concrete degree-one character coordinates by the categorical
first-cohomology coordinates. -/
noncomputable def toRatModIntEndpointControl
    (D : RatModIntCharacterEndpointControl F hcubic) :
    RatModIntEndpointControl F hcubic where
  degreeTwoToUniversalNorm := D.degreeTwoToUniversalNorm
  degreeTwo_injective := D.degreeTwo_injective
  degreeOneToClass :=
    D.degreeOneCharacterToClass.comp
      (dualRatModIntHOneCharacterModThree
        (MaxUnramifiedProPGaloisGroup F 3)).toLinearMap
  degreeOne_injective :=
    D.degreeOne_injective.comp
      (dualRatModIntHOneCharacterModThree
        (MaxUnramifiedProPGaloisGroup F 3)).injective

end RatModIntCharacterEndpointControl

/-- Cubic specialization of the weakest endpoints in `ℚ/ℤ` coordinates. -/
def CubicRatModIntEndpointControl : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntEndpointControl F hcubic)

/-- Cubic specialization with the degree-one endpoint stated on concrete
locally constant characters. -/
def CubicRatModIntCharacterEndpointControl : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
    ∀ hcubic : Module.finrank ℚ F = 3,
      Nonempty (RatModIntCharacterEndpointControl F hcubic)

theorem cubicRatModIntEndpointControl_of_character
    (h : CubicRatModIntCharacterEndpointControl) :
    CubicRatModIntEndpointControl := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toRatModIntEndpointControl⟩

theorem cubicWingbergEndpointControl_of_ratModInt
    (h : CubicRatModIntEndpointControl) : CubicWingbergEndpointControl := by
  intro F _ _ _ hcubic
  obtain ⟨D⟩ := h F hcubic
  exact ⟨D.toWingbergEndpointControl⟩

theorem cubicWingbergEndpointControl_of_ratModIntCharacter
    (h : CubicRatModIntCharacterEndpointControl) :
    CubicWingbergEndpointControl :=
  cubicWingbergEndpointControl_of_ratModInt
    (cubicRatModIntEndpointControl_of_character h)

end Submission.Tower.RationalEndpointCoordinates
