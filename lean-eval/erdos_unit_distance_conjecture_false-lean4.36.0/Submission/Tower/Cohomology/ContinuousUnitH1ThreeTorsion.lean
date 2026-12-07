import Submission.Tower.Cohomology.ContinuousUnitH1Class
import Submission.Tower.UnramifiedKummer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Three-torsion in continuous tower-unit `H¹`

The injective descended-class map restricts to an injective linear map from
the three-torsion in continuous tower-unit `H¹` to the three-torsion in the
base ideal class group.  This is the exact degree-one numerical input needed
after Wingberg duality and the integral-coefficient Bockstein sequence.
-/

open NumberField
open scoped NumberField

namespace Submission.Tower.TowerUnits

set_option linter.style.haveILetI false

variable (F : Type) [Field F] [NumberField F]

/-- Commutativity of the explicit quotient, stated using the quotient-group
operations used by `ContinuousUnitH1`. -/
theorem continuousUnitH1_mul_comm
    (hcubic : Module.finrank ℚ F = 3)
    (x y : ContinuousUnitH1 F hcubic) : x * y = y * x := by
  induction x using Quotient.inductionOn' with
  | _ c =>
      induction y using Quotient.inductionOn' with
      | _ d =>
          apply congrArg
            (QuotientGroup.mk' (continuousOneCoboundaries F hcubic))
          apply Subtype.ext
          ext g
          exact mul_comm _ _

/-- A commutative-group structure whose inherited group operations are
definitionally the quotient-group operations used by the cohomology model. -/
noncomputable instance continuousUnitH1ConsistentCommGroup
    (hcubic : Module.finrank ℚ F = 3) :
    CommGroup (ContinuousUnitH1 F hcubic) :=
  { QuotientGroup.Quotient.group (continuousOneCoboundaries F hcubic) with
    mul_comm := continuousUnitH1_mul_comm F hcubic }

/-- The subgroup killed by three in continuous tower-unit `H¹`. -/
noncomputable def ContinuousUnitH1ThreeTorsion
    (hcubic : Module.finrank ℚ F = 3) :
    Subgroup (ContinuousUnitH1 F hcubic) where
  carrier := {x | x ^ 3 = 1}
  one_mem' := by
    change (1 : ContinuousUnitH1 F hcubic) ^ 3 = 1
    simp
  mul_mem' := by
    intro x y hx hy
    change x ^ 3 = 1 at hx
    change y ^ 3 = 1 at hy
    change (x * y) ^ 3 = 1
    have hcomm : Commute x y := continuousUnitH1_mul_comm F hcubic x y
    rw [hcomm.mul_pow, hx, hy]
    exact (QuotientGroup.Quotient.group
      (continuousOneCoboundaries F hcubic)).one_mul 1
  inv_mem' := by
    intro x hx
    change x ^ 3 = 1 at hx
    change x⁻¹ ^ 3 = 1
    rw [inv_pow, hx, inv_one]

/-- Restriction of the descended-class injection to three-torsion. -/
noncomputable def continuousUnitH1ThreeTorsionToClassThreeTorsion
    (hcubic : Module.finrank ℚ F = 3) :
    ContinuousUnitH1ThreeTorsion F hcubic →*
      UnramifiedKummer.classNTorsion (R := 𝓞 F) 3 where
  toFun x := ⟨continuousUnitH1ToClassGroup F hcubic x.1, by
    have hx := x.2
    change (x.1 : ContinuousUnitH1 F hcubic) ^ 3 = 1 at hx
    change (continuousUnitH1ToClassGroup F hcubic x.1) ^ 3 = 1
    rw [← map_pow, hx, map_one]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (continuousUnitH1ToClassGroup F hcubic)
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (continuousUnitH1ToClassGroup F hcubic) x.1 y.1

theorem continuousUnitH1ThreeTorsionToClassThreeTorsion_injective
    (hcubic : Module.finrank ℚ F = 3) :
    Function.Injective
      (continuousUnitH1ThreeTorsionToClassThreeTorsion F hcubic) := by
  intro x y hxy
  apply Subtype.ext
  apply continuousUnitH1ToClassGroup_injective F hcubic
  exact congrArg Subtype.val hxy

/-- In particular, the three-torsion in continuous unit `H¹` is finite. -/
noncomputable instance continuousUnitH1ThreeTorsionFinite
    (hcubic : Module.finrank ℚ F = 3) :
    Finite (ContinuousUnitH1ThreeTorsion F hcubic) :=
  Finite.of_injective
    (continuousUnitH1ThreeTorsionToClassThreeTorsion F hcubic)
    (continuousUnitH1ThreeTorsionToClassThreeTorsion_injective F hcubic)

/-- Cardinal form of the injection into class-group three-torsion. -/
theorem continuousUnitH1ThreeTorsion_natCard_le_classThreeTorsion
    (hcubic : Module.finrank ℚ F = 3) :
    Nat.card (ContinuousUnitH1ThreeTorsion F hcubic) ≤
      Nat.card (UnramifiedKummer.classNTorsion (R := 𝓞 F) 3) :=
  Nat.card_le_card_of_injective
    (continuousUnitH1ThreeTorsionToClassThreeTorsion F hcubic)
    (continuousUnitH1ThreeTorsionToClassThreeTorsion_injective F hcubic)

/-- Additive form of the three-torsion subgroup. -/
noncomputable abbrev ContinuousUnitH1ThreeTorsionAdd
    (hcubic : Module.finrank ℚ F = 3) :=
  Additive (ContinuousUnitH1ThreeTorsion F hcubic)

noncomputable instance continuousUnitH1ThreeTorsionAddModule
    (hcubic : Module.finrank ℚ F = 3) :
    Module (ZMod 3) (ContinuousUnitH1ThreeTorsionAdd F hcubic) :=
  AddCommGroup.zmodModule fun x ↦ by
    apply Additive.ext
    rw [toMul_nsmul, toMul_zero]
    apply Subtype.ext
    have hx := x.toMul.property
    change (x.toMul.1 : ContinuousUnitH1 F hcubic) ^ 3 = 1 at hx
    exact hx

/-- Additive form of the restricted descended-class map. -/
noncomputable def continuousUnitH1ThreeTorsionToClassThreeTorsionAddHom
    (hcubic : Module.finrank ℚ F = 3) :
    ContinuousUnitH1ThreeTorsionAdd F hcubic →+
      UnramifiedKummer.classThreeTorsionAdd (𝓞 F) :=
  MonoidHom.toAdditive
    (continuousUnitH1ThreeTorsionToClassThreeTorsion F hcubic)

/-- The restricted map is automatically `ZMod 3`-linear. -/
noncomputable def continuousUnitH1ThreeTorsionToClassThreeTorsionLinear
    (hcubic : Module.finrank ℚ F = 3) :
    ContinuousUnitH1ThreeTorsionAdd F hcubic →ₗ[ZMod 3]
      UnramifiedKummer.classThreeTorsionAdd (𝓞 F) :=
  (continuousUnitH1ThreeTorsionToClassThreeTorsionAddHom
    F hcubic).toZModLinearMap 3

theorem continuousUnitH1ThreeTorsionToClassThreeTorsionLinear_injective
    (hcubic : Module.finrank ℚ F = 3) :
    Function.Injective
      (continuousUnitH1ThreeTorsionToClassThreeTorsionLinear F hcubic) := by
  intro x y hxy
  apply Additive.ext
  apply continuousUnitH1ThreeTorsionToClassThreeTorsion_injective F hcubic
  exact hxy

/-- Linear-dimension form of the degree-one class-group bound. -/
theorem continuousUnitH1ThreeTorsion_finrank_le_classThreeTorsion
    (hcubic : Module.finrank ℚ F = 3) :
    Module.finrank (ZMod 3)
        (ContinuousUnitH1ThreeTorsionAdd F hcubic) ≤
      Module.finrank (ZMod 3)
        (UnramifiedKummer.classThreeTorsionAdd (𝓞 F)) := by
  let _ : FiniteDimensional (ZMod 3)
      (ContinuousUnitH1ThreeTorsionAdd F hcubic) :=
    FiniteDimensional.of_injective
      (continuousUnitH1ThreeTorsionToClassThreeTorsionLinear F hcubic)
      (continuousUnitH1ThreeTorsionToClassThreeTorsionLinear_injective
        F hcubic)
  exact LinearMap.finrank_le_finrank_of_injective
    (continuousUnitH1ThreeTorsionToClassThreeTorsionLinear_injective
      F hcubic)

end Submission.Tower.TowerUnits
