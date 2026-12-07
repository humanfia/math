import Submission.Tower.CyclotomicFiniteInflation
import Submission.Tower.Cohomology.UnramifiedInvariantKummerDivisor

/-!
# The cyclotomic Hilbert--90 radicand has a descended divisor

This module connects the finite cocycle/Kummer construction to the generic
unramified divisor-descent theorem.  It is the exact divisor statement for
the Hilbert--90 generator used after the cubic extension is base-changed to
the field containing the cube roots of unity.
-/

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical NumberField nonZeroDivisors

set_option linter.style.haveILetI false

/-- In the cyclotomic tensor extension, the Hilbert--90 generator attached
to a `ZMod 3` two-cocycle has principal divisor equal to an extended base
divisor times a cube. -/
theorem cyclotomicThree_powerPrimitive_divisor_descent
    (F L : Type)
    [Field F] [CharZero F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (hcubic : Module.finrank ℚ F = 3)
    (hP : IsPGroup 3 (L ≃ₐ[F] L))
    (hunram : IsEverywhereUnramified F L)
    (c : (L ≃ₐ[F] L) × (L ≃ₐ[F] L) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    letI : Field ((CyclotomicField 3 F) ⊗[F] L) :=
      (cyclotomicThree_tensor_isField_of_cubic_pGroup
        F L hcubic hP).toField
    let K := CyclotomicField 3 F
    let E := K ⊗[F] L
    letI : NumberField E := NumberField.of_module_finite K E
    letI : IsGalois K E :=
      (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
    let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
    let zeta := IsCyclotomicExtension.zeta 3 F K
    let hzeta := IsCyclotomicExtension.zeta_spec 3 F K
    letI :=
      LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
    let hb := cyclotomicThree_zmodFieldPrimitive_spec
      F L hcubic hP hunram c hc
    let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
      fun gh ↦ Cohomology.zmodToFieldUnits K E 3 zeta hzeta (cE gh)
    let hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
      fun g h ↦ Cohomology.zmodToFieldUnits_pow
        K E 3 zeta hzeta (cE (g, h))
    let a := Cohomology.powerPrimitiveHilbert90Generator
      K E 3 hb hcUnit
    FractionalIdeal.extendedHom E (𝓞 E)
          (Cohomology.unramifiedKummerBaseIdeal K E a) *
        Cohomology.unramifiedKummerResidualIdeal K E a ^ 3 =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E) := by
  let K := CyclotomicField 3 F
  let E := K ⊗[F] L
  letI : Field E :=
    (cyclotomicThree_tensor_isField_of_cubic_pGroup
      F L hcubic hP).toField
  letI : NumberField E := NumberField.of_module_finite K E
  letI : IsGalois K E :=
    (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let zeta := IsCyclotomicExtension.zeta 3 F K
  have hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  letI :=
    LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E
  have hb := cyclotomicThree_zmodFieldPrimitive_spec
    F L hcubic hP hunram c hc
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh ↦ Cohomology.zmodToFieldUnits K E 3 zeta hzeta (cE gh)
  have hcUnit : ∀ g h, cUnit (g, h) ^ 3 = 1 :=
    fun g h ↦ Cohomology.zmodToFieldUnits_pow
      K E 3 zeta hzeta (cE (g, h))
  let a := Cohomology.powerPrimitiveHilbert90Generator
    K E 3 hb hcUnit
  have hEunram : IsEverywhereUnramified K E :=
    cyclotomicThree_tensor_isEverywhereUnramified
      F L hcubic hP hunram
  apply Cohomology.unramifiedKummer_extendedBase_mul_residual_cube
    K E hEunram a
  intro sigma
  refine ⟨cyclotomicThree_zmodFieldPrimitive
    F L hcubic hP hunram c hc sigma, ?_⟩
  simpa [a, LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction_smul]
    using Cohomology.powerPrimitiveHilbert90Generator_spec
      K E 3 hb hcUnit sigma

end Submission.Tower
