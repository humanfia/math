import Submission.Tower.CyclotomicQuadraticInvolution
import Submission.Tower.Cohomology.QuadraticAntiInvariantKummerAdjustment
import Submission.Tower.CyclotomicFiniteInflation

/-!
# Anti-invariant Kummer generators after cyclotomic base change

The abstract quadratic adjustment is instantiated with the involution on
`CyclotomicField 3 F ⊗[F] L`.  Thus a `ZMod 3` two-cocycle primitive gives a
radicand and power cochain that are literally inverted by the quadratic
involution, while retaining the original multiplicative two-coboundary.
-/

namespace Submission.Tower

open NumberField
open scoped TensorProduct Classical

set_option linter.style.haveILetI false
set_option maxHeartbeats 600000

section

variable (F L : Type)
  [Field F] [CharZero F] [NumberField F]
  [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]
  (hcubic : Module.finrank ℚ F = 3)
  (hP : IsPGroup 3 (L ≃ₐ[F] L))

local notation "K" => CyclotomicField 3 F

private def CyclotomicTensorType :=
  (fun (_ : hcubic = hcubic) (_ : hP = hP) => K ⊗[F] L) rfl rfl

local notation "E" => CyclotomicTensorType F L hcubic hP

noncomputable local instance cyclotomicTensorField : Field E :=
  (cyclotomicThree_tensor_isField_of_cubic_pGroup
    F L hcubic hP).toField

noncomputable local instance cyclotomicTensorAlgebra : Algebra K E :=
  Algebra.TensorProduct.leftAlgebra

noncomputable local instance cyclotomicTensorModule : Module K E :=
  Algebra.toModule

noncomputable local instance cyclotomicTensorFiniteDimensional :
    @FiniteDimensional K E _ _
      (cyclotomicTensorModule F L hcubic hP) := by
  change @FiniteDimensional K (K ⊗[F] L) _ _
    (cyclotomicTensorModule F L hcubic hP)
  exact Module.Finite.base_change F K L

noncomputable local instance cyclotomicTensorIsGalois : IsGalois K E :=
  (cyclotomicThree_tensor_isGalois_pGroup F L hcubic hP).1

noncomputable local instance cyclotomicTensorUnitAction :
    MulDistribMulAction Gal(E/K) Eˣ :=
  LocalClassFieldTheory.galoisGroupFieldUnitsMulDistribMulAction K E

/-- Concrete cyclotomic specialization of the quadratic anti-invariant
Hilbert--90 adjustment. -/
theorem cyclotomicThree_exists_antiInvariant_powerGenerator
    (c : Gal(E/K) × Gal(E/K) → ZMod 3)
    (b : Gal(E/K) → Eˣ)
    (hb : ∀ g h, g • b h / b (g * h) * b g =
      Cohomology.zmodToFieldUnits K E 3
        (IsCyclotomicExtension.zeta 3 F K)
        (IsCyclotomicExtension.zeta_spec 3 F K) (c (g, h))) :
    ∃ (a : Eˣ) (b0 : Gal(E/K) → Eˣ),
      cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹ ∧
      (∀ g, cyclotomicThreeTensorUnitConjugation F L hcubic hP (b0 g) =
        (b0 g)⁻¹) ∧
      (∀ g h, g • b0 h / b0 (g * h) * b0 g =
        Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (c (g, h))) ∧
      ∀ g, g • a / a = b0 g ^ 3 := by
  let zeta : K := IsCyclotomicExtension.zeta 3 F K
  let hzeta : IsPrimitiveRoot zeta 3 :=
    IsCyclotomicExtension.zeta_spec 3 F K
  let cUnit : Gal(E/K) × Gal(E/K) → Eˣ :=
    fun gh => Cohomology.zmodToFieldUnits K E 3 zeta hzeta (c gh)
  exact Cohomology.exists_antiInvariant_powerGenerator K E
    (cyclotomicThreeTensorUnitConjugation F L hcubic hP)
    (cyclotomicThreeTensorUnitConjugation_involutive F L hcubic hP)
    (cyclotomicThreeTensorUnitConjugation_commutes_galois
      F L hcubic hP)
    (c := cUnit) (b := b) hb
    (fun g h => cyclotomicThreeTensorUnitConjugation_zmodToFieldUnits
      F L hcubic hP (c (g, h)))
    (fun g h => Cohomology.zmodToFieldUnits_pow
      K E 3 zeta hzeta (c (g, h)))

/-- The anti-invariant generator attached to an actual finite-stage
`ZMod 3` cocycle on an everywhere-unramified three-extension. -/
theorem cyclotomicThree_cocycle_exists_antiInvariant_powerGenerator
    (hunram : IsEverywhereUnramified F L)
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hc : ∀ g h j,
      c (g * h, j) + c (g, h) = c (h, j) + c (g, h * j)) :
    let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
    ∃ (a : Eˣ) (b0 : Gal(E/K) → Eˣ),
      cyclotomicThreeTensorUnitConjugation F L hcubic hP a = a⁻¹ ∧
      (∀ g, cyclotomicThreeTensorUnitConjugation F L hcubic hP (b0 g) =
        (b0 g)⁻¹) ∧
      (∀ g h, g • b0 h / b0 (g * h) * b0 g =
        Cohomology.zmodToFieldUnits K E 3
          (IsCyclotomicExtension.zeta 3 F K)
          (IsCyclotomicExtension.zeta_spec 3 F K) (cE (g, h))) ∧
      ∀ g, g • a / a = b0 g ^ 3 := by
  dsimp only
  let cE := cyclotomicThree_transportZModTwo F L hcubic hP c
  let b := cyclotomicThree_zmodFieldPrimitive
    F L hcubic hP hunram c hc
  apply cyclotomicThree_exists_antiInvariant_powerGenerator
    F L hcubic hP cE b
  exact cyclotomicThree_zmodFieldPrimitive_spec
    F L hcubic hP hunram c hc

end

end Submission.Tower
