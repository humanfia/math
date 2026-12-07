import Submission.BrauerWittProjectiveModule
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Character

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

open scoped BigOperators

noncomputable def brauerWittFractionFieldComplexEmbedding :
    BrauerWittFractionField →+* ℂ :=
  brauerWittAlgebraicClosureEquivComplex.toRingHom.comp
    (algebraMap BrauerWittFractionField BrauerWittAlgebraicClosure)

@[simp]
theorem brauerWittFractionFieldComplexEmbedding_algebraMap
    (x : BrauerWittRing) :
    brauerWittFractionFieldComplexEmbedding
        (algebraMap BrauerWittRing BrauerWittFractionField x) =
      brauerWittComplexEmbedding x :=
  rfl

private theorem monoidAlgebra_trace_mulRight_mulLeft
    {R G : Type} [CommRing R] [Group G] [Fintype G]
    (g : G) (e : MonoidAlgebra R G) :
    LinearMap.trace R (MonoidAlgebra R G)
      ((LinearMap.mulRight R e).comp
        (LinearMap.mulLeft R (MonoidAlgebra.of R G g))) =
      ∑ h : G, e.coeff (h⁻¹ * g⁻¹ * h) := by
  classical
  let basis : Module.Basis G R (MonoidAlgebra R G) :=
    Finsupp.basisSingleOne.map (MonoidAlgebra.coeffLinearEquiv R).symm
  rw [LinearMap.trace_eq_matrix_trace R basis]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro h _
  rw [LinearMap.toMatrix_apply]
  change ((MonoidAlgebra.of R G g * MonoidAlgebra.single h 1) * e).coeff h = _
  change ((MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1) * e).coeff h = _
  rw [MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.coeff_mul_apply_left]
  simp

theorem brauerIrrepWittProjectiveRepresentation_trace
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) (g : G) :
    LinearMap.trace BrauerWittRing (brauerIrrepWittProjectiveIdeal φ)
      (brauerIrrepWittProjectiveRepresentation φ g) =
      ∑ h : G, (brauerIrrepWittProjectiveIdempotent φ).coeff
        (h⁻¹ * g⁻¹ * h) := by
  let inclusion : brauerIrrepWittProjectiveIdeal φ →ₗ[BrauerWittRing]
      MonoidAlgebra BrauerWittRing G :=
    (brauerIrrepWittProjectiveIdeal φ).subtype.restrictScalars BrauerWittRing
  let leftG : MonoidAlgebra BrauerWittRing G →ₗ[BrauerWittRing]
      MonoidAlgebra BrauerWittRing G :=
    LinearMap.mulLeft BrauerWittRing (MonoidAlgebra.of BrauerWittRing G g)
  let projection : MonoidAlgebra BrauerWittRing G →ₗ[BrauerWittRing]
      brauerIrrepWittProjectiveIdeal φ :=
    (brauerIrrepWittProjectiveProjection φ).restrictScalars BrauerWittRing
  have hleft : (projection.comp leftG).comp inclusion =
      brauerIrrepWittProjectiveRepresentation φ g := by
    apply LinearMap.ext
    intro x
    exact brauerIrrepWittProjectiveProjection_subtype φ
      (brauerIrrepWittProjectiveRepresentation φ g x)
  have hambient : inclusion.comp (projection.comp leftG) =
      (LinearMap.mulRight BrauerWittRing
        (brauerIrrepWittProjectiveIdempotent φ)).comp leftG := by
    rfl
  rw [← hleft, LinearMap.trace_comp_comm', hambient]
  exact monoidAlgebra_trace_mulRight_mulLeft g
    (brauerIrrepWittProjectiveIdempotent φ)

theorem brauerIrrepCharacteristicZeroProjectiveFDRep_character
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) (g : G) :
    (brauerIrrepCharacteristicZeroProjectiveFDRep φ).character g =
      ∑ h : G, algebraMap BrauerWittRing BrauerWittFractionField
        ((brauerIrrepWittProjectiveIdempotent φ).coeff
          (h⁻¹ * g⁻¹ * h)) := by
  rw [FDRep.character, brauerIrrepCharacteristicZeroProjectiveFDRep_rho]
  change LinearMap.trace BrauerWittFractionField _
      ((brauerIrrepWittProjectiveRepresentation φ g).baseChange
        BrauerWittFractionField) = _
  rw [LinearMap.trace_baseChange,
    brauerIrrepWittProjectiveRepresentation_trace, map_sum]

noncomputable def brauerIrrepProjectiveCharacter
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) : G → ℂ :=
  fun g ↦ brauerWittFractionFieldComplexEmbedding
    ((brauerIrrepCharacteristicZeroProjectiveFDRep φ).character g)

theorem brauerIrrepProjectiveCharacter_apply
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) (g : G) :
    brauerIrrepProjectiveCharacter φ g =
      ∑ h : G, brauerWittComplexEmbedding
        ((brauerIrrepWittProjectiveIdempotent φ).coeff
          (h⁻¹ * g⁻¹ * h)) := by
  rw [brauerIrrepProjectiveCharacter,
    brauerIrrepCharacteristicZeroProjectiveFDRep_character, map_sum]
  apply Finset.sum_congr rfl
  intro h _
  exact brauerWittFractionFieldComplexEmbedding_algebraMap _

theorem brauerIrrepProjectiveCharacter_mul_comm
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) (g h : G) :
    brauerIrrepProjectiveCharacter φ (h * g) =
      brauerIrrepProjectiveCharacter φ (g * h) := by
  exact congrArg brauerWittFractionFieldComplexEmbedding
    ((brauerIrrepCharacteristicZeroProjectiveFDRep φ).char_mul_comm g h)

end

end Submission
