import Submission.BrauerWittProjectiveIdempotent
import Submission.ComplexWittEmbedding
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RepresentationTheory.FDRep

namespace Submission

noncomputable section

attribute [local instance] Fintype.ofFinite

noncomputable def brauerIrrepWittProjectiveIdeal
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Ideal (MonoidAlgebra BrauerWittRing G) :=
  Ideal.span {brauerIrrepWittProjectiveIdempotent φ}

noncomputable def brauerIrrepWittProjectiveProjection
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerWittRing G →ₗ[MonoidAlgebra BrauerWittRing G]
      brauerIrrepWittProjectiveIdeal φ :=
  (LinearMap.mulRight (MonoidAlgebra BrauerWittRing G)
    (brauerIrrepWittProjectiveIdempotent φ)).codRestrict
      (brauerIrrepWittProjectiveIdeal φ) (by
        intro x
        change x * brauerIrrepWittProjectiveIdempotent φ ∈
          Ideal.span {brauerIrrepWittProjectiveIdempotent φ}
        exact (Ideal.span {brauerIrrepWittProjectiveIdempotent φ}).smul_mem x
          (Ideal.mem_span_singleton_self _))

theorem brauerIrrepWittProjectiveProjection_apply
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (x : MonoidAlgebra BrauerWittRing G) :
    (brauerIrrepWittProjectiveProjection φ x :
        MonoidAlgebra BrauerWittRing G) =
      x * brauerIrrepWittProjectiveIdempotent φ :=
  rfl

theorem brauerIrrepWittProjectiveProjection_subtype
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (x : brauerIrrepWittProjectiveIdeal φ) :
    brauerIrrepWittProjectiveProjection φ x = x := by
  apply Subtype.ext
  change (x : MonoidAlgebra BrauerWittRing G) *
      brauerIrrepWittProjectiveIdempotent φ = x
  refine Submodule.span_induction (p := fun y _ ↦
    y * brauerIrrepWittProjectiveIdempotent φ = y) ?_ ?_ ?_ ?_ x.property
  · intro y hy
    simp only [Set.mem_singleton_iff] at hy
    subst y
    exact (brauerIrrepWittProjectiveIdempotent_isIdempotent φ).eq
  · simp
  · intro y z _ _ hy hz
    rw [add_mul, hy, hz]
  · intro a y _ hy
    change (a * y) * brauerIrrepWittProjectiveIdempotent φ = a * y
    rw [mul_assoc, hy]

noncomputable instance brauerIrrepWittProjectiveIdeal_projective
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Module.Projective (MonoidAlgebra BrauerWittRing G)
      (brauerIrrepWittProjectiveIdeal φ) :=
  Module.Projective.of_split
    (brauerIrrepWittProjectiveIdeal φ).subtype
    (brauerIrrepWittProjectiveProjection φ) (by
      apply LinearMap.ext
      intro x
      exact brauerIrrepWittProjectiveProjection_subtype φ x)

noncomputable def brauerIrrepWittProjectiveRepresentation
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Representation BrauerWittRing G (brauerIrrepWittProjectiveIdeal φ) :=
  Representation.ofModule' (brauerIrrepWittProjectiveIdeal φ)

theorem brauerIrrepWittProjectiveRepresentation_apply
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (g : G) (x : brauerIrrepWittProjectiveIdeal φ) :
    ((brauerIrrepWittProjectiveRepresentation φ g x :
        brauerIrrepWittProjectiveIdeal φ) :
      MonoidAlgebra BrauerWittRing G) =
      MonoidAlgebra.of BrauerWittRing G g * x :=
  rfl

noncomputable def brauerIrrepCharacteristicZeroProjectiveRepresentation
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    Representation BrauerWittFractionField G
      (TensorProduct BrauerWittRing BrauerWittFractionField
        (brauerIrrepWittProjectiveIdeal φ)) :=
  (Module.End.baseChangeHom BrauerWittRing BrauerWittFractionField
      (brauerIrrepWittProjectiveIdeal φ)).toRingHom.toMonoidHom.comp
    (brauerIrrepWittProjectiveRepresentation φ)

@[simp]
theorem brauerIrrepCharacteristicZeroProjectiveRepresentation_tmul
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G)
    (g : G) (a : BrauerWittFractionField)
    (x : brauerIrrepWittProjectiveIdeal φ) :
    brauerIrrepCharacteristicZeroProjectiveRepresentation φ g
        (a ⊗ₜ[BrauerWittRing] x) =
      a ⊗ₜ[BrauerWittRing]
        brauerIrrepWittProjectiveRepresentation φ g x :=
  rfl

noncomputable def brauerIrrepCharacteristicZeroProjectiveFDRep
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    FDRep BrauerWittFractionField G :=
  FDRep.of (brauerIrrepCharacteristicZeroProjectiveRepresentation φ)

theorem brauerIrrepCharacteristicZeroProjectiveFDRep_rho
    {G : Type} [Group G] [Finite G] (φ : BrauerIrrep G) :
    FDRep.ρ (brauerIrrepCharacteristicZeroProjectiveFDRep φ) =
      brauerIrrepCharacteristicZeroProjectiveRepresentation φ :=
  rfl

end

end Submission
