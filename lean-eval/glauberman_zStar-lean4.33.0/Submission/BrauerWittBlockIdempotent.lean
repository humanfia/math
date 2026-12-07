import Submission.BrauerCompositionSupport
import Submission.TwoModularSystem

namespace Submission

noncomputable section

noncomputable def brauerIrrepWittBlockIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerWittRing G :=
  Classical.choose (exists_primitiveCentralWittIdempotent_lift
    (brauerIrrepBlockIdempotent φ)
    (brauerIrrepBlockIdempotent_primitive φ).1
    (brauerIrrepBlockIdempotent_primitive φ).2.1
    (brauerIrrepBlockIdempotent_primitive φ).2.2.1
    (brauerIrrepBlockIdempotent_primitive φ).2.2.2)

theorem brauerIrrepWittBlockIdempotent_primitive
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsPrimitiveCentralWittIdempotent
      (brauerIrrepWittBlockIdempotent φ) :=
  (Classical.choose_spec (exists_primitiveCentralWittIdempotent_lift
    (brauerIrrepBlockIdempotent φ)
    (brauerIrrepBlockIdempotent_primitive φ).1
    (brauerIrrepBlockIdempotent_primitive φ).2.1
    (brauerIrrepBlockIdempotent_primitive φ).2.2.1
    (brauerIrrepBlockIdempotent_primitive φ).2.2.2)).1

theorem brauerIrrepWittBlockIdempotent_reduction
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerWittGroupAlgebraReduction G
        (brauerIrrepWittBlockIdempotent φ) =
      brauerIrrepBlockIdempotent φ :=
  (Classical.choose_spec (exists_primitiveCentralWittIdempotent_lift
    (brauerIrrepBlockIdempotent φ)
    (brauerIrrepBlockIdempotent_primitive φ).1
    (brauerIrrepBlockIdempotent_primitive φ).2.1
    (brauerIrrepBlockIdempotent_primitive φ).2.2.1
    (brauerIrrepBlockIdempotent_primitive φ).2.2.2)).2

theorem brauerIrrepWittBlockIdempotent_isIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsIdempotentElem (brauerIrrepWittBlockIdempotent φ) :=
  (brauerIrrepWittBlockIdempotent_primitive φ).1

theorem brauerIrrepWittBlockIdempotent_central
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    ∀ z, brauerIrrepWittBlockIdempotent φ * z =
      z * brauerIrrepWittBlockIdempotent φ :=
  (brauerIrrepWittBlockIdempotent_primitive φ).2.1

theorem brauerIrrepWittBlockIdempotent_ne_zero
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerIrrepWittBlockIdempotent φ ≠ 0 :=
  (brauerIrrepWittBlockIdempotent_primitive φ).2.2.1

end

end Submission
