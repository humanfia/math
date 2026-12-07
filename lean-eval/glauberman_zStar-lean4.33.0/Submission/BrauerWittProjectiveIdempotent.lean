import Submission.BrauerProjectiveIdempotent
import Submission.TwoModularSystem

namespace Submission

noncomputable section

noncomputable def brauerIrrepWittProjectiveIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    MonoidAlgebra BrauerWittRing G :=
  Classical.choose (exists_idempotent_brauerWittGroupAlgebraLift
    (brauerIrrepProjectiveIdempotent φ)
    (brauerIrrepProjectiveIdempotent_isIdempotent φ))

theorem brauerIrrepWittProjectiveIdempotent_isIdempotent
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    IsIdempotentElem (brauerIrrepWittProjectiveIdempotent φ) :=
  (Classical.choose_spec (exists_idempotent_brauerWittGroupAlgebraLift
    (brauerIrrepProjectiveIdempotent φ)
    (brauerIrrepProjectiveIdempotent_isIdempotent φ))).1

theorem brauerIrrepWittProjectiveIdempotent_reduction
    {G : Type*} [Group G] [Finite G] (φ : BrauerIrrep G) :
    brauerWittGroupAlgebraReduction G
        (brauerIrrepWittProjectiveIdempotent φ) =
      brauerIrrepProjectiveIdempotent φ :=
  (Classical.choose_spec (exists_idempotent_brauerWittGroupAlgebraLift
    (brauerIrrepProjectiveIdempotent φ)
    (brauerIrrepProjectiveIdempotent_isIdempotent φ))).2

end

end Submission
