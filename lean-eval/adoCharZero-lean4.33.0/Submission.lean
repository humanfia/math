import ChallengeDeps
import Submission.Helpers
import Submission.Nilradical
import Submission.LeviExtension

open LeanEval.RepresentationTheory.AdoIwasawa

universe u v

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

namespace Submission

theorem adoCharZero [CharZero K] [FiniteDimensional K L] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), Function.Injective ρ := by
  obtain ⟨H, hH⟩ :=
    LeviExtension.exists_radical_complement (K := K) (L := L)
  exact LeviExtension.exists_faithfulRepresentation_of_complement H hH

end Submission
