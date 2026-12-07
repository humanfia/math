import Submission.LeviExtension

namespace Submission

universe u

variable {K L : Type u} [Field K] [LieRing L] [LieAlgebra K L]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Ado's theorem in characteristic zero, assembled from the seeded Levi-extension proof. -/
theorem adoCharZero [CharZero K] [FiniteDimensional K L] :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (_ : FiniteDimensional K V) (ρ : L →ₗ⁅K⁆ Module.End K V),
      Function.Injective ρ := by
  obtain ⟨H, hcomplement⟩ :=
    LeviExtension.exists_radical_complement (K := K) (L := L)
  exact LeviExtension.exists_faithfulRepresentation_of_complement H hcomplement

end Submission
