import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.LocalInertia
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.OnePrimeInertia
/-! Adapted from the merged o035 branch x0178, OnePrimeCharacters.lean.
ramification, degree and group. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open NumberField Ideal IntermediateField
open scoped NumberField IsMulCommutative
noncomputable section
/-- The character is trivial on each inertia group above every rational prime
outside `p`. This imposes no condition on the ambient Galois field. -/
def CharacterUnramifiedAway {L A : Type*} [Field L] [NumberField L] [Group A]
    (p : ℕ) (χ : Gal(L/ℚ) →* A) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → ∀ P : Ideal (𝓞 L), P.IsPrime → P.LiesOver (Ideal.span {(q : ℤ)}) →
    P.inertia Gal(L/ℚ) ≤ χ.ker
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
