import Mathlib
import ChallengeDeps
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.SplitToricReduction
import Submission.Obl.Mazur__prime_level_jacobian_neron_model
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
import Submission.Obl.Mazur__neron_component_of_toric_identity_model
theorem Submission.Mazur.prime_level_jacobian_split_toric_reduction : ∀ (p : ℕ) [Fact (Nat.Prime p)] (M : Submission.Lib.PrimeEisensteinQuotient.Model p), Nonempty (Submission.Lib.SplitToricReduction.AtLevel p M.J) := by
  intro p hp M
  let := Submission.Lib.SplitToricReduction.wittCharZero p
  obtain ⟨N⟩ := Submission.Mazur.prime_level_jacobian_neron_model p M
  obtain ⟨I⟩ := Submission.Mazur.prime_level_jacobian_toric_identity_model p M
  obtain ⟨C⟩ := Submission.Mazur.neron_component_of_toric_identity_model p M N I
  exact ⟨{
    lattice := I.lattice
    group := I.addGroup
    free := I.free
    finite := I.finite
    model := N
    component := C
  }⟩
