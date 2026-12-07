import Mathlib
import ChallengeDeps
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.SplitToricReduction
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.WittPicardBound
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.WittPresentation
set_option linter.unusedVariables false
theorem Submission.Mazur.prime_level_jacobian_neron_model : ∀ (p : ℕ) [Fact (Nat.Prime p)] [CharZero (Submission.Lib.SplitToricReduction.wittRing p)] (M : Submission.Lib.PrimeEisensteinQuotient.Model p), Nonempty (Submission.Lib.SplitToricReduction.Model (Submission.Lib.SplitToricReduction.wittRing p) (FractionRing (Submission.Lib.SplitToricReduction.wittRing p)) M.J) := by
  intro p _ _ M
  let R := Submission.Lib.SplitToricReduction.wittRing p
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R :=
    (WittVector.irreducible p (k := AlgebraicClosure (ZMod p))).maximalIdeal_eq ▸ inferInstance
  have : IsAlgClosed (IsLocalRing.ResidueField R) :=
    Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.witt_residue_algClosed p
  obtain ⟨I,⟨e⟩⟩ := Submission.Obl.Mazur__prime_level_jacobian_neron_model.represented_witt_presentation p M
  obtain ⟨n,hn,h⟩ := Submission.Obl.Mazur__prime_level_jacobian_neron_model.represented_witt_section_bound p I.group e
  exact Submission.Obl.Mazur__prime_level_jacobian_neron_model.model_of_toric_section_bound M.J I n hn h
