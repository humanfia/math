import Mathlib
import ChallengeDeps
import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.SplitToricReduction
import Submission.Lib.ToricIdentityModel
import Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison
theorem Submission.Mazur.neron_component_of_toric_identity_model : ∀ (p : ℕ) [Fact (Nat.Prime p)] [CharZero (Submission.Lib.SplitToricReduction.wittRing p)] (M : Submission.Lib.PrimeEisensteinQuotient.Model p) (N : Submission.Lib.SplitToricReduction.Model (Submission.Lib.SplitToricReduction.wittRing p) (FractionRing (Submission.Lib.SplitToricReduction.wittRing p)) M.J) (I : Submission.Lib.ToricIdentityModel.Presentation (Submission.Lib.SplitToricReduction.wittRing p) (FractionRing (Submission.Lib.SplitToricReduction.wittRing p)) M.J), Nonempty (@Submission.Lib.SplitToricReduction.Component _ _ ((CategoryTheory.Over.pullback (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (IsLocalRing.residue (Submission.Lib.SplitToricReduction.wittRing p))))).mapGrp.obj N.group) I.lattice I.addGroup) := by
  intro p hp hzero M N I
  exact Submission.Obl.Mazur__neron_component_of_toric_identity_model.ToricComparison.component p I N
