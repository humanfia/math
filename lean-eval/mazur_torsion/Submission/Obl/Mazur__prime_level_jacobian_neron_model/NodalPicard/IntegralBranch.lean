-- Adapted from this LOT tree, o098/x0233 at 5ba9177, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/NodalPicard/IntegralBranch.lean.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.AffineTorus
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.NodalPicard
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open AlgebraicGeometry CategoryTheory Opposite Polynomial
open Submission.Lib.CurvePicard
universe u
noncomputable section
variable {k ι : Type u} [Field k] [Finite ι] {X : Scheme.{u}}
theorem polynomial_picard_trivial (L : Picard.Group (Spec (.of k[X]))) : L = 1 := by
  apply (AffineFrames.specPicard _).injective
  exact Subsingleton.elim _ _
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.NodalPicard
