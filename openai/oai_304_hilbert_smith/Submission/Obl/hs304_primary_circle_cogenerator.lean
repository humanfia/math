import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_primary_circle_cogenerator.PrimaryCircle
set_option linter.unusedVariables false

/-!
# `Submission.hs304_primary_circle_cogenerator`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_primary_circle_cogenerator`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_primary_circle_cogenerator/`
belong to this obligation.

The proof is `Submission.Obl.hs304_primary_circle_cogenerator.exists_primary_character`
(in `PrimaryCircle.lean`): a primitive `p`-th root of unity on a cyclic subgroup, extended to
the whole group by Baer's criterion, the `p`-primary circle being divisible.
-/

theorem Submission.hs304_primary_circle_cogenerator : ∀ (D : Type*) [CommGroup D] [Nontrivial D], ∃ (p : ℕ) (_ : Fact p.Prime) (f : D →* CommGroup.primaryComponent Circle p), f ≠ 1 :=
  fun D _ _ => Submission.Obl.hs304_primary_circle_cogenerator.exists_primary_character D
