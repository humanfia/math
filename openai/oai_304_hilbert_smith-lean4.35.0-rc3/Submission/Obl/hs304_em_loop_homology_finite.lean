import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_em_loop_homology_finite.Induction
import Submission.Obl.hs304_fg_abelian_aspherical_homology_finite
import Submission.Obl.hs304_simply_connected_delooping_homology_finite
set_option linter.unusedVariables false

/-!
# `Submission.hs304_em_loop_homology_finite`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_em_loop_homology_finite`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_em_loop_homology_finite/`
belong to this obligation.
-/

theorem Submission.hs304_em_loop_homology_finite : ∀ (B : TopCat.{0}) (b : B) (r : ℕ), SimplyConnectedSpace B → (∀ (w : B) (i : ℕ), i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 2) (B) (w))) → Group.FG (HomotopyGroup.Pi (r + 2) (B) (b)) → ∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path b b))) := by
  intro B b r hB hvan hfg q
  exact Submission.Obl.hs304_em_loop_homology_finite.loop_homology_finite_of_induction_inputs
    Submission.hs304_fg_abelian_aspherical_homology_finite
    Submission.hs304_simply_connected_delooping_homology_finite
    B b r hB hvan hfg q
