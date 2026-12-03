import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.FiniteLifts
set_option linter.unusedVariables false

/-!
# Rational acyclicity under simply connected delooping

Pull back the based path fibration over each singular simplex. The resulting
space is path connected and rationally acyclic, and its projection to the
simplex has a continuous section. Exactness of the kernel on chains therefore
constructs compatible lifted simplex chains in every finite range of degrees.
A positive-dimensional cycle lifts to the contractible based path space;
projecting a bounding chain gives the desired boundary in the original space.
-/

theorem Submission.hs304_simply_connected_delooping_rational_acyclic : ∀ (X : Type) [TopologicalSpace X] (x : X), SimplyConnectedSpace X → (∀ q : ℕ, Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Path x x)))) → ∀ q : ℕ, Subsingleton (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (q + 1)).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) := by
  intro X _ x hX h q
  exact @Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.delooping_rationalAcyclic
    X _ x hX h q
