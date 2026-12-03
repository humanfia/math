import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_aspherical_singular_group_homology.Comparison
import Submission.Obl.hs304_aspherical_singular_group_homology.NerveGroupHomology
set_option linter.unusedVariables false

/-!
# `Submission.hs304_aspherical_singular_group_homology`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_aspherical_singular_group_homology`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_aspherical_singular_group_homology/`
belong to this obligation.
-/

theorem Submission.hs304_aspherical_singular_group_homology : ∀ (X : Type) [TopologicalSpace X] (x : X), PathConnectedSpace X → (∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i + 2) X x)) → ∀ q : ℕ, Nonempty ((((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) ≃ₗ[ℤ] groupHomology (Rep.trivial ℤ (HomotopyGroup.Pi 1 X x) ℤ) q) := by
  intro X _ x hconn hπ q
  obtain ⟨e⟩ := Submission.Obl.hs304_aspherical_singular_group_homology.singular_homology_group_nerve_equiv
    X x hconn hπ q
  exact ⟨e.trans
    (Submission.Obl.hs304_aspherical_singular_group_homology.nerveSingleObjHomologyIso
      (HomotopyGroup.Pi 1 X x) q).toLinearEquiv⟩
