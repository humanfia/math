import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_verdier_theory_exists
import Submission.Obl.hs304_local_orientation_underlying_normalization
set_option linter.unusedVariables false

/-!
# `Submission.hs304_local_verdier_construction`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_local_verdier_construction`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_local_verdier_construction/`
belong to this obligation.
-/

theorem Submission.hs304_local_verdier_construction : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.cohomologySheaf with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>(∀(X:T) (A:C X.top),∃ a b:ℤ,∀ r:ℤ,r<a ∨ b<r→CategoryTheory.Limits.IsZero (h X.top A.obj r))→∃ l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X,∃ m:Submission.Lib.HS304SheafWitt.LocalTheory j l,Nonempty (Submission.Lib.HS304SheafWitt.OrientationTransport j l m)) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated)) := by
  intro j
  change
    (∀ (X : Submission.Lib.HS304SheafWitt.TestSpace)
      (A : Submission.Lib.HS304SheafWitt.TestCategory X.top),
      ∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r →
        CategoryTheory.Limits.IsZero
          (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r)) →
    ∃ L : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace,
      Submission.Lib.HS304SheafWitt.LocalCategoryData X,
      ∃ M : Submission.Lib.HS304SheafWitt.LocalTheory j L,
        Nonempty (Submission.Lib.HS304SheafWitt.OrientationTransport j L M)
  intro hbounded
  obtain ⟨L, ⟨M⟩⟩ := Submission.hs304_local_verdier_theory_exists j hbounded
  obtain ⟨p, hp⟩ := Submission.hs304_local_orientation_underlying_normalization j L M
  exact ⟨L, { M with properUnderlying := p }, hp⟩
