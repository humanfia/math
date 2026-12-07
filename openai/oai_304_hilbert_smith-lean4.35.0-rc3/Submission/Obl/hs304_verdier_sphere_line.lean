import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_verdier_sphere_line.SphereSelfDuality
import Submission.Obl.hs304_verdier_sphere_line.SpherePairingSymmetry
import Submission.Obl.hs304_verdier_sphere_line.CoreReflection
set_option linter.unusedVariables false

/-!
# `Submission.hs304_verdier_sphere_line`

The constant sphere complex is a compact-source test object (`SphereObject`).
Its image in the local category is self-dual: on the two inverse stereographic
charts its dual is the finite constant line, so the dual is a degree-zero sheaf
which is constant on both charts and, the overlap being connected, constant
(`SphereSelfDuality`, using `DerivedHeart` and `Gluing`). Every such self-duality
is symmetric (`SpherePairingSymmetry`), and the resulting local form is reflected
through the given exact core comparison (`CoreReflection`).
-/

namespace Submission.Obl.hs304_verdier_sphere_line

open CategoryTheory
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance mainDerivedChoice (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance mainTestTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance mainLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The symmetric local form on the image of the constant sphere test object. -/
def localSphereForm (j : ℕ) (L : ∀ X : TestSpace, LocalCategoryData X) (M : LocalTheory j L) :
    (M.duality (TestSpace.sphere (2 * j + 3))).Form :=
  let A := (coreToLocal (L (TestSpace.sphere (2 * j + 3)))).obj (sphereConstant (2 * j + 3))
  let a : A.obj ≅ realConstantComplex (TestSpace.sphere (2 * j + 3)).top := Iso.refl _
  let p := Classical.choice (sphere_selfDual j L M A a)
  { obj := A
    pairing := p
    symmetric := spherePairing_symmetric_closed j L M A a p }

/-- The obligation, with its instance arguments supplied by the fixed local instances. -/
theorem sphereLine (j : ℕ) (l : ∀ X : TestSpace, LocalCategoryData X) (m : LocalTheory j l)
    (d : ∀ X : TestSpace, Duality (TestCategory X.top))
    (e : ∀ X : TestSpace, ExactDualityFunctor (d X) (m.duality X))
    (u : ∀ X : TestSpace, (e X).functor ≅ coreToLocal (l X)) :
    Nonempty (Σ' o : (d (TestSpace.sphere (2 * j + 3))).Form,
      (testInclusion (TestSpace.sphere (2 * j + 3)).top).obj o.obj ≅
        realConstantComplex (TestSpace.sphere (2 * j + 3)).top) :=
  coreSphereForm_of_local (2 * j + 3) (l (TestSpace.sphere (2 * j + 3)))
    (d (TestSpace.sphere (2 * j + 3))) (m.duality (TestSpace.sphere (2 * j + 3)))
    (e (TestSpace.sphere (2 * j + 3))).toDualityFunctor (u (TestSpace.sphere (2 * j + 3)))
    (localSphereForm j l m) (Iso.refl _)

end

end Submission.Obl.hs304_verdier_sphere_line

theorem Submission.hs304_verdier_sphere_line : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.cohomologySheaf with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>∀ (l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X) (m:Submission.Lib.HS304SheafWitt.LocalTheory j l) (d:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)) (e:∀ X:T,Submission.Lib.HS304SheafWitt.ExactDualityFunctor (d X) (m.duality X)) (_u:∀ X:T,(e X).functor≅Submission.Lib.HS304SheafWitt.coreToLocal (l X)),Nonempty (Σ' (o:(d (Q (2*j+3))).Form),(i (Q (2*j+3)).top).obj o.obj≅k (Q (2*j+3)).top)) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated)) := by
  intro j
  dsimp only [id]
  intro l m d e u
  exact Submission.Obl.hs304_verdier_sphere_line.sphereLine j l m d e u
