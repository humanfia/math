import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SheafWitt
import Submission.Obl.hs304_local_verdier_construction
import Submission.Obl.hs304_local_point_ball_models
import Submission.Obl.hs304_verdier_core_stability
import Submission.Obl.hs304_verdier_sphere_line
import Submission.Obl.hs304_normalized_reflexive_verdier.CoreRestriction
set_option linter.unusedVariables false
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt
open Submission.Obl.hs304_normalized_reflexive_verdier

/-!
# `Submission.hs304_normalized_reflexive_verdier`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_normalized_reflexive_verdier`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_normalized_reflexive_verdier/`
belong to this obligation.
-/

theorem Submission.hs304_normalized_reflexive_verdier : ∀ j:ℕ,match Submission.Lib.HS304SheafWitt.TestSpace.point with|p=>match Submission.Lib.HS304SheafWitt.TestSpace.closedBall with|B=>match Submission.Lib.HS304SheafWitt.TestSpace.sphere with|Q=>match Submission.Lib.HS304SheafWitt.TestSpace with|T=>match Submission.Lib.HS304SheafWitt.TestCategory with|C=>match Submission.Lib.HS304SheafWitt.testInclusion with|i=>match Submission.Lib.HS304SheafWitt.realConstantComplex with|k=>match Submission.Lib.HS304SheafWitt.dualCohomology with|h=>match Submission.Lib.HS304SheafWitt.onBallInterior with|b=>(@id (_→_→_→Prop) (fun [_T:∀ X:TopCat.{0},(Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_L:∀ X:TopCat.{0},CategoryTheory.Linear ℝ (C X)] [_U:∀(X:T) (L:Submission.Lib.HS304SheafWitt.LocalCategoryData X),L.objects.IsTriangulated]=>(∀(X:T) (A:C X.top),∃ a b:ℤ,∀ r:ℤ,r<a ∨ b<r→CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r))→∃ S:(Σ' (d:∀ X:T,Submission.Lib.HS304SheafWitt.Duality (C X.top)),(Σ' (_:∀ X:T,(d X).IsExact),(Σ' (_:∀(X:T) (A B:C X.top) (r:ℝ) (f:A⟶B),(d X).map (r•f)=r•(d X).map f),(Σ' (l:∀ X:T,Submission.Lib.HS304SheafWitt.LocalCategoryData X),(Σ' (m:Submission.Lib.HS304SheafWitt.LocalTheory j l),(Σ' (_:Submission.Lib.HS304SheafWitt.OrientationTransport j l m),(Σ' (e:∀ X:T,Submission.Lib.HS304SheafWitt.ExactDualityFunctor (d X) (m.duality X)),∀ X:T,(e X).functor≅Submission.Lib.HS304SheafWitt.coreToLocal (l X)))))))),Nonempty (match S.1 with|dS=>(Σ' (x:C p.top),(Σ' (_:(i p.top).obj x≅k p.top),(Σ' (_:(dS p).obj x≅x⟦(-(2*j+3:ℤ))⟧),(Σ' (v:∀ n:ℕ,C (B n).top),(Σ' (_:∀ n:ℕ,(i (B n).top).obj (v n)≅k (B n).top),(Σ' (_:∀(n:ℕ) (r:ℤ),r≠(2*j+3:ℤ)- n→CategoryTheory.Limits.IsZero (h (B n).top (dS (B n)) (v n) r)),(Σ' (_:∀ n:ℕ,Nonempty (b n (h (B n).top (dS (B n)) (v n) ((2*j+3:ℤ)- n))≅b n (Submission.Lib.HS304SheafWitt.realConstant (B n).top))),(Σ' (_:∀(n:ℕ) (x:(B n).top),x.val ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin n)) 1→CategoryTheory.Limits.IsZero (Submission.Lib.HS304SheafWitt.sheafStalk (B n).top (h (B n).top (dS (B n)) (v n) ((2*j+3:ℤ)- n)) x)),(Σ' (o:(dS (Q (2*j+3))).Form),(i (Q (2*j+3)).top).obj o.obj≅k (Q (2*j+3)).top)))))))))))) Submission.Lib.HS304SheafWitt.testObjects_triangulated Submission.Lib.HS304SheafWitt.testLinear (fun _ L=>L.triangulated) := by
  classical
  let : ∀ X : TopCat.{0}, (testObjects X).IsTriangulated := testObjects_triangulated
  let : ∀ X : TopCat.{0}, Linear ℝ (TestCategory X) := testLinear
  let : ∀ (X : TestSpace) (L : LocalCategoryData X), L.objects.IsTriangulated :=
    fun _ L => L.triangulated
  intro j
  change (∀ (X : TestSpace) (A : TestCategory X.top), ∃ a b : ℤ, ∀ r : ℤ,
    r < a ∨ b < r → IsZero (cohomologySheaf X.top A.obj r)) → _
  intro bounded
  obtain ⟨L, M, ⟨orientation⟩⟩ := Submission.hs304_local_verdier_construction j bounded
  obtain ⟨⟨x, xIso, xLocalDual, v, vIso, vOther, vInterior, vBoundary⟩⟩ :=
    Submission.hs304_local_point_ball_models j L M
  have stable := Submission.hs304_verdier_core_stability j L M v vIso vOther vInterior vBoundary
  let d := fun X : TestSpace => coreDuality (L X) (M.duality X) (stable X)
  let e := fun X : TestSpace => coreRestrictionFunctor (L X) (M.duality X) (stable X)
  have exactD : ∀ X : TestSpace, (d X).IsExact :=
    fun X => coreDuality_isExact (L X) (M.duality X) (stable X) (M.exact X)
  have linearD : ∀ (X : TestSpace) (A B : TestCategory X.top) (r : ℝ) (f : A ⟶ B),
      (d X).map (r • f) = r • (d X).map f :=
    fun X => coreDuality_map_smul (L X) (M.duality X) (stable X) (M.linear X)
  obtain ⟨⟨o, oIso⟩⟩ := Submission.hs304_verdier_sphere_line j L M d e (fun _ => Iso.refl _)
  have xDual : (d TestSpace.point).obj x ≅ x⟦(-(2 * j + 3 : ℤ))⟧ := by
    let F := coreToLocal (L TestSpace.point)
    letI : F.CommShift ℤ := coreToLocalCommShift (L TestSpace.point)
    exact (coreToLocalFullyFaithful (L TestSpace.point)).preimageIso
      (xLocalDual ≪≫ ((F.commShiftIso (-(2 * j + 3 : ℤ))).app x).symm)
  refine ⟨⟨d, exactD, linearD, L, M, orientation, e, fun _ => Iso.refl _⟩, ?_⟩
  exact ⟨⟨x, xIso, xDual, v, vIso, vOther, vInterior, vBoundary, o, oIso⟩⟩
