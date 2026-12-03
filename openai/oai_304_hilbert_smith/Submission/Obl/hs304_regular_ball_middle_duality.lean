import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Obl.hs304_regular_ball_middle_duality.TestTransport
import Submission.Obl.hs304_regular_ball_middle_duality.LocalMiddle
set_option linter.unusedVariables false

/-!
# `Submission.hs304_regular_ball_middle_duality`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_regular_ball_middle_duality`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_regular_ball_middle_duality/`
belong to this obligation.
-/

theorem Submission.hs304_regular_ball_middle_duality : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j), match Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3) with | X => (fun (F : (∀ [_tri : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated], Prop)) => @F (Submission.Lib.HS304SheafWitt.testObjects_triangulated X.top)) (fun [_tri : (Submission.Lib.HS304SheafWitt.testObjects X.top).IsTriangulated] => ∀ (center : EuclideanSpace ℝ (Fin (2 * j + 3))) (radius : ℝ) (hr : 0 < radius), match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball center radius, Metric.isOpen_ball⟩ with | U => ∀ (i : C(U.top, X.top)) (hi : Topology.IsOpenEmbedding i) (O : Finset (Submission.Lib.HS304SheafWitt.TestCategory X.top)), (∀ A ∈ O, (∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → CategoryTheory.Limits.IsZero ((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r))) ∧ ∀ r : ℤ, ∃ V : FGModuleCat.{0} ℝ, Nonempty (((Submission.Lib.HS304SheafWitt.openSheafRestriction i hi).obj (Submission.Lib.HS304SheafWitt.cohomologySheaf X.top A.obj r)) ≅ (CategoryTheory.constantSheaf (Opens.grothendieckTopology U.top) (ModuleCat.{0} ℝ)).obj ((CategoryTheory.forget₂ (FGModuleCat.{0} ℝ) (ModuleCat.{0} ℝ)).obj V))) → match CategoryTheory.Functor.comp (CategoryTheory.Functor.comp (Submission.Lib.HS304SheafWitt.testInclusion X.top) (@DerivedCategory.Plus.homologyFunctor (Submission.Lib.HS304SheafWitt.RealSheaf X.top) _ _ (Submission.Lib.HS304SheafWitt.derivedChoice X.top) 0)) (CategoryTheory.Functor.comp (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) X.top) (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) (i ⟨center, Metric.mem_ball_self hr⟩))) with | H => match T.duality X with | D => ∃ P : CategoryTheory.ObjectProperty (Submission.Lib.HS304SheafWitt.TestCategory X.top), (∀ A ∈ O, P A) ∧ ∃ (hdual : ∀ A : Submission.Lib.HS304SheafWitt.TestCategory X.top, P A → P (D.obj A)) (_hfinite : ∀ A : Submission.Lib.HS304SheafWitt.TestCategory X.top, P A → Module.Finite ℝ (H.obj A)) (compare : ∀ A : Submission.Lib.HS304SheafWitt.TestCategory X.top, P A → H.obj (D.obj A) ≃ₗ[ℝ] Module.Dual ℝ (H.obj A)), (∀ (A B : Submission.Lib.HS304SheafWitt.TestCategory X.top) (hA : P A) (hB : P B) (f : A ⟶ B) (w : H.obj (D.obj B)) (x : H.obj A), compare A hA ((H.map (D.map f)) w) x = compare B hB w ((H.map f) x)) ∧ ∀ (A : Submission.Lib.HS304SheafWitt.TestCategory X.top) (hA : P A) (x : H.obj A) (w : H.obj (D.obj A)), compare (D.obj A) (hdual A hA) ((H.map (D.eta A).hom) x) w = compare A hA w x) := by
  intro j T
  dsimp only
  intro center radius hr i hi O hO
  letI : (Submission.Lib.HS304SheafWitt.testObjects
      (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top).IsTriangulated :=
    Submission.Lib.HS304SheafWitt.testObjects_triangulated _
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (2 * j + 3))) :=
    ⟨Metric.ball center radius, Metric.isOpen_ball⟩
  have : PreconnectedSpace U :=
    Subtype.preconnectedSpace (convex_ball center radius).isPreconnected
  let x₀ : (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U).top :=
    ⟨center, Metric.mem_ball_self hr⟩
  let MD := Submission.Obl.hs304_regular_ball_middle_duality.testMiddleDualityFromRegular T
    (Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) U) i hi x₀
    (Submission.Obl.hs304_regular_ball_middle_duality.localRegularDuality T.localTheory U x₀)
  exact ⟨_, fun A hA => Submission.Obl.hs304_regular_ball_middle_duality.testRestriction_regular
      T _ i hi A (fun r => (hO A hA).2 r),
    MD.dual_stable, MD.finite, MD.compare, MD.natural, MD.coherent⟩
