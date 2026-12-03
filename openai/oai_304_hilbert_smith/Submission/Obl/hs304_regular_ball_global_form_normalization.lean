import Mathlib
import ChallengeDeps
import Submission.Lib.HS304RegularLocalWitt
import Submission.Obl.hs304_regular_ball_global_form_normalization.ChartFormality
import Submission.Obl.hs304_regular_ball_global_form_normalization.RoundPresentation
import Submission.Obl.hs304_regular_ball_global_form_normalization.FinalBall

set_option linter.unusedVariables false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt
open Submission.Obl.hs304_regular_ball_global_form_normalization

/-! After shrinking a regular chart ball, the actual restricted form is
isometric to a global form with integral orientation Witt coordinate. -/

theorem Submission.hs304_regular_ball_global_form_normalization : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) [_tri : ∀ X : TopCat.{0}, (Submission.Lib.HS304SheafWitt.testObjects X).IsTriangulated] [_localTri : ∀ X : Submission.Lib.HS304SheafWitt.TestSpace, (T.localData X).objects.IsTriangulated] (center : EuclideanSpace ℝ (Fin (2 * j + 3))) (radius : ℝ), 0 < radius → match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball center radius, Metric.isOpen_ball⟩ with | U => ∀ (k : C(U.top, (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top)) (hk : Topology.IsOpenEmbedding k) (A : (T.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).Form), Submission.Lib.HS304RegularLocalWitt.RegularOn k hk A.obj.obj → Submission.Lib.HS304RegularLocalWitt.RegularOn k hk T.orientation.obj.obj → ∃ (center2 : EuclideanSpace ℝ (Fin (2 * j + 3))) (radius2 : ℝ) (_hr2 : 0 < radius2), match Submission.Lib.HS304SheafWitt.TestSpace.euclideanOpen (2 * j + 3) ⟨Metric.ball center2 radius2, Metric.isOpen_ball⟩ with | V => ∃ (l : C(V.top, (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3)).top)) (hl : Topology.IsOpenEmbedding l), Set.range l ⊆ Set.range k ∧ ∃ (B : (T.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))).Form) (s : ℤ), Submission.Lib.HS304SheafWitt.wittClass (T.duality (Submission.Lib.HS304SheafWitt.TestSpace.sphere (2 * j + 3))) B = s • Submission.Lib.HS304SheafWitt.sphereUnit T ∧ Nonempty (((Submission.Lib.HS304RegularLocalWitt.restriction T V l hl).mapForm A).Isometry ((Submission.Lib.HS304RegularLocalWitt.restriction T V l hl).mapForm B)) := by
  classical
  intro j T _tri _localTri center radius hr
  dsimp only
  intro k hk A hA hO
  let U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))) :=
    ⟨Metric.ball center radius, Metric.isOpen_ball⟩
  let x : (TestSpace.euclideanOpen (2 * j + 3) U).top :=
    ⟨center, Metric.mem_ball_self hr⟩
  obtain ⟨r1, hr1, h1, hRange1, I, hI, S, hIS, ⟨e1⟩⟩ :=
    regularOn_formal_on_ball T U k hk A.obj hA x
  letI := hI
  let U1 : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))) :=
    ⟨Metric.ball center r1, Metric.isOpen_ball⟩
  let i1 := euclideanOpenInclusion U U1 h1
  let hi1 := euclideanOpenInclusion_open U U1 h1
  let k1 := k.comp i1
  let hk1 := hk.comp hi1
  let x1 : (TestSpace.euclideanOpen (2 * j + 3) U1).top :=
    ⟨center, Metric.mem_ball_self hr1⟩
  obtain ⟨r2, hr2, h2, hRange2, ⟨P⟩⟩ :=
    sphere_three_part_on_smaller_ball_of_formal T U1 k1 hk1 A I S hIS e1 x1
  let U2 : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))) :=
    ⟨Metric.ball center r2, Metric.isOpen_ball⟩
  let i2 := euclideanOpenInclusion U1 U2 h2
  let hi2 := euclideanOpenInclusion_open U1 U2 h2
  let k2 := k1.comp i2
  let hk2 := hk1.comp hi2
  obtain ⟨B, s, hClass, hIso⟩ :=
    normalization_on_round_ball_of_three_part T center r2 hr2 k2 hk2 A P
  exact ⟨center, r2, hr2, k2, hk2, hRange2.trans hRange1, B, s, hClass, hIso⟩
