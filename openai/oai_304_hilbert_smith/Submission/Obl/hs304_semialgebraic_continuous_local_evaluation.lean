import Mathlib
import ChallengeDeps
import Submission.Lib.HS304SphereWittInputs
import Submission.Lib.HS304RegularLocalWitt
import Submission.Lib.HS304SemialgebraicWitt.NativeWitt
import Submission.Obl.hs304_semialgebraic_generator_regular_ball
import Submission.Obl.hs304_semialgebraic_regular_thick_closure
import Submission.Obl.hs304_regular_ball_global_form_normalization
import Submission.Obl.hs304_germ_isometry_witt_descent
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.Support
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.Puncture
import Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.Quotient
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SphereWittInputs
open Submission.Lib.HS304RegularLocalWitt Submission.Lib.HS304SemialgebraicWitt
open Submission.Lib.HS304CharacterGeometry

noncomputable section

local instance : ∀ X : TopCat.{0}, (testObjects X).IsTriangulated :=
  testObjects_triangulated

/-- A common regular chart and a global normal form give integral coordinates
through the actual contractible-open Verdier quotient. -/
theorem continuous_local_evaluation (j : ℕ) (T : Geometry j)
    (h : SemialgebraicDuality T) (hG : GermLocalization T)
    (hW : OpenWittLocalization T) (A : SemialgebraicForm T) :
    ∃ s : ℤ, semialgebraicComparison T (semialgebraicClass T A) =
      s • sphereUnit T := by
  classical
  let : ∀ X : TestSpace, (T.localData X).objects.IsTriangulated :=
    fun X => (T.localData X).triangulated
  let X := TestSpace.sphere (2 * j + 3)
  let O : Finset (TestCategory X.top) := {A.val.obj, T.orientation.obj}
  have hO : ∀ B ∈ O, semialgebraicObjects (2 * j + 3) B.obj := by
    intro B hB
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact A.property
    · exact h.2
  obtain ⟨center, radius, hr, k, hk, hreg⟩ :=
    Submission.hs304_semialgebraic_regular_thick_closure (2 * j + 3)
      (Submission.hs304_semialgebraic_generator_regular_ball (2 * j + 3)) O hO
  have hregA : RegularOn k hk A.val.obj.obj := hreg A.val.obj (by simp [O])
  have hregO : RegularOn k hk T.orientation.obj.obj := hreg T.orientation.obj (by simp [O])
  obtain ⟨center2, radius2, hr2, l, hl, _hsub, B, s, hB, e⟩ :=
    Submission.hs304_regular_ball_global_form_normalization j T center radius hr k hk
      A.val hregA hregO
  let p : X.top := l ⟨center2, Metric.mem_ball_self hr2⟩
  let U := puncture X p
  let i := punctureInclusion X p
  have hi : Topology.IsOpenEmbedding i := punctureInclusion_open X p
  let : (openSupport X U i).IsTriangulated := openSupport_triangulated X U i hi
  obtain ⟨D, hD, F, hF⟩ :=
    openSupport_exact_duality_quotient T X U i hi
  have hFloc : F.functor.IsLocalization (openSupport X U i).trW := by
    rw [hF]
    infer_instance
  have hN : (Set.range i)ᶜ ⊆ Set.range l := by
    change (Set.range (punctureInclusion X p))ᶜ ⊆ Set.range l
    rw [range_punctureInclusion, compl_compl]
    rintro x (rfl : x = p)
    exact ⟨⟨center2, Metric.mem_ball_self hr2⟩, rfl⟩
  have hlocal := Submission.hs304_germ_isometry_witt_descent j T hG
    center2 radius2 hr2 l hl U i hi hN (openSupport X U i).trW.Localization D hD F
    hFloc A.val B e
  let q := nativeMapWittGroup F
  have hq := (hW X U i hi (openSupport X U i).trW.Localization D hD F hFloc q
    (nativeMapWittGroup_class F)).2
      (sphere_puncture_nonempty (2 * j + 3) p)
      (sphere_puncture_contractible (2 * j + 3) p)
  refine ⟨s, ?_⟩
  change wittClass _ A.val = s • wittClass _ T.orientation
  exact (hq.injective hlocal).trans hB

end
end Submission.Obl.hs304_semialgebraic_continuous_local_evaluation

/-!
# `Submission.hs304_semialgebraic_continuous_local_evaluation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_semialgebraic_continuous_local_evaluation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_semialgebraic_continuous_local_evaluation/`
belong to this obligation.
-/

theorem Submission.hs304_semialgebraic_continuous_local_evaluation : ∀ (j : ℕ) (T : Submission.Lib.HS304SheafWitt.Geometry j) (h : Submission.Lib.HS304SphereWittInputs.SemialgebraicDuality T), Submission.Lib.HS304SphereWittInputs.GermLocalization T → Submission.Lib.HS304SphereWittInputs.OpenWittLocalization T → Subsingleton (Submission.Lib.HS304SphereWittInputs.testWittGroup T Submission.Lib.HS304SheafWitt.TestSpace.point) → ∀ A : Submission.Lib.HS304SphereWittInputs.SemialgebraicForm T, ∃ s : ℤ, Submission.Lib.HS304SphereWittInputs.semialgebraicComparison T (Submission.Lib.HS304SphereWittInputs.semialgebraicClass T A) = s • Submission.Lib.HS304SheafWitt.sphereUnit T := by
  intro j T h hG hW _ A
  exact Submission.Obl.hs304_semialgebraic_continuous_local_evaluation.continuous_local_evaluation
    j T h hG hW A
