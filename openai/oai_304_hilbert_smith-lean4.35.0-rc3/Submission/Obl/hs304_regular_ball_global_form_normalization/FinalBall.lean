import Submission.Obl.hs304_regular_ball_global_form_normalization.SphereFiniteModels
import Mathlib.Analysis.Normed.Module.Connected

/-! Complete normalization witnesses on a positive-radius round chart ball. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304RegularLocalWitt

noncomputable section

local instance finalBallTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance finalBallLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The round ball supplies both the connected chart and an actual center
point required by the checked three-part normalization theorem. -/
theorem normalization_on_round_ball_of_three_part {j : ℕ} (T : Geometry j)
    (c : EuclideanSpace ℝ (Fin (2 * j + 3))) (r : ℝ) (hr : 0 < r)
    (k : C((TestSpace.euclideanOpen (2 * j + 3)
      ⟨Metric.ball c r, Metric.isOpen_ball⟩).top, (TestSpace.sphere (2 * j + 3)).top))
    (hk : Topology.IsOpenEmbedding k)
    (A : (T.duality (TestSpace.sphere (2 * j + 3))).Form)
    (P : SphereThreePartPresentation T ⟨Metric.ball c r, Metric.isOpen_ball⟩ k hk
      ((restriction T (TestSpace.euclideanOpen (2 * j + 3)
        ⟨Metric.ball c r, Metric.isOpen_ball⟩) k hk).mapForm A)) :
    ∃ (B : (T.duality (TestSpace.sphere (2 * j + 3))).Form) (s : ℤ),
      wittClass _ B = s • sphereUnit T ∧
      Nonempty (((restriction T (TestSpace.euclideanOpen (2 * j + 3)
        ⟨Metric.ball c r, Metric.isOpen_ball⟩) k hk).mapForm A).Isometry
        ((restriction T (TestSpace.euclideanOpen (2 * j + 3)
          ⟨Metric.ball c r, Metric.isOpen_ball⟩) k hk).mapForm B)) := by
  let U : Opens (EuclideanSpace ℝ (Fin (2 * j + 3))) :=
    ⟨Metric.ball c r, Metric.isOpen_ball⟩
  letI : PreconnectedSpace U := Subtype.preconnectedSpace Metric.isPreconnected_ball
  let x : U := ⟨c, Metric.mem_ball_self hr⟩
  exact normalization_on_chart_of_three_part T U x k hk A P

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
