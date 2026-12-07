-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/InteriorCharts.lean. Original source credits are retained below.
import Submission.Lib.HS304SheafWitt
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The interior of the standard compact ball as a literal Euclidean test open. -/
def ballInteriorEuclideanTest (n : ℕ) : TestSpace :=
  TestSpace.euclideanOpen n ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

def ballInteriorInclusion (n : ℕ) :
    C((ballInteriorEuclideanTest n).top, (TestSpace.closedBall n).top) where
  toFun z := ⟨z.val, Metric.ball_subset_closedBall z.property⟩
  continuous_toFun := by fun_prop

def ballInteriorChartHomeomorph (n : ℕ) :
    (ballInteriorEuclideanTest n).top ≃ₜ ↥(ballInteriorOpen n) where
  toEquiv :=
    { toFun := fun z => ⟨⟨z.val, Metric.ball_subset_closedBall z.property⟩, z.property⟩
      invFun := fun z => ⟨z.val.val, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem ballInteriorInclusion_isOpenEmbedding (n : ℕ) :
    Topology.IsOpenEmbedding (ballInteriorInclusion n) :=
  (ballInteriorOpen n).isOpen.isOpenEmbedding_subtypeVal.comp
    (ballInteriorChartHomeomorph n).isOpenEmbedding

def fullEuclideanTopHomeomorph (n : ℕ) :
    (TestSpace.euclideanOpen n ⊤).top ≃ₜ EuclideanSpace ℝ (Fin n) where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  continuous_toFun := continuous_subtype_val
  continuous_invFun := by fun_prop

/-- A global interior chart can send any prescribed interior point to the origin. -/
def centeredInteriorEuclideanHomeomorph (n : ℕ) (z : (ballInteriorEuclideanTest n).top) :
    (ballInteriorEuclideanTest n).top ≃ₜ (TestSpace.euclideanOpen n ⊤).top :=
  let e : (ballInteriorEuclideanTest n).top ≃ₜ EuclideanSpace ℝ (Fin n) :=
    Homeomorph.unitBall.symm
  e.trans ((Homeomorph.addRight (-e z)).trans (fullEuclideanTopHomeomorph n).symm)

theorem centeredInteriorEuclideanHomeomorph_apply (n : ℕ)
    (z : (ballInteriorEuclideanTest n).top) :
    centeredInteriorEuclideanHomeomorph n z z =
      (⟨0, trivial⟩ : (TestSpace.euclideanOpen n ⊤).top) := by
  apply Subtype.ext
  change (Homeomorph.unitBall.symm z : EuclideanSpace ℝ (Fin n)) +
    -(Homeomorph.unitBall.symm z) = 0
  exact add_neg_cancel _

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
