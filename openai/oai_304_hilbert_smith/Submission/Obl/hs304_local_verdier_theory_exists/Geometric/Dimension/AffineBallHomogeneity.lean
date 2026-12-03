-- Adapted from this LOT tree, o164, session x0609, commit
-- 69b94def4bc4841bd0b7bc76e344a2890dfa93c6,
-- Submission/Obl/hs304_compact_source_duality/Dimension/AffineBallHomogeneity.lean.
-- Original source attributions are retained below.
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Ambient affine homeomorphisms move any positive-radius ball to any other. -/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension

open Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive rescaling followed by translation, on the whole ambient space. -/
def ballScalingHomeomorph (c : E) (r : ℝ) (hr : 0 < r) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero r hr.ne').trans (IsometryEquiv.vaddConst c).toHomeomorph

theorem ballScalingHomeomorph_image_unitBall (c : E) (r : ℝ) (hr : 0 < r) :
    ballScalingHomeomorph c r hr '' Metric.ball (0 : E) 1 = Metric.ball c r := by
  change ((IsometryEquiv.vaddConst c) ∘ (r • ·)) '' Metric.ball (0 : E) 1 = Metric.ball c r
  rw [Set.image_comp, image_smul, smul_unitBall hr.ne', IsometryEquiv.image_ball]
  simp [abs_of_pos hr]

/-- An ambient homeomorphism carrying any chosen source ball to any
chosen positive-radius target ball. -/
def ballPairHomeomorph (a : E) (s : ℝ) (hs : 0 < s) (c : E) (r : ℝ) (hr : 0 < r) : E ≃ₜ E :=
  (ballScalingHomeomorph a s hs).symm.trans (ballScalingHomeomorph c r hr)

theorem ballPairHomeomorph_image (a : E) (s : ℝ) (hs : 0 < s) (c : E) (r : ℝ) (hr : 0 < r) :
    ballPairHomeomorph a s hs c r hr '' Metric.ball a s = Metric.ball c r := by
  rw [← ballScalingHomeomorph_image_unitBall a s hs, Set.image_image]
  simpa only [ballPairHomeomorph, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using
    ballScalingHomeomorph_image_unitBall c r hr

theorem ballPairHomeomorph_preimage (a : E) (s : ℝ) (hs : 0 < s) (c : E) (r : ℝ) (hr : 0 < r) :
    ballPairHomeomorph a s hs c r hr ⁻¹' Metric.ball c r = Metric.ball a s := by
  rw [← ballPairHomeomorph_image a s hs c r hr]
  exact Set.preimage_image_eq _ (ballPairHomeomorph a s hs c r hr).injective

end

end Submission.Obl.hs304_local_verdier_theory_exists.Geometric.Dimension
