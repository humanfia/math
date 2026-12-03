-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part3.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part2

/-! Furstenberg bush estimate: dependency-ordered adaptation of accepted LOT code.
Each declaration keeps its exact returned provenance. The namespaces are owned
by this obligation. Simp registrations are local; decidability helpers are
transparent abbreviations. -/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section WZAdaptation
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.floor_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCode.lean:24-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma floor_close {x x' s : ℝ} (hs : 0 < s) (h : ⌊x / s⌋ = ⌊x' / s⌋) : |x - x'| < s := by
  have h1 := Int.floor_le (x / s)
  have h2 := Int.lt_floor_add_one (x / s)
  have h3 := Int.floor_le (x' / s)
  have h4 := Int.lt_floor_add_one (x' / s)
  rw [h] at h1 h2
  have : |x / s - x' / s| < 1 := by rw [abs_sub_lt_iff]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs] at this
  exact this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.inner_coords, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:16-18, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_coords (x y : E2) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.norm_sq_coords, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:20-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_sq_coords (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.rot, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:23-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The rotation by a right angle. -/
noncomputable def rot (u : E2) : E2 := !₂[-(u 1), u 0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.rot_one, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:27-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rot_one (u : E2) : rot u 1 = u 0 := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half

attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.rot_zero, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:26-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma rot_zero (u : E2) : rot u 0 = -(u 1) := rfl

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half

attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.norm_sq_frame, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:29-36, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Pythagoras in the frame `(u, rot u)`. -/
lemma norm_sq_frame {u : E2} (hu : ‖u‖ = 1) (x : E2) :
    ‖x‖ ^ 2 = (inner ℝ x u) ^ 2 + (inner ℝ x (rot u)) ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  rw [norm_sq_coords, inner_coords, inner_coords, rot_zero, rot_one]
  have : (x 0 * u 0 + x 1 * u 1) ^ 2 + (x 0 * -u 1 + x 1 * u 0) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) := by ring
  rw [this, hu2, mul_one]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.frame_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Geometry.lean:38-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two unit vectors nearly orthogonal to `u` and on the same side of it are close. -/
lemma frame_close {u e e' : E2} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (ha : (inner ℝ e u) ^ 2 ≤ 1 / 2) (ha' : (inner ℝ e' u) ^ 2 ≤ 1 / 2)
    (hb : 0 ≤ inner ℝ e (rot u) * inner ℝ e' (rot u)) :
    ‖e - e'‖ ^ 2 ≤ 3 * (inner ℝ e u - inner ℝ e' u) ^ 2 := by
  have h1 := norm_sq_frame hu e
  have h2 := norm_sq_frame hu e'
  have h3 := norm_sq_frame hu (e - e')
  rw [he] at h1; rw [he'] at h2
  rw [inner_sub_left, inner_sub_left] at h3
  set a := inner ℝ e u
  set b := inner ℝ e (rot u)
  set a' := inner ℝ e' u
  set b' := inner ℝ e' (rot u)
  rw [h3]
  have key : (b - b') ^ 2 * (b + b') ^ 2 = (a - a') ^ 2 * (a + a') ^ 2 := by
    have : b ^ 2 - b' ^ 2 = a' ^ 2 - a ^ 2 := by nlinarith
    calc (b - b') ^ 2 * (b + b') ^ 2 = (b ^ 2 - b' ^ 2) ^ 2 := by ring
      _ = (a' ^ 2 - a ^ 2) ^ 2 := by rw [this]
      _ = (a - a') ^ 2 * (a + a') ^ 2 := by ring
  have hbb : 1 ≤ (b + b') ^ 2 := by nlinarith
  have haa : (a + a') ^ 2 ≤ 2 := by nlinarith [sq_nonneg (a - a')]
  have hd : 0 ≤ (b - b') ^ 2 := sq_nonneg _
  have : (b - b') ^ 2 ≤ 2 * (a - a') ^ 2 := by
    calc (b - b') ^ 2 ≤ (b - b') ^ 2 * (b + b') ^ 2 := le_mul_of_one_le_right hd hbb
      _ = (a - a') ^ 2 * (a + a') ^ 2 := key
      _ ≤ (a - a') ^ 2 * 2 := mul_le_mul_of_nonneg_left haa (sq_nonneg _)
      _ = 2 * (a - a') ^ 2 := by ring
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.inner_ax0, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCount.lean:27-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_ax0 (e : E2) : inner ℝ e ax0 = e 0 := by
  rw [inner_coords]; simp [ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.inner_ax1, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCount.lean:30-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_ax1 (e : E2) : inner ℝ e ax1 = e 1 := by
  rw [inner_coords]; simp [ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.inner_rot_ax0, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:105-106, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_rot_ax0 (e : E2) : inner ℝ e (rot ax0) = e 1 := by
  rw [inner_coords]; simp [rot, ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.inner_rot_ax1, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:108-109, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma inner_rot_ax1 (e : E2) : inner ℝ e (rot ax1) = -(e 0) := by
  rw [inner_coords]; simp [rot, ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.mul_nonneg_of_sgnCode_eq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:88-94, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma mul_nonneg_of_sgnCode_eq {a a' : ℝ} (h : sgnCode a = sgnCode a') : 0 ≤ a * a' := by
  unfold sgnCode at h
  split_ifs at h with h1 h2 h2
  · exact mul_nonneg h1 h2
  · norm_num at h
  · norm_num at h
  · exact (mul_pos_of_neg_of_neg (not_le.mp h1) (not_le.mp h2)).le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.norm_ax0, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCount.lean:21-22, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_ax0 : ‖ax0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [ax0]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.norm_ax1, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/StripCount.lean:24-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma norm_ax1 : ‖ax1‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [ax1]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.normalCode_close, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:111-144, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma normalCode_close {t : ℝ} (ht : 0 < t) {e e' : E2} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (h : normalCode t e = normalCode t e') : ‖e - e'‖ < 2 * t := by
  have hsq : ∀ f : E2, ‖f‖ = 1 → f 0 ^ 2 + f 1 ^ 2 = 1 := by
    intro f hf; rw [← norm_sq_coords, hf]; norm_num
  have h0 := hsq e he
  have h0' := hsq e' he'
  have hfin : ∀ a a' : ℝ, |a - a'| < t → ‖e - e'‖ ^ 2 ≤ 3 * (a - a') ^ 2 → ‖e - e'‖ < 2 * t := by
    intro a a' hlt hle
    have : (a - a') ^ 2 < t ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    by_contra hcon
    have := not_lt.mp hcon
    nlinarith [norm_nonneg (e - e')]
  unfold normalCode at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, hs, hf⟩ := h
    apply hfin (e 0) (e' 0) (floor_close ht hf)
    have hc := frame_close norm_ax0 he he' (by rw [inner_ax0]; exact h1)
      (by rw [inner_ax0]; exact h2)
      (by rw [inner_rot_ax0, inner_rot_ax0]; exact mul_nonneg_of_sgnCode_eq hs)
    rwa [inner_ax0, inner_ax0] at hc
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨-, hs, hf⟩ := h
    apply hfin (e 1) (e' 1) (floor_close ht hf)
    have h1' : e 1 ^ 2 ≤ 1 / 2 := by have := not_le.mp h1; linarith
    have h2' : e' 1 ^ 2 ≤ 1 / 2 := by have := not_le.mp h2; linarith
    have hb : 0 ≤ inner ℝ e (rot ax1) * inner ℝ e' (rot ax1) := by
      rw [inner_rot_ax1, inner_rot_ax1, neg_mul_neg]; exact mul_nonneg_of_sgnCode_eq hs
    have hc := frame_close norm_ax1 he he' (by rw [inner_ax1]; exact h1')
      (by rw [inner_ax1]; exact h2') hb
    rwa [inner_ax1, inner_ax1] at hc

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.sgnCode_mem, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:96-97, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma sgnCode_mem (a : ℝ) : sgnCode a ∈ Finset.Icc (0 : ℤ) 1 := by
  unfold sgnCode; split_ifs <;> simp

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.normalCode_mem_box, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:146-167, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma normalCode_mem_box {t : ℝ} (ht : 0 < t) {e : E2} (he : ‖e‖ = 1) :
    normalCode t e ∈ (Finset.Icc (0 : ℤ) 1 ×ˢ (Finset.Icc (0 : ℤ) 1 ×ˢ
      Finset.Icc ⌊-(1 / t)⌋ ⌊1 / t⌋)) := by
  have h := norm_sq_coords e
  rw [he] at h
  have hb0 : |e 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (e 1)]
  have hb1 : |e 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (e 0)]
  have hfl : ∀ a : ℝ, |a| ≤ 1 → ⌊-(1 / t)⌋ ≤ ⌊a / t⌋ ∧ ⌊a / t⌋ ≤ ⌊1 / t⌋ := by
    intro a ha
    constructor
    · apply Int.floor_le_floor; rw [← neg_div]
      exact div_le_div_of_nonneg_right (abs_le.mp ha).1 ht.le
    · apply Int.floor_le_floor
      exact div_le_div_of_nonneg_right (abs_le.mp ha).2 ht.le
  unfold normalCode
  split_ifs
  · simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨by norm_num, Finset.mem_Icc.mp (sgnCode_mem _), hfl _ hb0⟩
  · simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨by norm_num, Finset.mem_Icc.mp (sgnCode_mem _), hfl _ hb1⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.card_le_of_normSep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:169-196, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Separated (up to sign) unit vectors are few. -/
lemma card_le_of_normSep {s : ℝ} (hs : 0 < s) (F : Finset E2) (hF : ∀ e ∈ F, ‖e‖ = 1)
    (hsep : (F : Set E2).Pairwise (NormSep s)) : (F.card : ℝ) ≤ 4 * (4 / s + 2) := by
  set t := s / 2 with htdef
  have ht : 0 < t := by positivity
  let box : Finset (ℤ × ℤ × ℤ) := Finset.Icc (0 : ℤ) 1 ×ˢ (Finset.Icc (0 : ℤ) 1 ×ˢ
      Finset.Icc ⌊-(1 / t)⌋ ⌊1 / t⌋)
  have hmaps : Set.MapsTo (normalCode t) (F : Set E2) (box : Set (ℤ × ℤ × ℤ)) :=
    fun e he => normalCode_mem_box ht (hF e he)
  have hinj : Set.InjOn (normalCode t) (F : Set E2) := by
    intro e he e' he' hcode
    by_contra hne
    have := hsep he he' hne
    have hc := normalCode_close ht (hF e he) (hF e' he') hcode
    have : s ≤ ‖e - e'‖ := by rw [← dist_eq_norm]; exact this.1
    linarith
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  have hbox : (box.card : ℝ) ≤ 4 * (4 / s + 2) := by
    simp only [box, Finset.card_product]
    push_cast
    have h1 : ((Finset.Icc (0 : ℤ) 1).card : ℝ) = 2 := by simp
    have h3 : ((Finset.Icc ⌊-(1 / t)⌋ ⌊1 / t⌋).card : ℝ) ≤ 2 * (1 / t) + 2 :=
      card_Icc_floor_le (by positivity)
    rw [h1]
    have : 2 * (1 / t) + 2 = 4 / s + 2 := by rw [htdef]; field_simp; ring
    rw [this] at h3
    nlinarith
  exact (Nat.cast_le.mpr hcard).trans hbox

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.exists_maximal_normSep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Bushes.lean:198-240, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A finite maximal separated subset. -/
lemma exists_maximal_normSep (H : Set E2) (hH : ∀ e ∈ H, ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    ∃ D : Finset E2, (D : Set E2) ⊆ H ∧ (D : Set E2).Pairwise (NormSep s) ∧
      ∀ e ∈ H, ∃ e' ∈ D, dist e e' < s ∨ dist e (-e') < s := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 * (4 / s + 2) < N := exists_nat_gt _
  let Q : ℕ → Prop := fun n => ∃ D : Finset E2, (D : Set E2) ⊆ H ∧
    (D : Set E2).Pairwise (NormSep s) ∧ D.card = n
  have hQ0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  have hQN : ∀ n, Q n → n ≤ N := by
    rintro n ⟨D, hDH, hDsep, rfl⟩
    have := card_le_of_normSep hs D (fun e he => hH e (hDH he)) hDsep
    exact_mod_cast (this.trans hN.le)
  set m := Nat.findGreatest Q N with hmdef
  have hQm : Q m := Nat.findGreatest_spec (P := Q) (Nat.zero_le N) hQ0
  obtain ⟨D, hDH, hDsep, hDcard⟩ := hQm
  refine ⟨D, hDH, hDsep, ?_⟩
  intro e he
  by_contra hcon
  push Not at hcon
  have heD : e ∉ D := by
    intro heD
    have h := (hcon e heD).1
    simp at h
    linarith
  have hQ : Q (m + 1) := by
    refine ⟨insert e D, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.coe_insert] at hx
      rcases hx with rfl | hx
      · exact he
      · exact hDH hx
    · rw [Finset.coe_insert]
      apply Set.Pairwise.insert hDsep
      intro b hb _
      obtain ⟨h1, h2⟩ := hcon b hb
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · rw [dist_comm]; exact h1
      · have : dist b (-e) = dist e (-b) := by
          rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
        rw [this]; exact h2
    · rw [Finset.card_insert_of_notMem heD, hDcard]
  have := Nat.le_findGreatest (hQN (m + 1) hQ) hQ
  omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.exists_maximal_pairwise, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/Maximal.lean:15-41, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0394 (o141, commit d684c60).
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma exists_maximal_pairwise {α : Type*} (D : Finset α) (R : α → α → Prop) :
    ∃ J : Finset α, J ⊆ D ∧ (∀ x ∈ J, ∀ y ∈ J, x ≠ y → R x y) ∧
      ∀ q ∈ D, q ∉ J → ∃ j ∈ J, ¬ R q j ∨ ¬ R j q := by
  classical
  let Q : ℕ → Prop := fun n => ∃ J : Finset α, J ⊆ D ∧
    (∀ x ∈ J, ∀ y ∈ J, x ≠ y → R x y) ∧ J.card = n
  have hQ0 : Q 0 := ⟨∅, by simp, by simp, rfl⟩
  have hQN : ∀ n, Q n → n ≤ D.card := by
    rintro n ⟨J, hJD, _, rfl⟩
    exact Finset.card_le_card hJD
  have hQm : Q (Nat.findGreatest Q D.card) := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ0
  obtain ⟨J, hJD, hJpair, hJcard⟩ := hQm
  refine ⟨J, hJD, hJpair, ?_⟩
  intro q hq hqJ
  by_contra hcon
  push Not at hcon
  have hQ : Q (J.card + 1) := by
    refine ⟨insert q J, Finset.insert_subset hq hJD, ?_, Finset.card_insert_of_notMem hqJ⟩
    intro x hx y hy hxy
    rw [Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact (hcon y hy).1
    · exact (hcon x hx).2
    · exact hJpair x hx y hy hxy
  have := Nat.le_findGreatest (hQN _ hQ) hQ
  omega

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_far, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:189-191, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- The normals of the bush of `p` that are `ρ₀`-far from `± u`. -/
noncomputable def lc_far (D : Finset (E2 × E2)) (u : E2) (ρ₀ : ℝ) (p : E2) : Finset E2 :=
  (bushOf D p).filter (fun e => ρ₀ ≤ dist e u ∧ ρ₀ ≤ dist e (-u))

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_rpow_half_eq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:22-23, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_rpow_half_eq {y z : ℝ} (hz : 0 ≤ z) (h : z ^ 2 = y) : y ^ (1 / 2 : ℝ) = z := by
  rw [← h, ← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_far_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:47-60, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_far_bound {r η ρ₀ : ℝ} (hr : 0 < r) (hρ₀ : ρ₀ = r ^ (4 * η) / 16) :
    r ^ (-η) * (ρ₀ / r) ^ (1 / 2 : ℝ) = r ^ (η - 1 / 2) / 4 := by
  have hz : 0 ≤ r ^ (2 * η - 1 / 2) / 4 := by positivity
  have hsq : (r ^ (2 * η - 1 / 2) / 4) ^ 2 = ρ₀ / r := by
    have e1 : (r ^ (2 * η - 1 / 2)) ^ 2 = r ^ (4 * η - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; push_cast; ring
    have e2 : r ^ (4 * η - 1) = r ^ (4 * η) / r := by
      rw [Real.rpow_sub hr, Real.rpow_one]
    rw [div_pow, e1, e2, hρ₀]; ring
  rw [lc_rpow_half_eq hz hsq]
  have e3 : r ^ (-η) * r ^ (2 * η - 1 / 2) = r ^ (η - 1 / 2) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  calc r ^ (-η) * (r ^ (2 * η - 1 / 2) / 4) = (r ^ (-η) * r ^ (2 * η - 1 / 2)) / 4 := by ring
    _ = r ^ (η - 1 / 2) / 4 := by rw [e3]

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_mem_far, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:193-195, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_mem_far {D : Finset (E2 × E2)} {u : E2} {ρ₀ : ℝ} {p e : E2} :
    e ∈ lc_far D u ρ₀ p ↔ e ∈ bushOf D p ∧ ρ₀ ≤ dist e u ∧ ρ₀ ≤ dist e (-u) := by
  unfold lc_far; exact Finset.mem_filter

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_far_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:212-237, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Few normals of a bush are near `± u`. -/
lemma lc_far_card {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) {u : E2} (hu : ‖u‖ = 1) {ρ₀ : ℝ}
    (hρ₀ : r ≤ ρ₀) :
    ((bushOf D p).card : ℝ) ≤
      ((lc_far D u ρ₀ p).card : ℝ) + 2 * (r ^ (-η) * (ρ₀ / r) ^ (1 / 2 : ℝ)) := by
  classical
  have hsub : bushOf D p ⊆ lc_far D u ρ₀ p ∪
      ((bushOf D p).filter (fun e => dist e u ≤ ρ₀) ∪
        (bushOf D p).filter (fun e => dist e (-u) ≤ ρ₀)) := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_filter, lc_mem_far]
    by_cases h1 : ρ₀ ≤ dist e u
    · by_cases h2 : ρ₀ ≤ dist e (-u)
      · exact Or.inl ⟨he, h1, h2⟩
      · exact Or.inr (Or.inr ⟨he, (not_le.mp h2).le⟩)
    · exact Or.inr (Or.inl ⟨he, (not_le.mp h1).le⟩)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hc' : ((bushOf D p).card : ℝ) ≤ ((lc_far D u ρ₀ p).card : ℝ) +
      ((((bushOf D p).filter (fun e => dist e u ≤ ρ₀)).card : ℝ) +
        (((bushOf D p).filter (fun e => dist e (-u) ≤ ρ₀)).card : ℝ)) := by
    exact_mod_cast hc
  have h1 := h.D_kt p hp u hu ρ₀ hρ₀
  have h2 := h.D_kt p hp (-u) (by rw [norm_neg, hu]) ρ₀ hρ₀
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_far_sub_bush, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:197-199, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_far_sub_bush {D : Finset (E2 × E2)} {u : E2} {ρ₀ : ℝ} {p : E2} :
    lc_far D u ρ₀ p ⊆ bushOf D p :=
  fun _ he => (lc_mem_far.mp he).1

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.mem_bushOf, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/Defs.lean:22-32, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem mem_bushOf {D : Finset (E2 × E2)} {p e : E2} : e ∈ bushOf D p ↔ (p, e) ∈ D := by
  classical
  unfold bushOf
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    have hq' := Finset.mem_filter.mp hq
    have : q = (p, q.2) := Prod.ext hq'.2 rfl
    rw [← this]; exact hq'.1
  · intro h
    exact Finset.mem_image.mpr ⟨(p, e), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_far_unit, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:201-204, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_far_unit {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {u : E2} {ρ₀ : ℝ} {p e : E2} (he : e ∈ lc_far D u ρ₀ p) :
    ‖e‖ = 1 :=
  (h.D_mem _ (mem_bushOf.mp (lc_mem_far.mp he).1)).2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_kt_r, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:206-210, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_kt_r {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) {u : E2} (hu : ‖u‖ = 1) :
    (((bushOf D p).filter (fun e => dist e u ≤ r)).card : ℝ) ≤ r ^ (-η) := by
  have := h.D_kt p hp u hu r le_rfl
  rwa [div_self h.r_pos.ne', Real.one_rpow, mul_one] at this

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_sep_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:239-274, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A subset of a bush covered by the `r`-neighbourhoods of `± e'`, `e' ∈ B`, has at most
`2 r ^ (-η) #B` elements. -/
lemma lc_sep_card {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) (F B : Finset E2)
    (hF : F ⊆ bushOf D p) (hB : ∀ e' ∈ B, ‖e'‖ = 1)
    (hcov : ∀ e ∈ F, ∃ e' ∈ B, dist e e' < r ∨ dist e (-e') < r) :
    (F.card : ℝ) ≤ B.card * (2 * r ^ (-η)) := by
  classical
  have hsub : F ⊆ B.biUnion (fun e' => (bushOf D p).filter (fun e => dist e e' ≤ r) ∪
      (bushOf D p).filter (fun e => dist e (-e') ≤ r)) := by
    intro e he
    obtain ⟨e', he', hcl⟩ := hcov e he
    rw [Finset.mem_biUnion]
    refine ⟨e', he', ?_⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hcl with hc | hc
    · exact Or.inl ⟨hF he, hc.le⟩
    · exact Or.inr ⟨hF he, hc.le⟩
  have hc1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hc2 : ∀ e' ∈ B, ((((bushOf D p).filter (fun e => dist e e' ≤ r) ∪
      (bushOf D p).filter (fun e => dist e (-e') ≤ r)).card : ℕ) : ℝ) ≤ 2 * r ^ (-η) := by
    intro e' he'
    have h1 := lc_kt_r h hp (hB e' he')
    have h2 := lc_kt_r h hp (u := -e') (by rw [norm_neg]; exact hB e' he')
    have h3 : ((((bushOf D p).filter (fun e => dist e e' ≤ r) ∪
        (bushOf D p).filter (fun e => dist e (-e') ≤ r)).card : ℕ) : ℝ) ≤
        (((bushOf D p).filter (fun e => dist e e' ≤ r)).card : ℝ) +
        (((bushOf D p).filter (fun e => dist e (-e') ≤ r)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    linarith
  have hc3 := Finset.sum_le_sum hc2
  rw [Finset.sum_const, nsmul_eq_mul] at hc3
  have hc4 : (F.card : ℝ) ≤ ∑ e' ∈ B, ((((bushOf D p).filter (fun e => dist e e' ≤ r) ∪
      (bushOf D p).filter (fun e => dist e (-e') ≤ r)).card : ℕ) : ℝ) := by
    exact_mod_cast hc1
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_bush_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:276-297, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A maximal `r`-separated (up to sign) set of far normals is large. -/
lemma lc_bush_lower {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {p : E2} (hp : p ∈ P) {u : E2} (hu : ‖u‖ = 1) {ρ₀ : ℝ}
    (hρ₀ : ρ₀ = r ^ (4 * η) / 16) (hρ₀r : r ≤ ρ₀) (B : Finset E2)
    (hBF : B ⊆ lc_far D u ρ₀ p)
    (hBcov : ∀ e ∈ lc_far D u ρ₀ p, ∃ e' ∈ B, dist e e' < r ∨ dist e (-e') < r) :
    r ^ (2 * η - 1 / 2) / 4 ≤ (B.card : ℝ) := by
  have hr0 := h.r_pos
  have h1 := lc_far_card h hp hu hρ₀r
  have h2 := h.D_card p hp
  have h3 := lc_far_bound (η := η) hr0 hρ₀
  have h4 := lc_sep_card h hp (lc_far D u ρ₀ p) B lc_far_sub_bush
    (fun e' he' => lc_far_unit h (hBF he')) hBcov
  have h5 : r ^ (η - 1 / 2) = r ^ (2 * η - 1 / 2) * r ^ (-η) := by
    rw [← Real.rpow_add hr0]; congr 1; ring
  have hK : 0 < r ^ (-η) := by positivity
  have h6 : r ^ (2 * η - 1 / 2) / 4 * (2 * r ^ (-η)) ≤ (B.card : ℝ) * (2 * r ^ (-η)) := by
    have : r ^ (2 * η - 1 / 2) / 4 * (2 * r ^ (-η)) = r ^ (η - 1 / 2) / 2 := by
      rw [h5]; ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_right h6 (by positivity)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_cover_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:361-379, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Covering a set of points by the `lam`-balls about a subset. -/
lemma lc_cover_card {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (S S' : Finset E2) (hSP : S ⊆ P) {lam : ℝ} (hlam : r ≤ lam)
    (hcov : ∀ q ∈ S, ∃ a ∈ S', dist q a ≤ lam) :
    (S.card : ℝ) ≤ S'.card * (r ^ (-η) * (lam / r)) := by
  classical
  have hsub : S ⊆ S'.biUnion (fun a => P.filter (fun p => dist p a ≤ lam)) := by
    intro q hq
    obtain ⟨a, ha, hd⟩ := hcov q hq
    rw [Finset.mem_biUnion]
    exact ⟨a, ha, Finset.mem_filter.mpr ⟨hSP hq, hd⟩⟩
  have hc1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hc2 : ∀ a ∈ S', (((P.filter (fun p => dist p a ≤ lam)).card : ℕ) : ℝ) ≤
      r ^ (-η) * (lam / r) := fun a _ => h.P_kt a lam hlam
  have hc3 := Finset.sum_le_sum hc2
  rw [Finset.sum_const, nsmul_eq_mul] at hc3
  have hc4 : (S.card : ℝ) ≤ ∑ a ∈ S', (((P.filter (fun p => dist p a ≤ lam)).card : ℕ) : ℝ) := by
    exact_mod_cast hc1
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_far_inner, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:77-99, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A unit vector far from `± u` has a large component along `rot u`. -/
lemma lc_far_inner {u e : E2} {ρ : ℝ} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (h1 : ρ ≤ dist e u) (h2 : ρ ≤ dist e (-u)) :
    ρ / 2 ≤ |inner ℝ e (rot u)| := by
  have hf := norm_sq_frame hu e
  rw [he] at hf
  have hd1 : ‖e - u‖ ^ 2 = 2 - 2 * inner ℝ e u := by
    rw [norm_sub_sq_real, he, hu]; ring
  have hd2 : ‖e - -u‖ ^ 2 = 2 + 2 * inner ℝ e u := by
    rw [sub_neg_eq_add, norm_add_sq_real, he, hu]; ring
  rw [dist_eq_norm] at h1 h2
  have k1 : ρ ^ 2 ≤ ‖e - u‖ ^ 2 := pow_le_pow_left₀ hρ h1 2
  have k2 : ρ ^ 2 ≤ ‖e - -u‖ ^ 2 := pow_le_pow_left₀ hρ h2 2
  rw [hd1] at k1
  rw [hd2] at k2
  have hb : ρ ^ 2 / 4 ≤ (inner ℝ e (rot u)) ^ 2 := by
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    have hm : 0 ≤ (1 - inner ℝ e u - ρ ^ 2 / 2) * (1 + inner ℝ e u - ρ ^ 2 / 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hρ2), sq_nonneg ρ]
  have hb' : (ρ / 2) ^ 2 ≤ |inner ℝ e (rot u)| ^ 2 := by
    rw [sq_abs, show (ρ / 2) ^ 2 = ρ ^ 2 / 4 by ring]; exact hb
  exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp hb'

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_inner_frame, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:71-75, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_inner_frame {u : E2} (hu : ‖u‖ = 1) (w e : E2) :
    inner ℝ w e = inner ℝ w u * inner ℝ e u + inner ℝ w (rot u) * inner ℝ e (rot u) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  simp only [inner_coords, rot_zero, rot_one]
  linear_combination (-(w 0 * e 0 + w 1 * e 1)) * hu2

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_offset_sep, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:101-149, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- Two points near the line `⟪x, u⟫ = t`, far apart, are separated along a normal with a
large component along the line. -/
lemma lc_offset_sep {u e a a' : E2} {r t lam θ : ℝ} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hr : 0 < r) (hθ : 0 ≤ θ)
    (ha : |inner ℝ a u - t| ≤ 64 * r) (ha' : |inner ℝ a' u - t| ≤ 64 * r)
    (hlam : 256 * r ≤ lam) (hdist : lam ≤ dist a a')
    (hθe : θ ≤ |inner ℝ e (rot u)|) (hlθ : 258 * r ≤ lam * θ) :
    r ≤ |inner ℝ (a - a') e| := by
  have hα : |inner ℝ (a - a') u| ≤ 128 * r := by
    have : inner ℝ (a - a') u = (inner ℝ a u - t) - (inner ℝ a' u - t) := by
      rw [inner_sub_left]; ring
    rw [this]
    calc _ ≤ |inner ℝ a u - t| + |inner ℝ a' u - t| := abs_sub _ _
      _ ≤ 64 * r + 64 * r := add_le_add ha ha'
      _ = 128 * r := by ring
  have hwn : lam ≤ ‖a - a'‖ := by rw [← dist_eq_norm]; exact hdist
  have hf := norm_sq_frame hu (a - a')
  have hβ : lam / 2 ≤ |inner ℝ (a - a') (rot u)| := by
    have hlam0 : 0 ≤ lam := by linarith
    have h1 : lam ^ 2 ≤ ‖a - a'‖ ^ 2 := pow_le_pow_left₀ hlam0 hwn 2
    have h2 : (inner ℝ (a - a') u) ^ 2 ≤ (128 * r) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hα 2
    have h4 : (128 * r) ^ 2 ≤ lam ^ 2 / 4 := by
      have : (128 * r) ^ 2 ≤ (lam / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      rw [show (lam / 2) ^ 2 = lam ^ 2 / 4 by ring] at this; exact this
    have h3 : (lam / 2) ^ 2 ≤ |inner ℝ (a - a') (rot u)| ^ 2 := by
      rw [sq_abs, show (lam / 2) ^ 2 = lam ^ 2 / 4 by ring]; linarith [sq_nonneg lam]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp h3
  have heu : |inner ℝ e u| ≤ 1 := by
    have := abs_real_inner_le_norm e u
    rw [he, hu] at this; linarith
  have k1 : lam / 2 * θ ≤ |inner ℝ (a - a') (rot u) * inner ℝ e (rot u)| := by
    rw [abs_mul]
    exact mul_le_mul hβ hθe hθ (abs_nonneg _)
  have k2 : |inner ℝ (a - a') u * inner ℝ e u| ≤ 128 * r := by
    rw [abs_mul]
    calc |inner ℝ (a - a') u| * |inner ℝ e u| ≤ 128 * r * 1 :=
          mul_le_mul hα heu (abs_nonneg _) (by positivity)
      _ = 128 * r := by ring
  have k3 : |inner ℝ (a - a') (rot u) * inner ℝ e (rot u)| -
      |inner ℝ (a - a') u * inner ℝ e u| ≤
      |inner ℝ (a - a') u * inner ℝ e u + inner ℝ (a - a') (rot u) * inner ℝ e (rot u)| := by
    have := abs_sub_abs_le_abs_sub (inner ℝ (a - a') (rot u) * inner ℝ e (rot u))
      (-(inner ℝ (a - a') u * inner ℝ e u))
    rwa [abs_neg, sub_neg_eq_add, add_comm] at this
  have k0 : lam / 2 * θ = (lam * θ) / 2 := by ring
  rw [lc_inner_frame hu (a - a') e]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_family, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:301-359, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_family {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) {u : E2} (hu : ‖u‖ = 1) {t ρ₀ lam : ℝ}
    (hρ₀ : 0 ≤ ρ₀) (hρ₀1 : ρ₀ ≤ 1)
    (hlam : 256 * r ≤ lam) (hlamθ : 258 * r ≤ lam * (ρ₀ / 2))
    (S' : Finset E2)
    (hS'line : ∀ a ∈ S', |inner ℝ a u - t| ≤ 64 * r)
    (hS'pair : ∀ a ∈ S', ∀ a' ∈ S', a ≠ a' → lam ≤ dist a a')
    (B : E2 → Finset E2) (hBF : ∀ a, B a ⊆ lc_far D u ρ₀ a)
    (hBsep : ∀ a, (B a : Set E2).Pairwise (NormSep r)) :
    ∑ a ∈ S', ((B a).card : ℝ) < r ^ (-1 - ε₀) := by
  classical
  have hr0 := h.r_pos
  set J : Finset (E2 × E2) := S'.biUnion (fun a => (B a).image (Prod.mk a)) with hJ
  have hJmem : ∀ q ∈ J, q.1 ∈ S' ∧ q.2 ∈ B q.1 := by
    intro q hq
    rw [hJ, Finset.mem_biUnion] at hq
    obtain ⟨a, ha, hq⟩ := hq
    rw [Finset.mem_image] at hq
    obtain ⟨e, he, rfl⟩ := hq
    exact ⟨ha, he⟩
  have hJD : J ⊆ D := by
    intro q hq
    obtain ⟨_, he⟩ := hJmem q hq
    have hb : q.2 ∈ bushOf D q.1 := (lc_mem_far.mp (hBF q.1 he)).1
    have := mem_bushOf.mp hb
    simpa using this
  have hJsep : ∀ q ∈ J, ∀ q' ∈ J, q ≠ q' → StripSep r q q' := by
    intro q hq q' hq' hne
    obtain ⟨ha, he⟩ := hJmem q hq
    obtain ⟨ha', he'⟩ := hJmem q' hq'
    unfold StripSep
    by_cases haa : q.1 = q'.1
    · have hee : q.2 ≠ q'.2 := fun h2 => hne (Prod.ext haa h2)
      rw [haa] at he
      left
      exact hBsep q'.1 (Finset.mem_coe.mpr he) (Finset.mem_coe.mpr he') hee
    · right
      have hF := lc_mem_far.mp (hBF q.1 he)
      have heu : ‖q.2‖ = 1 := lc_far_unit h (hBF q.1 he)
      have hθe : ρ₀ / 2 ≤ |inner ℝ q.2 (rot u)| :=
        lc_far_inner hu heu hρ₀ hρ₀1 hF.2.1 hF.2.2
      exact lc_offset_sep hu heu hr0 (by linarith) (hS'line _ ha) (hS'line _ ha') hlam
        (hS'pair _ ha _ ha' haa) hθe hlamθ
  have hJcard : (J.card : ℝ) = ∑ a ∈ S', ((B a).card : ℝ) := by
    have hdisj : (S' : Set E2).PairwiseDisjoint (fun a => (B a).image (Prod.mk a)) := by
      intro a _ a' _ haa
      show Disjoint ((B a).image (Prod.mk a)) ((B a').image (Prod.mk a'))
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_image] at hx hx'
      obtain ⟨e, _, rfl⟩ := hx
      obtain ⟨e', _, he'⟩ := hx'
      exact haa (congrArg Prod.fst he').symm
    rw [hJ, Finset.card_biUnion hdisj]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective a)]
  rw [← hJcard]
  exact h.few_lines J hJD hJsep

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_final_arith, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:62-67, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_final_arith {N X A R C S : ℝ} (hX : 0 ≤ X) (hA : 0 < A)
    (h1 : S ≤ N * X) (h2 : N * A < R) (h3 : X * R ≤ C * A) : S ≤ C := by
  have k1 : N * A * X ≤ R * X := mul_le_mul_of_nonneg_right h2.le hX
  have k2 : N * X * A ≤ C * A := by linarith
  have k3 : N * X ≤ C := le_of_mul_le_mul_right k2 hA
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.lc_rho_ge, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:28-45, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

lemma lc_rho_ge {r η : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 100) (hη1 : η ≤ 1 / 100) :
    r ≤ r ^ (4 * η) / 16 := by
  have h1 : r ^ ((1 : ℝ) / 3) ≤ r ^ (4 * η) :=
    Real.rpow_le_rpow_of_exponent_ge hr (by linarith) (by linarith)
  have hy0 : 0 ≤ r ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hr.le _
  have hy3 : (r ^ ((1 : ℝ) / 3)) ^ 3 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  generalize r ^ ((1 : ℝ) / 3) = y at h1 hy0 hy3
  have hy4 : y ≤ 1 / 4 := by
    by_contra hc
    have hc' : 1 / 4 < y := not_le.mp hc
    have : (1 / 4 : ℝ) ^ 3 < y ^ 3 := pow_lt_pow_left₀ hc' (by norm_num) (by norm_num)
    norm_num at this
    linarith
  have hy2 : y ^ 2 ≤ 1 / 16 := by nlinarith
  have h16 : 16 * r ≤ y := by
    rw [← hy3]; nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy2)]
  linarith

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.HalfData.line_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/HalfExt/LineCount.lean:383-463, lib da2150fe199f.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

theorem HalfData.line_count {r ε₀ η : ℝ} {P : Finset E2} {D : Finset (E2 × E2)}
    (h : HalfData r ε₀ η P D) (hr : r ≤ 1 / 100) (hη : 0 < η) (hη1 : η ≤ 1 / 100)
    (u : E2) (hu : ‖u‖ = 1) (t : ℝ) :
    ((P.filter (fun p => |inner ℝ p u - t| ≤ 64 * r)).card : ℝ) ≤
      10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η) := by
  have hr0 := h.r_pos
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = r ^ (4 * η) / 16 := ⟨_, rfl⟩
  have hρ₀r : r ≤ ρ₀ := by rw [hρ₀]; exact lc_rho_ge hr0 hr hη1
  have hρ₀1 : ρ₀ ≤ 1 / 16 := by
    have : r ^ (4 * η) ≤ 1 := Real.rpow_le_one hr0.le (by linarith) (by linarith)
    rw [hρ₀]; linarith
  have hρ₀0 : 0 < ρ₀ := lt_of_lt_of_le hr0 hρ₀r
  have hθ0 : 0 < ρ₀ / 2 := by linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 258 * r / (ρ₀ / 2) := ⟨_, rfl⟩
  have hlamθ : lam * (ρ₀ / 2) = 258 * r := by
    rw [hlam, div_mul_cancel₀ _ hθ0.ne']
  have hlam256 : 256 * r ≤ lam := by
    rw [hlam, le_div_iff₀ hθ0]
    nlinarith [mul_nonneg hr0.le (by linarith : (0 : ℝ) ≤ 1 / 16 - ρ₀)]
  have hlamr : lam / r = 8256 * r ^ (-(4 * η)) := by
    have hp : 0 < r ^ (4 * η) := by positivity
    rw [Real.rpow_neg hr0.le, hlam, hρ₀]
    field_simp
    ring
  -- the separated far normals
  have hB : ∀ p : E2, ∃ B : Finset E2, B ⊆ lc_far D u ρ₀ p ∧
      (B : Set E2).Pairwise (NormSep r) ∧
      ∀ e ∈ lc_far D u ρ₀ p, ∃ e' ∈ B, dist e e' < r ∨ dist e (-e') < r := by
    intro p
    obtain ⟨B, hBF, hBsep, hBcov⟩ := exists_maximal_normSep (lc_far D u ρ₀ p : Set E2)
      (fun e he => lc_far_unit h (Finset.mem_coe.mp he)) hr0
    exact ⟨B, Finset.coe_subset.mp hBF, hBsep, fun e he => hBcov e (Finset.mem_coe.mpr he)⟩
  choose B hBF hBsep hBcov using hB
  -- the separated points
  obtain ⟨S, hS⟩ : ∃ S : Finset E2, S = P.filter (fun p => |inner ℝ p u - t| ≤ 64 * r) :=
    ⟨_, rfl⟩
  rw [← hS]
  have hSP : S ⊆ P := by rw [hS]; exact Finset.filter_subset _ _
  obtain ⟨S', hS'S, hS'pair, hS'max⟩ := exists_maximal_pairwise S (fun a b => lam ≤ dist a b)
  have hcovS : ∀ q ∈ S, ∃ a ∈ S', dist q a ≤ lam := by
    intro q hq
    by_cases hqS' : q ∈ S'
    · exact ⟨q, hqS', by rw [dist_self]; linarith⟩
    · obtain ⟨j, hj, hR⟩ := hS'max q hq hqS'
      refine ⟨j, hj, ?_⟩
      rcases hR with hR | hR
      · exact (not_le.mp hR).le
      · rw [dist_comm]; exact (not_le.mp hR).le
  have hScard := lc_cover_card h S S' hSP (by linarith) hcovS
  have hS'line : ∀ a ∈ S', |inner ℝ a u - t| ≤ 64 * r := by
    intro a ha
    have := hS'S ha
    rw [hS, Finset.mem_filter] at this
    exact this.2
  have hsumlt := lc_family h hu hρ₀0.le (by linarith) hlam256 hlamθ.ge S' hS'line hS'pair
    B hBF hBsep
  have hsumB : (S'.card : ℝ) * (r ^ (2 * η - 1 / 2) / 4) ≤ ∑ a ∈ S', ((B a).card : ℝ) := by
    have h1 : ∀ a ∈ S', r ^ (2 * η - 1 / 2) / 4 ≤ ((B a).card : ℝ) := fun a ha =>
      lc_bush_lower h (hSP (hS'S ha)) hu hρ₀ hρ₀r (B a) (hBF a) (hBcov a)
    have := Finset.sum_le_sum h1
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  -- arithmetic
  have h3 : r ^ (-η) * (lam / r) * r ^ (-1 - ε₀) ≤
      10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η) * (r ^ (2 * η - 1 / 2) / 4) := by
    rw [hlamr]
    have hZ1 : r ^ (-η) * r ^ (-(4 * η)) * r ^ (-1 - ε₀) = r ^ (-1 - ε₀ - 5 * η) := by
      rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]; congr 1; ring
    have hZ2 : r ^ (-(1 / 2) - ε₀ - 7 * η) * r ^ (2 * η - 1 / 2) = r ^ (-1 - ε₀ - 5 * η) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have hZ : 0 < r ^ (-1 - ε₀ - 5 * η) := by positivity
    calc r ^ (-η) * (8256 * r ^ (-(4 * η))) * r ^ (-1 - ε₀)
        = 8256 * (r ^ (-η) * r ^ (-(4 * η)) * r ^ (-1 - ε₀)) := by ring
      _ = 8256 * r ^ (-1 - ε₀ - 5 * η) := by rw [hZ1]
      _ ≤ (10 ^ 7 / 4) * r ^ (-1 - ε₀ - 5 * η) :=
          mul_le_mul_of_nonneg_right (by norm_num) hZ.le
      _ = (10 ^ 7 / 4) * (r ^ (-(1 / 2) - ε₀ - 7 * η) * r ^ (2 * η - 1 / 2)) := by rw [hZ2]
      _ = 10 ^ 7 * r ^ (-(1 / 2) - ε₀ - 7 * η) * (r ^ (2 * η - 1 / 2) / 4) := by ring
  have hX : 0 ≤ r ^ (-η) * (lam / r) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith) hr0.le)
  exact lc_final_arith hX (by positivity) hScard (lt_of_le_of_lt hsumB hsumlt) h3

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.perp_norm, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:13-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias perp_norm := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp_norm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.plane_inner, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:10-11, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias plane_inner := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.plane_inner

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.inner_sq_add_perp_inner_sq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:23-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias inner_sq_add_perp_inner_sq := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.inner_sq_add_perp_inner_sq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unit_close_of_inner_decomposition, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:29-38, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias unit_close_of_inner_decomposition := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.unit_close_of_inner_decomposition

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
