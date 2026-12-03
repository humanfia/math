-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CoarseTransfer.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Lib.BR3CoarseKaufman.Coarse

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CoarseTransfer.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
/-! Compatibility names for x0575's original o157 API.
The proofs now come from gate-accepted library BR3CoarseKaufman. -/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Coarse

export Submission.Lib.BR3CoarseKaufman
  (Cfg card_image_mul_le_card_biUnion coord_close_of_floor_eq dist_lt_of_floor_eq
   res residues res_mem card_residues
   abs_coord_le_dist seven_lt_dist exists_large_fiber rep
   rep_spec card_image_rep two_rpow_le_two coarse_transfer
   fiber_card_le card_filter_mem_cells card_filter_mem_le cells_near_mul_le
   box9 card_box9 mem_box9 card_eq_cells_mul
   pop_pos cells_ball_of_frostman level_nest cells_ball_of_levels)

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Coarse
