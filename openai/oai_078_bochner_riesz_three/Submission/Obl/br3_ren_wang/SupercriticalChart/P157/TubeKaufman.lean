-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/TubeKaufman.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Lib.BR3CoarseKaufman.Kaufman

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/TubeKaufman.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
/-! Compatibility names for x0575's original o157 API.
The proofs now come from gate-accepted library BR3CoarseKaufman. -/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Kaufman

export Submission.Lib.BR3CoarseKaufman.Kaufman
  (common_slope_close pair_card_le dyadic_index dyadic_sum_le
   dyadicConst dyadicConst_nonneg row_le tube_kaufman
   slope_window_cells_le slope_nc_of_levels tube_kaufman_of_cells dyadic_sum_le_range
   segConst segConst_nonneg tube_kaufman_seg two_ends_segment
   tube_kaufman_two_ends slope_nc_mono tube_kaufman_nearfar)

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Kaufman
