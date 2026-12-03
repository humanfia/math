-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/DeterministicSampling.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Lib.BR3UnseparatedSampling

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/DeterministicSampling.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

-- These proofs were developed here and promoted to accepted lib by g00428.
export Submission.Lib.BR3UnseparatedSampling
  (nested_real_quota_selection dyadic_power_quota_selection
    power_quotas_open_ball power_quotas_closed_ball
    unseparated_frostman_selection separated_frostman_selection)

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
