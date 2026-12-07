-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/NormalChart.lean.
-- Original source attributions are retained below.
import Submission.Lib.BR3AffineGain.Affine.NormalChart
import Submission.Lib.BR3Incidence

/-! Compatibility names for the gate-accepted BR3AffineGain library (g00345). -/

namespace Submission.Obl.br3_rw_epsilon_gain.NormalChart

noncomputable abbrev rawNormal := @Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal
noncomputable abbrev normal := @Submission.Lib.BR3AffineGain.Affine.NormalChart.normal
alias rawNormal_zero := Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_zero
alias rawNormal_one := Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_one
alias rawNormal_norm_ge_one := Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_norm_ge_one
alias rawNormal_ne_zero := Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_ne_zero
alias rawNormal_norm_le := Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_norm_le
alias norm_normal := Submission.Lib.BR3AffineGain.Affine.NormalChart.norm_normal
alias normal_zero := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_zero
alias normal_one := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one
alias normal_one_pos := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one_pos
alias normal_one_ge_half := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_one_ge_half
alias coord_sub_le_dist := Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist
alias rawNormal_dist := Submission.Lib.BR3AffineGain.Affine.NormalChart.rawNormal_dist
alias inner_normal := Submission.Lib.BR3AffineGain.Affine.NormalChart.inner_normal
alias slope_identity := Submission.Lib.BR3AffineGain.Affine.NormalChart.slope_identity
alias slope_sub_bound := Submission.Lib.BR3AffineGain.Affine.NormalChart.slope_sub_bound
alias normal_dist_le := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_dist_le
alias normal_dist_neg_ge_one := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_dist_neg_ge_one
alias common_line_offset := Submission.Lib.BR3AffineGain.Affine.NormalChart.common_line_offset
alias line_assignment_injective := Submission.Lib.BR3AffineGain.Affine.NormalChart.line_assignment_injective
alias card_le_line_union := Submission.Lib.BR3AffineGain.Affine.NormalChart.card_le_line_union
alias exists_separated_image_net := Submission.Lib.BR3AffineGain.Affine.NormalChart.exists_separated_image_net
alias incident_line_dist_le := Submission.Lib.BR3AffineGain.Affine.NormalChart.incident_line_dist_le
alias normal_net_cover := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_net_cover
alias normal_net_card_lower := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_net_card_lower
alias normal_preimage_count_le := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_preimage_count_le
alias normal_image_count_le := Submission.Lib.BR3AffineGain.Affine.NormalChart.normal_image_count_le
alias image_injOn_of_separated := Submission.Lib.BR3AffineGain.Affine.NormalChart.image_injOn_of_separated
alias exists_normal_net := Submission.Lib.BR3AffineGain.Affine.NormalChart.exists_normal_net

end Submission.Obl.br3_rw_epsilon_gain.NormalChart
