-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part9.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part8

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
attribute [local simp] Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_bush_line_count.rot_zero Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_one Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.rot_zero
-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.truncatedDistance, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/TruncatedEnergy.lean:12-12, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev truncatedDistance := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.truncatedDistance

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ClosedFiniteFrostman.truncated_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/TruncatedEnergy.lean:29-64, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ClosedFiniteFrostman.truncated_count := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.truncated_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.dyadic_weight_identity, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DiscreteEnergy.lean:10-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias dyadic_weight_identity := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.dyadic_weight_identity

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.sum_rpow_neg_le_of_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DiscreteEnergy.lean:30-95, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias sum_rpow_neg_le_of_count := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.sum_rpow_neg_le_of_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.truncatedDistance_bounds, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/TruncatedEnergy.lean:14-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias truncatedDistance_bounds := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.truncatedDistance_bounds

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ClosedFiniteFrostman.truncated_energy, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/TruncatedEnergy.lean:74-86, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ClosedFiniteFrostman.truncated_energy := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.truncated_energy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.IndexedFrostman.circle_strip_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedDirections.lean:15-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias IndexedFrostman.circle_strip_count := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.IndexedFrostman.circle_strip_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.IndexedFrostman.direction_collision_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedDirections.lean:35-62, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias IndexedFrostman.direction_collision_count := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.IndexedFrostman.direction_collision_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.IndexedFrostman.direction_collision_power, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedDirections.lean:64-83, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias IndexedFrostman.direction_collision_power := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.IndexedFrostman.direction_collision_power

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.sum_indexed_projectionEnergy_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedMoment.lean:11-53, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias sum_indexed_projectionEnergy_le := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.sum_indexed_projectionEnergy_le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.indexed_kaufman_energy_gain, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/FamilyGain.lean:64-75, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias indexed_kaufman_energy_gain := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.indexed_kaufman_energy_gain

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.indexed_kaufman_projection_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedKaufmanCount.lean:16-50, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias indexed_kaufman_projection_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.indexed_kaufman_projection_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cartesian_projection_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianProjection.lean:9-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias cartesian_projection_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cartesian_projection_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.perp_inner, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CircleGeometry.lean:18-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias perp_inner := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp_inner

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.slope_vector_norm_upper, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:16-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias slope_vector_norm_upper := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.slope_vector_norm_upper

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unitSlope_norm, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:23-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias unitSlope_norm := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.unitSlope_norm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.slope_dist_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:33-56, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias slope_dist_le := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.slope_dist_le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.indexedFrostman_unitSlope, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:63-89, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias indexedFrostman_unitSlope := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.indexedFrostman_unitSlope

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.slope_projection_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeProjection.lean:29-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias slope_projection_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.slope_projection_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.dense_slope_projection_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseSlopeProjection.lean:7-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias dense_slope_projection_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.dense_slope_projection_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_difference_mem, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfRatioProjection.lean:11-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias product_difference_mem := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.product_difference_mem

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.half_ratio_numerator, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfRatioNumerator.lean:8-54, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias half_ratio_numerator := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.half_ratio_numerator

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_separated_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Basic.lean:77-123, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias exists_separated_cover := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_separated_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.separated_indexed_card_le_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/LocalSumCover.lean:9-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias separated_indexed_card_le_cover := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.separated_indexed_card_le_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.local_cover_of_sum_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/LocalSumCover.lean:31-79, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias local_cover_of_sum_cover := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.local_cover_of_sum_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.finset_subtype_filter_card, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioGapFrostman.lean:9-12, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias finset_subtype_filter_card := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.finset_subtype_filter_card

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ratio_gap_forces_small_difference, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioExpansion.lean:11-26, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ratio_gap_forces_small_difference := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ratio_gap_forces_small_difference

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.sum_relation_degree, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CommonNeighbors.lean:26-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias sum_relation_degree := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.sum_relation_degree

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.relation_card_le_supported_columns, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioExpansion.lean:28-47, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias relation_card_le_supported_columns := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.relation_card_le_supported_columns

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ratio_gap_cover_bound, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioExpansion.lean:49-98, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ratio_gap_cover_bound := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ratio_gap_cover_bound

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ratio_gap_frostman_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioGapFrostman.lean:14-52, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ratio_gap_frostman_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ratio_gap_frostman_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
