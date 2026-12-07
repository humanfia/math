-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part8.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part7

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealFiniteFrostman.div_image, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealNormalization.lean:8-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealFiniteFrostman.div_image := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman.div_image

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_normalized_error, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductNormalizationNumerics.lean:18-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias product_normalized_error := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.product_normalized_error

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_normalized_gain, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductNormalizationNumerics.lean:29-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias product_normalized_gain := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.product_normalized_gain

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_normalized_mesh_upper, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductNormalizationNumerics.lean:6-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias product_normalized_mesh_upper := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.product_normalized_mesh_upper

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ring_scale_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RingNumerics.lean:13-30, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ring_scale_budget := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ring_scale_budget

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.fourProductDifference, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfRatioProjection.lean:8-9, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev fourProductDifference := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.fourProductDifference

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.of_real_sum_left, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RingCoverDichotomy.lean:9-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.of_real_sum_left := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.Covers.of_real_sum_left

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.LargeDenominatorRatios, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseRatioProducts.lean:8-9, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev LargeDenominatorRatios := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.ratio_projection, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseRatioProducts.lean:11-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.ratio_projection := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.Covers.ratio_projection

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.LargeDenominatorRatios.finite, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioDichotomy.lean:7-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias LargeDenominatorRatios.finite := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios.finite

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.LargeDenominatorRatios.zero_one, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RatioDichotomy.lean:18-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias LargeDenominatorRatios.zero_one := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.LargeDenominatorRatios.zero_one

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.half_invariant_dense, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEscape.lean:6-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias half_invariant_dense := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.half_invariant_dense

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_half_escape, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/HalfEscape.lean:39-51, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias exists_half_escape := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.exists_half_escape

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.bounded_large_ratio_dichotomy, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/BoundedRatioDichotomy.lean:6-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias bounded_large_ratio_dichotomy := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.bounded_large_ratio_dichotomy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.IndexedRealFrostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:58-61, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev IndexedRealFrostman := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.IndexedRealFrostman

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.perturbed_grid_frostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseSlopes.lean:6-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias perturbed_grid_frostman := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.perturbed_grid_frostman

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_frostman_slopes_of_dense, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DenseSlopes.lean:51-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias exists_frostman_slopes_of_dense := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.exists_frostman_slopes_of_dense

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cartesianPoint, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianFrostman.lean:9-9, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev cartesianPoint := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cartesianPoint

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.slope_vector_norm, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:12-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias slope_vector_norm := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.slope_vector_norm

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unitSlope, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:9-10, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev unitSlope := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.unitSlope

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unitSlope_one, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:30-31, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias unitSlope_one := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.unitSlope_one

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unitSlope_zero, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeDirections.lean:27-28, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias unitSlope_zero := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.unitSlope_zero

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.unitSlope_linear, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SlopeProjection.lean:7-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.unitSlope_linear := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.Covers.unitSlope_linear

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.IndexedFrostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedDirections.lean:10-13, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev IndexedFrostman := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.IndexedFrostman

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ClosedFiniteFrostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/SeparatedCore.lean:10-12, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev ClosedFiniteFrostman := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.ClosedFiniteFrostman

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ClosedFiniteFrostman.mono_constant, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RadialFrostman.lean:54-58, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ClosedFiniteFrostman.mono_constant := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.mono_constant

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.IndexedFrostman.mono_constant, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/IndexedKaufmanCount.lean:10-14, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias IndexedFrostman.mono_constant := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.IndexedFrostman.mono_constant

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cartesianPoint_coord_dist, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianFrostman.lean:17-24, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias cartesianPoint_coord_dist := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cartesianPoint_coord_dist

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cartesianPoint_injective, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianFrostman.lean:11-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias cartesianPoint_injective := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cartesianPoint_injective

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.cartesian_frostman, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/CartesianFrostman.lean:30-79, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias cartesian_frostman := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.cartesian_frostman

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.energyConstant, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/TruncatedEnergy.lean:66-67, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev energyConstant := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.energyConstant

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.equalPairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Collision.lean:11-12, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev equalPairs := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.equalPairs

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_sq_le_card_mul_equalPairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Collision.lean:14-42, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias card_sq_le_card_mul_equalPairs := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.card_sq_le_card_mul_equalPairs

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.closePairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Collision.lean:44-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev closePairs := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.closePairs

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_sq_le_cover_mul_closePairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/Collision.lean:48-74, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias card_sq_le_cover_mul_closePairs := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.card_sq_le_cover_mul_closePairs

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.closePairs_card_le_of_injective, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/FiberCover.lean:32-47, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias closePairs_card_le_of_injective := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.closePairs_card_le_of_injective

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.projectionEnergy, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionMoment.lean:11-12, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
noncomputable abbrev projectionEnergy := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.projectionEnergy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.projectionEnergy_eq_closePairs, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionMoment.lean:17-21, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias projectionEnergy_eq_closePairs := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.projectionEnergy_eq_closePairs

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.card_sq_le_cover_mul_projectionEnergy, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/FiberCover.lean:49-69, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias card_sq_le_cover_mul_projectionEnergy := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.card_sq_le_cover_mul_projectionEnergy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.exists_weighted_ratio, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/WeightedSelection.lean:8-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias exists_weighted_ratio := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_weighted_ratio

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.projectionEnergy_nonneg, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProjectionMoment.lean:14-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias projectionEnergy_nonneg := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.projectionEnergy_nonneg

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.fiber_gain_of_moment, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/FamilyGain.lean:11-62, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias fiber_gain_of_moment := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.fiber_gain_of_moment

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ClosedFiniteFrostman.filter_closedBall, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/TruncatedEnergy.lean:18-27, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ClosedFiniteFrostman.filter_closedBall := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.ClosedFiniteFrostman.filter_closedBall

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
