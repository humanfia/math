-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Bush/Part10.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part9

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
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.localized_half_escape_sum_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/LocalizedRatioExpansion.lean:10-76, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias localized_half_escape_sum_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.localized_half_escape_sum_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ring_cover_dichotomy, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RingCoverDichotomy.lean:18-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ring_cover_dichotomy := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ring_cover_dichotomy

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ring_ratio_scale, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RingNumerics.lean:6-11, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ring_ratio_scale := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ring_ratio_scale

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ring_dense_power_gain, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RingNumerics.lean:67-116, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ring_dense_power_gain := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ring_dense_power_gain

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ring_sparse_power_gain, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RingNumerics.lean:32-65, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ring_sparse_power_gain := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ring_sparse_power_gain

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.discretized_ring_growth, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/DiscretizedRingGrowth.lean:10-49, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias discretized_ring_growth := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.discretized_ring_growth

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.nine_scale_power_lower, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumNumerics.lean:29-45, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias nine_scale_power_lower := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.nine_scale_power_lower

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ninth_power_growth, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumNumerics.lean:47-85, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ninth_power_growth := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ninth_power_growth

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.grid_sum_card_le, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealPlunnecke.lean:9-25, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias grid_sum_card_le := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.grid_sum_card_le

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_plunnecke_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealPlunnecke.lean:27-51, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_plunnecke_cover := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_plunnecke_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_plunnecke_nine, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealPlunnecke.lean:53-66, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_plunnecke_nine := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_plunnecke_nine

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.four_product_difference_eq, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumContainment.lean:8-15, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias four_product_difference_eq := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.four_product_difference_eq

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.ring_expression_subset_nine_products, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumContainment.lean:17-32, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias ring_expression_subset_nine_products := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.ring_expression_subset_nine_products

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.scaled_error_budget, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumNumerics.lean:6-16, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias scaled_error_budget := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.scaled_error_budget

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.unit_product_sum_growth, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/UnitProductSumGrowth.lean:12-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A sum of two products expands a nonconcentrated set containing one.
No separation assumption on `A` is required. -/
theorem unit_product_sum_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, (1 : ℝ) ∈ A → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A →
          Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-σ - gain)) := by
  exact Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.general_unit_product_sum_growth
    ε (1 / 2) hε (by norm_num)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_sum_growth, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ProductSumGrowth.lean:10-78, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP
open scoped Pointwise
open Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products hiding Covers CoverLower Plane perp perp_inner perp_norm
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP hiding RealFiniteFrostman
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products hiding Covers CoverLower
open Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP hiding RectangleFrostman RealFiniteFrostman
open scoped Classical

/-- A sum of two products has a uniform power gain for a nonconcentrated
subset of the unit interval with exponent between one half and `1-ε`. -/
theorem product_sum_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ η gain δ₀ : ℝ, 0 < η ∧ 0 < gain ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ C : ℝ, 0 < δ → δ ≤ δ₀ → 1 / 2 ≤ σ → σ ≤ 1 - ε →
        1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A : Finset ℝ, A.Nonempty → (∀ a ∈ A, a ∈ Set.Icc (0 : ℝ) 1) →
          Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A →
          Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower δ (↑(A * A + A * A) : Set ℝ) (δ ^ (-σ - gain)) := by
  exact Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.general_product_sum_growth
    ε (1 / 2) hε (by norm_num)

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realScalarImage_one, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:35-37, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias realScalarImage_one := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage_one

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.SmallScalarProjection.self_sum, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarSelfSum.lean:8-34, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias SmallScalarProjection.self_sum := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection.self_sum

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.SmallScalarProjection.weaken, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarFamilyCover.lean:9-11, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias SmallScalarProjection.weaken := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection.weaken

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.real_union, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:21-29, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.real_union := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.Covers.real_union

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.RealCoverBound.union, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCoverAlgebra.lean:31-40, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias RealCoverBound.union := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound.union

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_closedBall_nine_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCover.lean:37-46, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_closedBall_nine_cover := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.real_closedBall_nine_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.Covers.refine_nine, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealCover.lean:58-61, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias Covers.refine_nine := Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers.refine_nine

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.mixed_plunnecke_cover, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/MixedPlunnecke.lean:28-52, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias mixed_plunnecke_cover := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.mixed_plunnecke_cover

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.mixed_plunnecke_nine, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/MixedPlunnecke.lean:54-80, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias mixed_plunnecke_nine := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.mixed_plunnecke_nine

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.SmallScalarProjection.add, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:72-102, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias SmallScalarProjection.add := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection.add

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.realScalarImage_mul, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:30-33, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias realScalarImage_mul := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.realScalarImage_mul

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.SmallScalarProjection.mul, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarAlgebra.lean:39-70, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias SmallScalarProjection.mul := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.SmallScalarProjection.mul

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.product_sum_scalar_small, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarFamilyCover.lean:58-80, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias product_sum_scalar_small := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.product_sum_scalar_small

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.real_separated_affine_window, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/RealSeparatedCounts.lean:42-61, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias real_separated_affine_window := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.real_separated_affine_window

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP


-- Inlined from LOT tree wang_zahl_kakeya_dimH (another tree's accepted result):
--   Submission.Obl.wz_furstenberg_katz_tao_half.SP.far_scalar_collision_count, obligation o213, Submission/Obl/wz_furstenberg_katz_tao_half/SP/ScalarCollisionCounts.lean:88-97, lib da2150fe199f.
--   Where its file says its code came from (keep this with it):
--     Ported from session x0272 (o103 repository, branch x0272, commit 05f6197); namespace renamed to `SP`.
namespace Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

-- Reuse the accepted declaration; no copied proof is needed here.
alias far_scalar_collision_count := Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.far_scalar_collision_count

end Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half.SP

end WZAdaptation
