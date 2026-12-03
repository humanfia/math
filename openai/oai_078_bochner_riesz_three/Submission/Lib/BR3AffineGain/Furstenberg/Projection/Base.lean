-- Packaged from this workspace: origin/x0093-furstenberg_lib, commit 89bf2c55017a, Submission/Lib/BR3Furstenberg/Projection/Base.lean.
import Submission.Lib.BR3ScalarExpansion

/-! Predicate aliases keep the additional lemmas under this obligation.
All scalar algebra and counting proofs are imported from the base module. -/

namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products
noncomputable abbrev Covers := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.Covers
noncomputable abbrev CoverLower := @Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.CoverLower
end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_nonconcentrated_dot_products

namespace Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
noncomputable abbrev RealFiniteFrostman := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealFiniteFrostman
noncomputable abbrev RealCoverBound := @Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.RealCoverBound
end Submission.Lib.BR3AffineGain.Furstenberg.Projection.wz_square_frostman_graph_projection.SP
