-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/Qualification/DeterminantBreadth.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- Adapted from this LOT tree, o265, session x0943, commit 4fa13b3c,
Submission/Obl/k4_staged_weak_breadth_discovery/Broad/Qualification/DeterminantBreadth.lean.
All earlier source attributions below are retained. -/
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Compatibility
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Jets2.Interface
-- Adapted from this LOT tree, o106, branch x0352, commit 1e57792e;
-- source Submission/Obl/k4_isotropic_path_improvement/DeterminantBreadth.lean.
-- Existing source attributions are preserved below; accepted scalar
-- backend modules are imported from o277 rather than copied.

import Submission.Lib.K4DeterminantBreadth

/-!
Compatibility names for the determinant-breadth kernel originally adapted
with attribution from LOT o106/x0358, commit 6bfc742. The kernel is now an
accepted library contribution, so this module imports its proofs.
-/


set_option autoImplicit false

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Breadth

open Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification

export Submission.Lib.K4DeterminantBreadth
  (abs_det_ge_prod_infDist Good image_Iio_castSucc_snoc image_Iio_last_snoc
    good_snoc_iff sum_snoc good_weight det_weight_of_breadth)

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Breadth
