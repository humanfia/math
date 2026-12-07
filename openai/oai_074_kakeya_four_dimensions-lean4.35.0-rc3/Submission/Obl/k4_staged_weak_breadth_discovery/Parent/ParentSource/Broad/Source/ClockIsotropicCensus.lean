-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/ParentSource/Broad/Source/ClockIsotropicCensus.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- Shared clock census accepted by the gate as K4ClockIsotropicSupport
(g00973), adapted from this LOT tree o265/x0943 e0bf23d4. -/
import Submission.Lib.K4ClockIsotropicSupport

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource
export Submission.Lib.K4ClockIsotropicSupport (
  coarsenProductBase product_gridCode_dyadic_base
  clock_isotropic_support_from_joint_census exists_clock_coarsening_steps
  clock_isotropic_support_with_precision_margin)
end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource
