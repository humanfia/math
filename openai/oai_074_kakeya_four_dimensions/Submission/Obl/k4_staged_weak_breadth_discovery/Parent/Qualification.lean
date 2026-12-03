-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/Qualification.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- The two-tangent scalar-normal qualification kernel is adapted, with
per-file attribution, from this LOT tree o265/x1030 at c13f2967e10c.
The accepted scalar analytic backend is imported throughout. -/
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.NativeQualification
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.FJ.V2HigherJets
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.OriginalScalarNormalWorld

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Jets2

/-- The two-tangent qualification conclusion follows from the checked
higher-jet construction. Its scalar-normal hypotheses remain explicit. -/
theorem nativeQualificationStatement : NativeQualificationStatement :=
  nativeQualificationStatement_of_higherJets
    Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.FJ.V2.v2_higherJetsStatement

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Jets2
