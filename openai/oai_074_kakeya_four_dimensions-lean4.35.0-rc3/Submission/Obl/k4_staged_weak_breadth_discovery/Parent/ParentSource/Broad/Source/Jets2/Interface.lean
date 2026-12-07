-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
-- Ported from this LOT tree (oai_074): obligation o287 k4_physical_parent_potential_source,
-- file Submission/Obl/k4_physical_parent_potential_source/ParentSource/Broad/Source/Jets2/Interface.lean on the union of branches x1035 7054b970, x1065 bf5af759, x1066 90ebad49, x1037 47d17da5
-- (x1082, 2026-10-22); namespace Submission.Obl.k4_physical_parent_potential_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery.Parent. Per-file credits below are the original authors'.
/- The source geometry and qualification layers use the same scalar-normal
interface. Import its checked implementation once, preserving the source
namespace as a compatibility export. The original interface is attributed
in Qualification/Jets2/Interface.lean. -/
import Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Jets2.Interface

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Broad.Source.Jets2

export Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification.Jets2 (
  zx zy zv zS zR zpos dyadicBlock InCube ScalarNormal JetFit HigherJetsStatement)

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.ParentSource.Broad.Source.Jets2
