-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
/- o265 from the per-sample producer alone (session x1088).

`Source.Skeleton.relRowCoreNat_of_sample` turns `SampleProducer` into x1080's
`RelRowCoreNatSourceAssertion`; `O204/Tangent/Accepted.lean` turns that, with the accepted o288
and o295, into `StagedWeakAssertion`, definitionally o265's frozen statement. -/
import Submission.Obl.k4_staged_weak_breadth_discovery.Source.Skeleton
import Submission.Obl.k4_staged_weak_breadth_discovery.Source.Glue
import Submission.Obl.k4_staged_weak_breadth_discovery.O204.Tangent.Accepted

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Source

/-- **o265 from the per-sample producer.** -/
theorem staged_of_sampleProducer (tune : Tuning) (hS : SampleProducer tune) :
    O204.Split.StagedWeakAssertion :=
  O204.Tangent.staged_of_rel_row_core_nat (relRowCoreNat_of_sample tune hS)

/-- **o265 from the per-sample stages** (`Source.Stages.StagesProducer`): root survivors, then
the cap, state, row and qualification clauses at every dense child. -/
theorem staged_of_stagesProducer (tune : Tuning) (hS : StagesProducer tune) :
    O204.Split.StagedWeakAssertion :=
  staged_of_sampleProducer tune (sampleProducer_of_stages tune hS)

end Submission.Obl.k4_staged_weak_breadth_discovery.Source
