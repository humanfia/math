import Submission.Obl.br3_gevrey_unit_population_moment.Packet.Adapter
import Submission.Obl.br3_packet_preliminary_rate
import Submission.Obl.br3_critical_packet_repayment_chains

namespace Submission

open Obl.br3_gevrey_unit_population_moment

/-- The two growth halves give the frozen unit-population moment. -/
theorem br3_gevrey_unit_population_moment : PositiveTransport → UnitPopulationMoment := by
  intro htransport
  apply unit_population_of_half_growth
  apply half_growth_of_raw_chains
  · exact br3_packet_preliminary_rate
  · exact br3_critical_packet_repayment_chains htransport

end Submission
