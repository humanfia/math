import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Gauge
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.GaugeStatements

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow

universe u v w

/-- Checked glue for the two closed candidate child statements. It keeps both
missing mathematical results as explicit premises. -/
theorem closed_gauge_assembly
    (hsolve : GaugedExistenceStatement.{u, v, w})
    (hremove : GaugeRemovalStatement.{u, v, w}) : ShortTimeStatement.{u, v, w} := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hg₀
  exact short_time_of_gauged_existence_and_removal g₀ (hsolve g₀ hg₀) hremove

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
