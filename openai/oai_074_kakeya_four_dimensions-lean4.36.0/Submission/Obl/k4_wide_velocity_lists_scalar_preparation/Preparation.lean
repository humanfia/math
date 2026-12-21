import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.PoolFinal
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.AssemblyCore

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter

/-- Original-history palette pooling and original joint-cap integration
produce a fully admissible normalized Scalar input. -/
theorem preparation (α : Type) [MeasurableSpace α] (cfg : Data α)
    (h : Data.Valid cfg) (hd : Data.Diameter cfg) (hlists : Data.VelocityLists cfg) :
    Data.ScalarReadiness cfg := by
  obtain ⟨r, v, m, hr, hv, hvr, hm, hmU, hme, frames⟩ := hlists
  exact Data.scalarReadiness_of_pooling h hr hv hm hmU frames
    (Data.pooling h hd hr hv hm hmU)

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
