-- Source in the supplied problem: Submission/Erdos197/Analysis/MeasureTheory/Measure/WithDensity.lean

import Mathlib
namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

open _root_.MeasureTheory

theorem map_withDensity_comp {Source Target : Type*}
    [MeasurableSpace Source] [MeasurableSpace Target]
    (measure : Measure Source) {map : Source → Target} (hmap : Measurable map)
    {density : Target → ℝ≥0∞} (hdensity : Measurable density) :
    Measure.map map (measure.withDensity (density ∘ map)) =
      (Measure.map map measure).withDensity density := by
  ext1 region hregion
  rw [Measure.map_apply hmap hregion, withDensity_apply _ (hmap hregion),
    withDensity_apply _ hregion, ← lintegral_indicator hregion,
    lintegral_map (hdensity.indicator hregion) hmap, ← lintegral_indicator (hmap hregion)]
  congr 1


end MeasureTheory

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
