-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankLabel.lean
import Mathlib
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.RankLabelLimits
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.EnumerationPhaseModel
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Probability.Distributions.Exponential

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.MeasureTheory Set
open MeasureTheory
open scoped ENNReal

namespace Erdos197

abbrev RankLabel := Submission.Lib.RankedDilation.Label

scoped instance : Countable RankLabel := Function.Injective.countable
  (f := fun l : RankLabel ↦ (l.colour, l.realLower, l.realUpper, l.rankLower, l.rankUpper)) (by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    simpa only [Prod.mk.injEq, Submission.Lib.RankedDilation.Label.mk.injEq] using h)

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
