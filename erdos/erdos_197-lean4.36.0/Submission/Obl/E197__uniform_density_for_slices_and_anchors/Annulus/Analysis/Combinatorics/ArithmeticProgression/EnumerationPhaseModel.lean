-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/EnumerationPhaseModel.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.RankLimits

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter _root_.MeasureTheory Set
open Filter MeasureTheory
open scoped Topology

namespace Erdos197

/-- The extracted row model uses the shared phase, Haar measure and ranked law. -/
abbrev EnumerationPhaseModel := Submission.Lib.RankedDilation.Model

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
