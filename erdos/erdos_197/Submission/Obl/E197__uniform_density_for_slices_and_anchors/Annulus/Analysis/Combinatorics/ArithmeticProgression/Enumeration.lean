-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/Enumeration.lean
import Mathlib
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Empirical
import ChallengeDeps

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
namespace Erdos197

abbrev IsEnumerationPartition := Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.IsEnumerationPartition

theorem IsEnumerationPartition.swap {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) :
    IsEnumerationPartition (fun colour ↦ enumeration (!colour)) := by
  refine ⟨fun colour ↦ hpartition.1 (!colour), ?_, ?_⟩
  · simpa only [Bool.not_false, Bool.not_true] using hpartition.2.1.symm
  · simpa only [Bool.not_false, Bool.not_true, Set.union_comm] using hpartition.2.2

abbrev HasMonotoneThreeTermAP := Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.HasMonotoneThreeTermAP

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
