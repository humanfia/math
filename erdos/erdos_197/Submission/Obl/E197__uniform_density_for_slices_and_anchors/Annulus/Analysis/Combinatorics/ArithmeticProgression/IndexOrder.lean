-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/IndexOrder.lean
import Mathlib
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.AnchorComparison
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.Enumeration

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
namespace Erdos197

export Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
  (lt_index_of_progression_of_not_hasMonotoneThreeTermAP)

theorem hasMonotoneThreeTermAP_of_range_eq_Ici {enumeration : ℕ → ℕ} {start : ℕ}
    (hrange : Set.range enumeration = Set.Ici start) : HasMonotoneThreeTermAP enumeration := by
  classical
  have hstart : start ≤ enumeration 0 := by
    have hmem := Set.mem_range_self (f := enumeration) 0
    rwa [hrange] at hmem
  have hnext : enumeration 0 + 1 ∈ Set.range enumeration := by
    rw [hrange]
    change start ≤ enumeration 0 + 1
    omega
  have hexists : ∃ index, enumeration 0 < enumeration index := by
    obtain ⟨index, hindex⟩ := hnext
    exact ⟨index, by omega⟩
  let middle := Nat.find hexists
  have hmiddle : enumeration 0 < enumeration middle := Nat.find_spec hexists
  have hpositive : 0 < middle := by
    apply Nat.pos_of_ne_zero
    intro heq
    exact (Nat.lt_irrefl _) (heq ▸ hmiddle)
  let reflected := enumeration middle + (enumeration middle - enumeration 0)
  have hreflected : reflected ∈ Set.range enumeration := by
    rw [hrange]
    change start ≤ reflected
    dsimp only [reflected]
    omega
  obtain ⟨last, hlast⟩ := hreflected
  have hvalues : enumeration middle < enumeration last := by
    dsimp only [reflected] at hlast
    omega
  have hindex : middle ≤ last := Nat.find_min' hexists (Nat.lt_trans hmiddle hvalues)
  have hstrict : middle < last := Nat.lt_of_le_of_ne hindex (fun heq ↦
    (Nat.lt_irrefl _) (heq ▸ hvalues))
  refine ⟨0, middle, last, hpositive, hstrict, Nat.ne_of_lt (Nat.lt_trans hmiddle hvalues), ?_⟩
  dsimp only [reflected] at hlast
  omega

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
