/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/GroupedCoordinateMasks.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.GroupedBlockBlowup
import Submission.Obl.br3_selected_profile_affine_block_laws.SubsetCoordinateGrid

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open scoped Classical

def blockCoordinateGroups : Fin 3 → Finset (Fin 4) := ![{0}, {1, 2}, {3}]

def blockCoordinateGroupOf : Fin 4 → Fin 3 := ![0, 1, 1, 2]

theorem mem_blockCoordinateGroupOf (k : Fin 4) : k ∈ blockCoordinateGroups (blockCoordinateGroupOf k) := by
  fin_cases k <;> norm_num [blockCoordinateGroups, blockCoordinateGroupOf]

theorem groupedBlockDepth_single (j : Fin 3) (α : ℝ) (k : Fin 4) :
    groupedBlockDepth (Pi.single j α) k = if k ∈ blockCoordinateGroups j then α else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [groupedBlockDepth, blockCoordinateGroups, Pi.single_apply]

theorem groupedBlockDepth_single_mem_Icc (j : Fin 3) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin 4) : groupedBlockDepth (Pi.single j α) k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [groupedBlockDepth_single]
  split_ifs
  · exact hα
  · exact ⟨le_rfl, zero_le_one⟩

/-- The three joint group observations recover the full four-coordinate
grid exactly. In particular the two middle coordinates are never split. -/
theorem subsetSelectedGrid_groups_eq_iff {Ω : Type*} (ρ : ℝ) (Q : Ω → Fin 4 → ℝ) (ω ω' : Ω) :
    (fun j => subsetSelectedGrid ρ Q (blockCoordinateGroups j) ω') =
        (fun j => subsetSelectedGrid ρ Q (blockCoordinateGroups j) ω) ↔
      (fun k => (⌊Q ω' k / ρ⌋ : ℤ)) = (fun k => (⌊Q ω k / ρ⌋ : ℤ)) := by
  constructor
  · intro h
    funext k
    have hk := congrFun (congrFun h (blockCoordinateGroupOf k)) k
    simpa only [subsetSelectedGrid, mem_blockCoordinateGroupOf, ite_true] using hk
  · intro h
    funext j k
    by_cases hk : k ∈ blockCoordinateGroups j
    · simp only [subsetSelectedGrid, hk, ite_true]
      exact congrFun h k
    · simp only [subsetSelectedGrid, hk, ite_false]

theorem matchedCanonicalPrefix_group {Ω : Type*} [Fintype Ω]
    (ε m i v w h α : ℝ) (time normal : Ω → ℝ) (V A : Ω → ℂ) (j : Fin 3) :
    matchedCanonicalPrefix ε (ε ^ h) m i v w h time normal V A id
      (groupedBlockDepth (Pi.single j α)) =
      subsetMixedGrid (ε ^ (h * α))
        (matchedBlockCanonicalData ε (ε ^ h) m i v w time normal V A) (blockCoordinateGroups j) := by
  funext ω k
  simp only [matchedCanonicalPrefix, id_eq, groupedBlockDepth_single, subsetMixedGrid]
  by_cases hk : k ∈ blockCoordinateGroups j <;>
    simp only [hk, ite_true, ite_false, mul_zero, Real.rpow_zero, div_one]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
