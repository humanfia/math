/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SortedPhysicalProfile.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/SortedPhysicalProfile.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedClocks
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedProfileLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Set

namespace PhysicalProfile

noncomputable def sortedDepthIsometry (m : ℝ) : (Fin 5 → ℝ) ≃ᵢ (Fin 5 → ℝ) :=
  IsometryEquiv.piCongrLeft' (Y := fun _ : Fin 5 => ℝ) (matchedMiddleOrder m).symm

theorem sortedDepthIsometry_apply (m : ℝ) (z : Fin 5 → ℝ) (j : Fin 5) :
    sortedDepthIsometry m z j = z (matchedMiddleOrder m j) := rfl

noncomputable def sortedProfile (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) : (Fin 5 → ℝ) → ℝ :=
  fun z => g (sortedDepthIsometry m z)

def sortedProfileCone (m : ℝ) : Set (Fin 5 → ℝ) :=
  {z | ∀ j k : Fin 4, (j, k) ∈ matchedFaces →
    z k.castSucc - z j.castSucc ≤ (matchedClocks m k - matchedClocks m j) * z (Fin.last 4)}

def sortedProfileDomain (m : ℝ) : Set (Fin 5 → ℝ) :=
  {z | z ∈ sortedProfileCone m ∧ z (Fin.last 4) ∈ Ioo (0 : ℝ) 1}

theorem sortedProfile_lipschitz {m : ℝ} {K : NNReal} {g : (Fin 5 → ℝ) → ℝ}
    (hg : LipschitzWith K g) : LipschitzWith K (sortedProfile m g) := by
  change LipschitzWith K (fun z => g (sortedDepthIsometry m z))
  simpa only [mul_one, Function.comp_def] using
    hg.comp (sortedDepthIsometry m).isometry.lipschitzWith

theorem sortedDepth_add_single (m : ℝ) (z : Fin 5 → ℝ) (j : Fin 5) (t : ℝ) :
    sortedDepthIsometry m (z + t • Pi.single j 1) =
      sortedDepthIsometry m z + t • Pi.single (matchedMiddleOrder m j) 1 := by
  by_cases h : m < 1
  · ext k
    fin_cases j <;> fin_cases k <;>
      simp [sortedDepthIsometry_apply, matchedMiddleOrder, h, Equiv.swap_apply_def, Pi.single_apply]
  · ext k
    simp [sortedDepthIsometry_apply, matchedMiddleOrder, h, Pi.single_apply]

theorem sorted_capacity (m : ℝ) (j : Fin 5) :
    matchedCoordinateCapacity m (matchedMiddleOrder m j) = matchedCoordinateCapacity m j := by
  by_cases h : m < 1 <;> fin_cases j <;>
    norm_num [matchedCoordinateCapacity, matchedMiddleOrder, h, Equiv.swap_apply_def, Fin.snoc]

/-- The sorted characteristic cone maps to the actual physical diamond.
This is exactly the middle-coordinate exchange needed when m<1. -/
theorem sortedDepth_mem_domain {m : ℝ} {z : Fin 5 → ℝ} (hz : z ∈ sortedProfileDomain m) :
    sortedDepthIsometry m z ∈ matchedProfileDomain m := by
  have h01 := hz.1 0 1 (by norm_num [matchedFaces])
  have h02 := hz.1 0 2 (by norm_num [matchedFaces])
  have h13 := hz.1 1 3 (by norm_num [matchedFaces])
  have h23 := hz.1 2 3 (by norm_num [matchedFaces])
  change 0 ≤ sortedDepthIsometry m z (Fin.last 4) ∧
    sortedDepthIsometry m z 1 - sortedDepthIsometry m z 0 ≤ sortedDepthIsometry m z (Fin.last 4) ∧
    sortedDepthIsometry m z 2 - sortedDepthIsometry m z 0 ≤ m * sortedDepthIsometry m z (Fin.last 4) ∧
    sortedDepthIsometry m z 3 - sortedDepthIsometry m z 2 ≤ sortedDepthIsometry m z (Fin.last 4) ∧
    sortedDepthIsometry m z 3 - sortedDepthIsometry m z 1 ≤ m * sortedDepthIsometry m z (Fin.last 4)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [sortedDepthIsometry_apply, matchedMiddleOrder_label]
    exact hz.2.1.le
  all_goals
    by_cases h : m < 1
    · norm_num [sortedDepthIsometry_apply, matchedMiddleOrder, h, Equiv.swap_apply_def,
        matchedClocks, min_eq_right h.le, max_eq_left h.le] at h01 h02 h13 h23 ⊢
      linarith only [h01, h02, h13, h23]
    · have hm : 1 ≤ m := le_of_not_gt h
      norm_num [sortedDepthIsometry_apply, matchedMiddleOrder, h, matchedClocks,
        min_eq_left hm, max_eq_right hm] at h01 h02 h13 h23 ⊢
      linarith only [h01, h02, h13, h23]

theorem sortedProfile_coordinate {m : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds m g) (z : Fin 5 → ℝ) (j : Fin 5) (t : ℝ)
    (hz : z ∈ sortedProfileDomain m) (ht : 0 ≤ t)
    (hzt : z + t • Pi.single j 1 ∈ sortedProfileDomain m) :
    0 ≤ sortedProfile m g (z + t • Pi.single j 1) - sortedProfile m g z ∧
      sortedProfile m g (z + t • Pi.single j 1) - sortedProfile m g z ≤ matchedCoordinateCapacity m j * t := by
  have hzt' : sortedDepthIsometry m z + t • Pi.single (matchedMiddleOrder m j) 1 ∈ matchedProfileDomain m := by
    rw [← sortedDepth_add_single]
    exact sortedDepth_mem_domain hzt
  have hh := hg.coordinate (sortedDepthIsometry m z) (matchedMiddleOrder m j) t
    (sortedDepth_mem_domain hz) ht hzt'
  rw [← sortedDepth_add_single, sorted_capacity] at hh
  exact hh

theorem sortedProfile_mixed {m : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds m g) (z : Fin 5 → ℝ) (j k : Fin 5) (t s : ℝ)
    (hjk : j ≠ k) (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : z ∈ sortedProfileDomain m)
    (hzt : z + t • Pi.single j 1 ∈ sortedProfileDomain m)
    (hzs : z + s • Pi.single k 1 ∈ sortedProfileDomain m)
    (hzts : z + t • Pi.single j 1 + s • Pi.single k 1 ∈ sortedProfileDomain m) :
    sortedProfile m g (z + t • Pi.single j 1 + s • Pi.single k 1) -
      sortedProfile m g (z + t • Pi.single j 1) -
      sortedProfile m g (z + s • Pi.single k 1) + sortedProfile m g z ≤ 0 := by
  have hzt' := sortedDepth_mem_domain hzt
  have hzs' := sortedDepth_mem_domain hzs
  have hzts' := sortedDepth_mem_domain hzts
  rw [sortedDepth_add_single] at hzt' hzs'
  rw [sortedDepth_add_single, sortedDepth_add_single] at hzts'
  have hh := hg.mixed (sortedDepthIsometry m z) (matchedMiddleOrder m j) (matchedMiddleOrder m k)
    t s (fun h => hjk ((matchedMiddleOrder m).injective h)) ht hs (sortedDepth_mem_domain hz) hzt' hzs' hzts'
  simp only [← sortedDepth_add_single] at hh
  exact hh

end PhysicalProfile

end Submission.Obl.br3_selected_profile_affine_block_laws
