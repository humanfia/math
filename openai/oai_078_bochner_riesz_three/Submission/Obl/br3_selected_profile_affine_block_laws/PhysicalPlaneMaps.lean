/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalPlaneMaps.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalPlaneMaps.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SortedPhysicalProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.TiedPhysicalProfile
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation
import Submission.Lib.BR3CharacteristicTools.Geometry

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Submission.Lib.BR3CharacteristicTools

def physicalClocks (m : ℝ) : Fin 4 → ℝ := ![0, 1, m, 1 + m]

theorem physical_planeMap (m : ℝ) (q : ℝ × ℝ) :
    planeMap (physicalClocks m) q = matchedAperturePoint m q.1 q.2 := by
  rw [planeMap_eq_snoc]
  congr 1
  funext j
  fin_cases j <;> simp [physicalClocks, matchedApertureDepths]

theorem sorted_planeMap (m : ℝ) (q : ℝ × ℝ) :
    sortedDepthIsometry m (planeMap (matchedClocks m) q) =
      matchedAperturePoint m q.1 q.2 := by
  have hh := matchedPlane_physical_order m q
  rw [← physical_planeMap]
  ext j
  simp only [sortedDepthIsometry_apply, planeMap_eq_snoc]
  exact congrFun hh j

theorem grouped_planeMap (q : ℝ × ℝ) :
    groupedDepth (planeMap tiedClocks q) = matchedAperturePoint 1 q.1 q.2 := by
  ext j
  fin_cases j
  · change planeMap tiedClocks q (Fin.castSucc (0 : Fin 3)) = q.1
    rw [planeMap_castSucc]
    norm_num [tiedClocks]
  · change planeMap tiedClocks q (Fin.castSucc (1 : Fin 3)) = q.1 + q.2
    rw [planeMap_castSucc]
    norm_num [tiedClocks]
  · change planeMap tiedClocks q (Fin.castSucc (1 : Fin 3)) = q.1 + 1 * q.2
    rw [planeMap_castSucc]
    norm_num [tiedClocks]
  · change planeMap tiedClocks q (Fin.castSucc (2 : Fin 3)) = q.1 + (1 + 1) * q.2
    rw [planeMap_castSucc]
    norm_num [tiedClocks]
  · change planeMap tiedClocks q (Fin.last 3) = q.2
    exact planeMap_last tiedClocks q

noncomputable def planePotential (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) (τ : ℝ) :
    (ℝ × ℝ) → ℝ := fun q => g (matchedAperturePoint m q.1 q.2) + τ

theorem planePotential_lipschitz {m : ℝ} {K : NNReal} {g : (Fin 5 → ℝ) → ℝ}
    (hg : LipschitzWith K g) (τ : ℝ) :
    LipschitzWith (K * ‖planeMap (physicalClocks m)‖₊) (planePotential m g τ) := by
  have hh := hg.comp (planeMap (physicalClocks m)).lipschitzWith
  apply LipschitzWith.of_dist_le_mul
  intro q r
  simpa only [planePotential, dist_add_right, ← physical_planeMap, Function.comp_def] using
    hh.dist_le_mul q r

noncomputable def shiftedSortedProfile (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) (τ : ℝ) :
    (Fin 5 → ℝ) → ℝ := fun z => sortedProfile m g z + τ

noncomputable def shiftedGroupedProfile (g : (Fin 5 → ℝ) → ℝ) (τ : ℝ) :
    (Fin 4 → ℝ) → ℝ := fun z => groupedProfile g z + τ

theorem shiftedSortedProfile_lipschitz {m : ℝ} {K : NNReal}
    {g : (Fin 5 → ℝ) → ℝ} (hg : LipschitzWith K g) (τ : ℝ) :
    LipschitzWith K (shiftedSortedProfile m g τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [shiftedSortedProfile, dist_add_right] using
    (sortedProfile_lipschitz hg).dist_le_mul z w

theorem shiftedGroupedProfile_lipschitz {K : NNReal}
    {g : (Fin 5 → ℝ) → ℝ} (hg : LipschitzWith K g) (τ : ℝ) :
    LipschitzWith K (shiftedGroupedProfile g τ) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  simpa only [shiftedGroupedProfile, dist_add_right] using
    (groupedProfile_lipschitz hg).dist_le_mul z w

theorem shiftedSortedProfile_plane (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) (τ : ℝ) (q : ℝ × ℝ) :
    shiftedSortedProfile m g τ (planeMap (matchedClocks m) q) = planePotential m g τ q := by
  simp only [shiftedSortedProfile, sortedProfile, planePotential, sorted_planeMap]

theorem shiftedGroupedProfile_plane (g : (Fin 5 → ℝ) → ℝ) (τ : ℝ) (q : ℝ × ℝ) :
    shiftedGroupedProfile g τ (planeMap tiedClocks q) = planePotential 1 g τ q := by
  simp only [shiftedGroupedProfile, groupedProfile, planePotential, grouped_planeMap]

theorem shiftedSortedProfile_coordinate {m : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds m g) (τ : ℝ) (z : Fin 5 → ℝ) (j : Fin 5) (t : ℝ)
    (hz : z ∈ sortedProfileDomain m) (ht : 0 ≤ t)
    (hzt : z + t • Pi.single j 1 ∈ sortedProfileDomain m) :
    0 ≤ shiftedSortedProfile m g τ (z + t • Pi.single j 1) - shiftedSortedProfile m g τ z ∧
      shiftedSortedProfile m g τ (z + t • Pi.single j 1) - shiftedSortedProfile m g τ z ≤
        matchedCoordinateCapacity m j * t := by
  have hh := sortedProfile_coordinate hg z j t hz ht hzt
  dsimp only [shiftedSortedProfile]
  constructor <;> linarith only [hh.1, hh.2]

theorem shiftedGroupedProfile_coordinate {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds 1 g) (τ : ℝ) (z : Fin 4 → ℝ) (j : Fin 4) (t : ℝ)
    (hz : z ∈ tiedProfileDomain) (ht : 0 ≤ t)
    (hzt : z + t • Pi.single j 1 ∈ tiedProfileDomain) :
    0 ≤ shiftedGroupedProfile g τ (z + t • Pi.single j 1) - shiftedGroupedProfile g τ z ∧
      shiftedGroupedProfile g τ (z + t • Pi.single j 1) - shiftedGroupedProfile g τ z ≤
        tiedCoordinateCapacity j * t := by
  have hh := groupedProfile_coordinate hg z j t hz ht hzt
  dsimp only [shiftedGroupedProfile]
  constructor <;> linarith only [hh.1, hh.2]

theorem shiftedSortedProfile_mixed {m : ℝ} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds m g) (τ : ℝ) (z : Fin 5 → ℝ) (j k : Fin 5) (t s : ℝ)
    (hjk : j ≠ k) (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : z ∈ sortedProfileDomain m)
    (hzt : z + t • Pi.single j 1 ∈ sortedProfileDomain m)
    (hzs : z + s • Pi.single k 1 ∈ sortedProfileDomain m)
    (hzts : z + t • Pi.single j 1 + s • Pi.single k 1 ∈ sortedProfileDomain m) :
    shiftedSortedProfile m g τ (z + t • Pi.single j 1 + s • Pi.single k 1) -
      shiftedSortedProfile m g τ (z + t • Pi.single j 1) -
      shiftedSortedProfile m g τ (z + s • Pi.single k 1) + shiftedSortedProfile m g τ z ≤ 0 := by
  have hh := sortedProfile_mixed hg z j k t s hjk ht hs hz hzt hzs hzts
  dsimp only [shiftedSortedProfile]
  linarith only [hh]

theorem shiftedGroupedProfile_mixed {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds 1 g) (τ : ℝ) (z : Fin 4 → ℝ) (j k : Fin 4) (t s : ℝ)
    (hjk : j ≠ k) (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : z ∈ tiedProfileDomain)
    (hzt : z + t • Pi.single j 1 ∈ tiedProfileDomain)
    (hzs : z + s • Pi.single k 1 ∈ tiedProfileDomain)
    (hzts : z + t • Pi.single j 1 + s • Pi.single k 1 ∈ tiedProfileDomain) :
    shiftedGroupedProfile g τ (z + t • Pi.single j 1 + s • Pi.single k 1) -
      shiftedGroupedProfile g τ (z + t • Pi.single j 1) -
      shiftedGroupedProfile g τ (z + s • Pi.single k 1) + shiftedGroupedProfile g τ z ≤ 0 := by
  have hh := groupedProfile_mixed hg z j k t s hjk ht hs hz hzt hzs hzts
  dsimp only [shiftedGroupedProfile]
  linarith only [hh]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
