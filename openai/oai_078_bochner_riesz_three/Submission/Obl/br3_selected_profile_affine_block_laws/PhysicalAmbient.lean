/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PhysicalAmbient.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PhysicalAmbient.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.AnalyticAdapters
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalPlaneMaps
import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalXIncrement

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Set MeasureTheory Filter
open scoped Topology
open AnalyticCertificate Submission.Lib.BR3CharacteristicTools

noncomputable def physicalDataOrder (m : ℝ) : Equiv.Perm (Fin 4) :=
  if m < 1 then Equiv.swap 1 2 else Equiv.refl _

theorem physicalDataOrder_first (m : ℝ) : physicalDataOrder m 0 = 0 := by
  by_cases h : m < 1 <;> simp [physicalDataOrder, h, Equiv.swap_apply_def]

theorem physicalDataOrder_last (m : ℝ) : physicalDataOrder m 3 = 3 := by
  by_cases h : m < 1 <;> simp [physicalDataOrder, h, Equiv.swap_apply_def]

noncomputable abbrev sortedClockSetting (m : ℝ) (hm : 0 < m) (hne : m ≠ 1) : ClockSetting m :=
  ClockSetting.ofData hm 4 (by decide) (matchedClocks m) (matchedClocks_strictMono hm hne)
    matchedFaces matchedFaces_order (matchedCoordinateCapacity m)
    (by intro j; fin_cases j <;> norm_num [matchedCoordinateCapacity, Fin.snoc] <;> linarith only [hm])
    (physicalDataOrder m) (fun _ => 1)
    (by
      intro j
      by_cases h : m < 1
      · fin_cases j <;> norm_num [physicalDataOrder, h, Equiv.swap_apply_def, matchedClocks,
          matchedCoordinateCapacity, Fin.snoc, min_eq_right h.le, max_eq_left h.le, certClock]
      · fin_cases j <;> norm_num [physicalDataOrder, h, matchedClocks,
          matchedCoordinateCapacity, Fin.snoc, min_eq_left (le_of_not_gt h),
          max_eq_right (le_of_not_gt h), certClock])
    (by
      classical
      intro k
      simpa using Equiv.sum_comp (physicalDataOrder m) (fun j => if j = k then (1 : ℝ) else 0)) rfl rfl

noncomputable abbrev tiedClockSetting : ClockSetting 1 :=
  ClockSetting.ofData (by norm_num) 3 (by decide) tiedClocks tiedClocks_strictMono
    tiedFaces tiedFaces_order tiedCoordinateCapacity
    (by intro j; fin_cases j <;> norm_num [tiedCoordinateCapacity])
    ![0, 1, 1, 2] ![1, 1 / 2, 1 / 2, 1]
    (by intro j; fin_cases j <;> norm_num [tiedClocks, tiedCoordinateCapacity, certClock])
    (by intro k; fin_cases k <;> norm_num [Fin.sum_univ_succ]) rfl rfl

/-- A sorted or grouped presentation of the same physical profile.
Both its plane values and its X increments retain their exact physical
meaning; the original four data coordinates remain available. -/
structure AmbientPresentation (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) (τ : ℝ) where
  σ : ClockSetting m
  K : NNReal
  f : (Fin (σ.n + 1) → ℝ) → ℝ
  lip : LipschitzWith K f
  inc : ∀ z j t, z ∈ σ.domain → 0 ≤ t → z + t • Pi.single j 1 ∈ σ.domain →
    0 ≤ f (z + t • Pi.single j 1) - f z ∧
      f (z + t • Pi.single j 1) - f z ≤ σ.d j * t
  mix : ∀ z j k (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ σ.domain →
    z + t • Pi.single j 1 ∈ σ.domain → z + s • Pi.single k 1 ∈ σ.domain →
    z + t • Pi.single j 1 + s • Pi.single k 1 ∈ σ.domain →
    f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
      f (z + s • Pi.single k 1) + f z ≤ 0
  plane_eq : ∀ q, f (σ.plane q) = planePotential m g τ q
  X_eq : ∀ q t, f (σ.plane q + t • Pi.single (σ.ι 0).castSucc 1) - f (σ.plane q) =
    incrementX g (matchedAperturePoint m q.1 q.2) t

noncomputable def sortedAmbientPresentation {m : ℝ} {K : NNReal}
    {g : (Fin 5 → ℝ) → ℝ} (hm : 0 < m) (hne : m ≠ 1)
    (hg : MatchedProfileBounds m g) (hglip : LipschitzWith K g) (τ : ℝ) :
    AmbientPresentation m g τ where
  σ := sortedClockSetting m hm hne
  K := K
  f := shiftedSortedProfile m g τ
  lip := shiftedSortedProfile_lipschitz hglip τ
  inc := shiftedSortedProfile_coordinate hg τ
  mix := shiftedSortedProfile_mixed hg τ
  plane_eq := by
    intro q
    change shiftedSortedProfile m g τ (Fin.snoc (fun j => q.1 + matchedClocks m j * q.2) q.2) = _
    rw [← planeMap_eq_snoc]
    exact shiftedSortedProfile_plane m g τ q
  X_eq := by
    intro q t
    change shiftedSortedProfile m g τ
      ((Fin.snoc (fun j => q.1 + matchedClocks m j * q.2) q.2 : Fin 5 → ℝ) +
        t • Pi.single ((physicalDataOrder m 0).castSucc : Fin 5) 1) -
      shiftedSortedProfile m g τ (Fin.snoc (fun j => q.1 + matchedClocks m j * q.2) q.2) = _
    rw [physicalDataOrder_first]
    rw [← planeMap_eq_snoc]
    simp only [shiftedSortedProfile, sortedProfile, incrementX]
    have hh : matchedMiddleOrder m 0 = 0 := by
      by_cases h : m < 1 <;> simp [matchedMiddleOrder, h, Equiv.swap_apply_def]
    rw [sortedDepth_add_single, sorted_planeMap]
    simp only [Fin.castSucc_zero, hh]
    ring

noncomputable def tiedAmbientPresentation {K : NNReal} {g : (Fin 5 → ℝ) → ℝ}
    (hg : MatchedProfileBounds 1 g) (hglip : LipschitzWith K g) (τ : ℝ) :
    AmbientPresentation 1 g τ where
  σ := tiedClockSetting
  K := K
  f := shiftedGroupedProfile g τ
  lip := shiftedGroupedProfile_lipschitz hglip τ
  inc := shiftedGroupedProfile_coordinate hg τ
  mix := shiftedGroupedProfile_mixed hg τ
  plane_eq := by
    intro q
    change shiftedGroupedProfile g τ (Fin.snoc (fun j => q.1 + tiedClocks j * q.2) q.2) = _
    rw [← planeMap_eq_snoc]
    exact shiftedGroupedProfile_plane g τ q
  X_eq := by
    intro q t
    change shiftedGroupedProfile g τ
      ((Fin.snoc (fun j => q.1 + tiedClocks j * q.2) q.2 : Fin 4 → ℝ) +
        t • Pi.single (0 : Fin 4) 1) -
      shiftedGroupedProfile g τ (Fin.snoc (fun j => q.1 + tiedClocks j * q.2) q.2) = _
    rw [← planeMap_eq_snoc]
    simp only [shiftedGroupedProfile, groupedProfile, incrementX]
    rw [groupedDepth_add_single _ 0 t (by decide), grouped_planeMap]
    norm_num [tiedSingleIndex]

noncomputable def physicalAmbientPresentation {m : ℝ} {K : NNReal}
    {g : (Fin 5 → ℝ) → ℝ} (hm : 0 < m)
    (hg : MatchedProfileBounds m g) (hglip : LipschitzWith K g) (τ : ℝ) :
    AmbientPresentation m g τ := by
  by_cases h : m = 1
  · subst m
    exact tiedAmbientPresentation hg hglip τ
  · exact sortedAmbientPresentation hm h hg hglip τ

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
