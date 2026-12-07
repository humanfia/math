/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SortedBlockBlowup.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalAmbient
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockProfileIncrement
import Submission.Obl.br3_selected_profile_affine_block_laws.BlowupConeLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology Set AnalyticCertificate
open Submission.Lib.BR3CharacteristicTools

/-- Express a physical data displacement in the sorted clock order. -/
noncomputable def sortedBlockDirection (m B : ℝ) (depth : Fin 4 → ℝ) : Fin 5 → ℝ :=
  Fin.snoc (fun j => depth (physicalDataOrder m j)) B

theorem physicalDataOrder_involutive (m : ℝ) (j : Fin 4) :
    physicalDataOrder m (physicalDataOrder m j) = j := by
  by_cases h : m < 1 <;> simp [physicalDataOrder, h]

theorem matchedMiddleOrder_castSucc (m : ℝ) (j : Fin 4) :
    matchedMiddleOrder m j.castSucc = (physicalDataOrder m j).castSucc := by
  by_cases h : m < 1 <;> fin_cases j <;>
    norm_num [matchedMiddleOrder, physicalDataOrder, h, Equiv.swap_apply_def, Fin.castSucc]

theorem sortedBlockDirection_mem_cone {m : ℝ} (hm : 0 < m) (hne : m ≠ 1)
    (B : ℝ) (depth : Fin 4 → ℝ)
    (h01 : depth 1 - depth 0 ≤ B) (h02 : depth 2 - depth 0 ≤ m * B)
    (h23 : depth 3 - depth 2 ≤ B) (h13 : depth 3 - depth 1 ≤ m * B) :
    sortedBlockDirection m B depth ∈ (sortedClockSetting m hm hne).cone := by
  change ∀ j k : Fin 4, (j, k) ∈ matchedFaces →
    sortedBlockDirection m B depth k.castSucc - sortedBlockDirection m B depth j.castSucc ≤
      (matchedClocks m k - matchedClocks m j) * sortedBlockDirection m B depth (Fin.last 4)
  simp only [sortedBlockDirection, Fin.snoc_castSucc, Fin.snoc_last]
  intro j k he
  simp only [matchedFaces, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    by_cases h : m < 1
  all_goals first
    | (have hm1 : m ≤ 1 := h.le
       norm_num [physicalDataOrder, h, Equiv.swap_apply_def, matchedClocks,
         min_eq_right hm1, max_eq_left hm1]
       nlinarith only [h01, h02, h23, h13])
    | (have hm1 : 1 ≤ m := le_of_not_gt h
       norm_num [physicalDataOrder, h, matchedClocks, min_eq_left hm1, max_eq_right hm1]
       nlinarith only [h01, h02, h23, h13])

theorem sortedBlockDirection_cube_mem_cone {m : ℝ} (hm : 0 < m) (hne : m ≠ 1)
    {B : ℝ} (hB : 1 ≤ B) (hmB : 1 ≤ m * B)
    (depth : Fin 4 → ℝ) (hdepth : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
    sortedBlockDirection m B depth ∈ (sortedClockSetting m hm hne).cone := by
  apply sortedBlockDirection_mem_cone hm hne B depth <;>
    linarith only [(hdepth 0).1, (hdepth 1).2, (hdepth 2).2, (hdepth 3).2,
      (hdepth 1).1, (hdepth 2).1, hB, hmB]

theorem sortedDepth_sortedBlockDirection (m B : ℝ) (depth : Fin 4 → ℝ) :
    sortedDepthIsometry m (sortedBlockDirection m B depth) = Fin.snoc depth B := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [sortedDepthIsometry_apply, matchedMiddleOrder_label, sortedBlockDirection,
      Fin.snoc_last]
  · simp only [sortedDepthIsometry_apply, matchedMiddleOrder_castSucc,
      sortedBlockDirection, Fin.snoc_castSucc, physicalDataOrder_involutive]

theorem sortedDepth_plane_add_block {m : ℝ} (hm : 0 < m) (hne : m ≠ 1)
    (q : ℝ × ℝ) (h B : ℝ) (depth : Fin 4 → ℝ) :
    sortedDepthIsometry m
      ((sortedClockSetting m hm hne).plane q + h • sortedBlockDirection m B depth) =
      Fin.snoc (fun j => matchedApertureDepths m q.1 q.2 j + h * depth j)
        (q.2 + h * B) := by
  have hlinear (z ξ : Fin 5 → ℝ) : sortedDepthIsometry m (z + h • ξ) =
      sortedDepthIsometry m z + h • sortedDepthIsometry m ξ := by
    ext j
    rfl
  rw [hlinear, sortedDepth_sortedBlockDirection]
  have hplane : sortedDepthIsometry m ((sortedClockSetting m hm hne).plane q) =
      matchedAperturePoint m q.1 q.2 := by
    change sortedDepthIsometry m (Fin.snoc (fun j => q.1 + matchedClocks m j * q.2) q.2) = _
    rw [← planeMap_eq_snoc]
    exact sorted_planeMap m q
  rw [hplane]
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;>
    simp only [matchedAperturePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.snoc_last, Fin.snoc_castSucc]

theorem sortedBlockDirection_affine_difference {m : ℝ} (hm : 0 < m) (hne : m ≠ 1)
    (a : Fin 4 → ℝ) (D B : ℝ) (depth old : Fin 4 → ℝ) :
    ((∑ j, a j * sortedBlockDirection m B depth j.castSucc) +
        D * sortedBlockDirection m B depth (Fin.last 4)) -
      ((∑ j, a j * sortedBlockDirection m B old j.castSucc) +
        D * sortedBlockDirection m B old (Fin.last 4)) =
      ∑ j, (sortedClockSetting m hm hne).certRate a j * (depth j - old j) := by
  simp only [sortedBlockDirection, Fin.snoc_castSucc, Fin.snoc_last]
  rw [add_sub_add_right_eq_sub, ← sum_sub_distrib]
  calc
    _ = ∑ j, a (physicalDataOrder m j) *
        (depth (physicalDataOrder m (physicalDataOrder m j)) -
          old (physicalDataOrder m (physicalDataOrder m j))) := by
      simp only [mul_sub]
      exact (Equiv.sum_comp (physicalDataOrder m)
        (fun j => a j * depth (physicalDataOrder m j) - a j * old (physicalDataOrder m j))).symm
    _ = _ := by
      simp only [physicalDataOrder_involutive]
      simp only [ClockSetting.certRate, sortedClockSetting, ClockSetting.ofData, one_mul]

/-- The SAME inward blow-up sequence controls all original physical
block increments, including increments between two advanced offsets.
Their difference need not belong to the cone. -/
theorem IsBlowup.exists_sorted_block_increment_limits
    {m : ℝ} (hm : 0 < m) (hne : m ≠ 1)
    {g : (Fin 5 → ℝ) → ℝ} {τ : ℝ} {q : ℝ × ℝ}
    {a : Fin 4 → ℝ} {D : ℝ}
    (H : IsBlowup (sortedClockSetting m hm hne) (shiftedSortedProfile m g τ)
      ((sortedClockSetting m hm hne).plane q) a D) :
    ∃ h : ℕ → ℝ, (∀ l, 0 < h l) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ (B : ℝ) (depth old : Fin 4 → ℝ),
        sortedBlockDirection m B depth ∈ (sortedClockSetting m hm hne).cone →
        sortedBlockDirection m B old ∈ (sortedClockSetting m hm hne).cone →
        Tendsto (fun l =>
          (g (Fin.snoc (fun j => matchedApertureDepths m q.1 q.2 j + h l * depth j)
              (q.2 + h l * B)) -
            g (Fin.snoc (fun j => matchedApertureDepths m q.1 q.2 j + h l * old j)
              (q.2 + h l * B))) / h l) atTop
          (𝓝 (∑ j, (sortedClockSetting m hm hne).certRate a j * (depth j - old j))) := by
  obtain ⟨h, hpos, hlim, hall⟩ := H.exists_increment_limits
  refine ⟨h, hpos, hlim, ?_⟩
  intro B depth old hd ho
  have hh := hall (sortedBlockDirection m B depth) (sortedBlockDirection m B old) hd ho
  rw [sortedBlockDirection_affine_difference hm hne] at hh
  apply hh.congr
  intro l
  simp only [shiftedSortedProfile, sortedProfile]
  rw [sortedDepth_plane_add_block hm hne, sortedDepth_plane_add_block hm hne]
  ring

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
