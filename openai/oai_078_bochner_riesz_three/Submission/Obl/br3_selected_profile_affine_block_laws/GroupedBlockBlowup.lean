/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/GroupedBlockBlowup.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalAmbient
import Submission.Obl.br3_selected_profile_affine_block_laws.BlowupConeLimits
import Submission.Obl.br3_selected_profile_affine_block_laws.SortedAffineBlockLimits

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology Set AnalyticCertificate
open Submission.Lib.BR3CharacteristicTools
open scoped Classical

/-- A grouped refinement advances the two middle physical depths
together. No separate middle-coordinate rates are asserted. -/
def groupedBlockDepth (depth : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![depth 0, depth 1, depth 1, depth 2]

theorem groupedBlockDepth_const (b : ℝ) :
    groupedBlockDepth (fun _ => b) = fun _ => b := by
  ext j
  fin_cases j <;> rfl

theorem groupedBlockDirection_mem_cone (B : ℝ) (depth : Fin 3 → ℝ)
    (h01 : depth 1 - depth 0 ≤ B) (h12 : depth 2 - depth 1 ≤ B) :
    Fin.snoc depth B ∈ tiedClockSetting.cone := by
  change ∀ j k : Fin 3, (j, k) ∈ tiedFaces →
    (Fin.snoc depth B : Fin 4 → ℝ) k.castSucc - (Fin.snoc depth B : Fin 4 → ℝ) j.castSucc ≤
      (tiedClocks k - tiedClocks j) * (Fin.snoc depth B : Fin 4 → ℝ) (Fin.last 3)
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  intro j k he
  simp only [tiedFaces, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [tiedClocks] <;>
    linarith only [h01, h12]

theorem groupedBlockDirection_cube_mem_cone {B : ℝ} (hB : 1 ≤ B)
    (depth : Fin 3 → ℝ) (hd : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
    Fin.snoc depth B ∈ tiedClockSetting.cone := by
  apply groupedBlockDirection_mem_cone B depth <;>
    linarith only [(hd 0).1, (hd 1).1, (hd 1).2, (hd 2).2, hB]

theorem groupedDepth_snoc (B : ℝ) (depth : Fin 3 → ℝ) :
    groupedDepth (Fin.snoc depth B) = Fin.snoc (groupedBlockDepth depth) B := by
  ext j
  fin_cases j <;> rfl

theorem groupedDepth_plane_add_block (q : ℝ × ℝ) (h B : ℝ) (depth : Fin 3 → ℝ) :
    groupedDepth (tiedClockSetting.plane q + h • Fin.snoc depth B) =
      Fin.snoc (fun j => matchedApertureDepths 1 q.1 q.2 j + h * groupedBlockDepth depth j)
        (q.2 + h * B) := by
  have hlinear (z ξ : Fin 4 → ℝ) : groupedDepth (z + h • ξ) =
      groupedDepth z + h • groupedDepth ξ := by
    ext j
    rfl
  rw [hlinear, groupedDepth_snoc]
  have hplane : groupedDepth (tiedClockSetting.plane q) = matchedAperturePoint 1 q.1 q.2 := by
    change groupedDepth (Fin.snoc (fun j => q.1 + tiedClocks j * q.2) q.2) = _
    rw [← planeMap_eq_snoc]
    exact grouped_planeMap q
  rw [hplane]
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j <;>
    simp only [matchedAperturePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.snoc_last, Fin.snoc_castSucc]

/-- Every grouped physical block increment is governed by the original
inward affine sequence. The middle exponent is its JOINT exponent. -/
theorem IsBlowup.exists_grouped_block_increment_limits
    {g : (Fin 5 → ℝ) → ℝ} {τ : ℝ} {q : ℝ × ℝ} {a : Fin 3 → ℝ} {D : ℝ}
    (H : IsBlowup tiedClockSetting (shiftedGroupedProfile g τ)
      (tiedClockSetting.plane q) a D) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ (B : ℝ) (depth old : Fin 3 → ℝ),
        Fin.snoc depth B ∈ tiedClockSetting.cone → Fin.snoc old B ∈ tiedClockSetting.cone →
        Tendsto (fun n =>
          (g (Fin.snoc (fun j => matchedApertureDepths 1 q.1 q.2 j + h n * groupedBlockDepth depth j)
              (q.2 + h n * B)) -
            g (Fin.snoc (fun j => matchedApertureDepths 1 q.1 q.2 j + h n * groupedBlockDepth old j)
              (q.2 + h n * B))) / h n) atTop
          (𝓝 (∑ j, a j * (depth j - old j))) := by
  obtain ⟨h, hpos, hlim, hall⟩ := H.exists_increment_limits
  refine ⟨h, hpos, hlim, ?_⟩
  intro B depth old hd ho
  have hh := hall (Fin.snoc depth B) (Fin.snoc old B) hd ho
  have heq :
      ((∑ j, a j * (Fin.snoc depth B : Fin 4 → ℝ) j.castSucc) +
          D * (Fin.snoc depth B : Fin 4 → ℝ) (Fin.last 3)) -
        ((∑ j, a j * (Fin.snoc old B : Fin 4 → ℝ) j.castSucc) +
          D * (Fin.snoc old B : Fin 4 → ℝ) (Fin.last 3)) = ∑ j, a j * (depth j - old j) := by
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [heq] at hh
  apply hh.congr
  intro n
  simp only [shiftedGroupedProfile, groupedProfile]
  rw [groupedDepth_plane_add_block, groupedDepth_plane_add_block]
  ring

/-- Grouped scalar-prefix limits and the two correct information
defects use three groups X,(Y,W),Z. There is no four-coordinate product
or separate middle-rate hypothesis. -/
theorem IsBlowup.exists_grouped_affine_block_limits
    {g : (Fin 5 → ℝ) → ℝ} {τ : ℝ} {q : ℝ × ℝ} {a : Fin 3 → ℝ} {D : ℝ}
    (H : IsBlowup tiedClockSetting (shiftedGroupedProfile g τ)
      (tiedClockSetting.plane q) a D) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ B : ℝ, 1 ≤ B →
        (∀ (j : Fin 3) (α : ℝ), α ∈ Icc (0 : ℝ) 1 →
          Tendsto (fun n => physicalBlockIncrement g 1 q.1 q.2 B (h n)
            (groupedBlockDepth (Pi.single j α))) atTop (𝓝 (a j * α))) ∧
        Tendsto (fun n =>
          |physicalBlockIncrement g 1 q.1 q.2 0 (h n) (fun _ => 1) -
            physicalBlockIncrement g 1 q.1 q.2 B (h n) (fun _ => 1)|) atTop (𝓝 0) ∧
        Tendsto (fun n =>
          (∑ j : Fin 3, physicalBlockIncrement g 1 q.1 q.2 B (h n)
            (groupedBlockDepth (Pi.single j 1))) -
            physicalBlockIncrement g 1 q.1 q.2 B (h n) (fun _ => 1)) atTop (𝓝 0) := by
  obtain ⟨h, hpos, hlim, hall⟩ := IsBlowup.exists_grouped_block_increment_limits H
  have hcoarse : Tendsto (fun n => physicalBlockIncrement g 1 q.1 q.2 0 (h n) (fun _ => 1))
      atTop (𝓝 (∑ j, a j)) := by
    have h1 := groupedBlockDirection_mem_cone 0 (fun _ => 1) (by norm_num) (by norm_num)
    have h0 := groupedBlockDirection_mem_cone 0 (fun _ => 0) (by norm_num) (by norm_num)
    simpa only [physicalBlockIncrement, groupedBlockDepth_const, sub_zero, mul_one, mul_zero,
      add_zero] using hall 0 (fun _ => 1) (fun _ => 0) h1 h0
  refine ⟨h, hpos, hlim, ?_⟩
  intro B hB
  have hinc (depth : Fin 3 → ℝ) (hd : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => physicalBlockIncrement g 1 q.1 q.2 B (h n) (groupedBlockDepth depth))
        atTop (𝓝 (∑ j, a j * depth j)) := by
    have h0 := groupedBlockDirection_cube_mem_cone hB (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
    simpa only [physicalBlockIncrement, groupedBlockDepth_const, sub_zero, mul_zero,
      add_zero] using hall B depth (fun _ => 0)
        (groupedBlockDirection_cube_mem_cone hB depth hd) h0
  have hcoord (j : Fin 3) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => physicalBlockIncrement g 1 q.1 q.2 B (h n)
        (groupedBlockDepth (Pi.single j α))) atTop (𝓝 (a j * α)) := by
    have hd (k : Fin 3) : (Pi.single j α : Fin 3 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
      by_cases hk : k = j
      · simpa only [hk, Pi.single_eq_same] using hα
      · simp [Pi.single_apply, hk, Ne.symm hk]
    simpa [Pi.single_apply] using hinc (Pi.single j α) hd
  have hfull := hinc (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  have hone : groupedBlockDepth (fun _ => 1) = fun _ => 1 := by ext j; fin_cases j <;> rfl
  simp only [hone, mul_one] at hfull
  refine ⟨hcoord, ?_, ?_⟩
  · simpa only [sub_self, abs_zero] using (hcoarse.sub hfull).abs
  · have hs := tendsto_finset_sum univ (fun j _ => hcoord j 1 ⟨zero_le_one, le_rfl⟩)
    simpa only [mul_one, sub_self] using hs.sub hfull

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
