/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/SortedAffineBlockLimits.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.SortedBlockBlowup

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology Set AnalyticCertificate
open scoped Classical

noncomputable def physicalBlockIncrement (g : (Fin 5 → ℝ) → ℝ)
    (m i v B h : ℝ) (depth : Fin 4 → ℝ) : ℝ :=
  (g (Fin.snoc (fun j => matchedApertureDepths m i v j + h * depth j) (v + h * B)) -
    g (Fin.snoc (matchedApertureDepths m i v) (v + h * B))) / h

/-- One inward affine sequence controls every finite coordinate-prefix
menu and both limiting information defects. Only original physical
profile values occur, with one common advanced label time. -/
theorem IsBlowup.exists_sorted_affine_block_limits
    {m : ℝ} (hm : 0 < m) (hne : m ≠ 1)
    {g : (Fin 5 → ℝ) → ℝ} {τ : ℝ} {q : ℝ × ℝ}
    {a : Fin 4 → ℝ} {D : ℝ}
    (H : IsBlowup (sortedClockSetting m hm hne) (shiftedSortedProfile m g τ)
      ((sortedClockSetting m hm hne).plane q) a D) :
    ∃ h : ℕ → ℝ, (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
      ∀ B : ℝ, 1 ≤ B → 1 ≤ m * B →
        (∀ (j : Fin 4) (α : ℝ), α ∈ Icc (0 : ℝ) 1 →
          Tendsto (fun n => physicalBlockIncrement g m q.1 q.2 B (h n) (Pi.single j α))
            atTop (𝓝 ((sortedClockSetting m hm hne).certRate a j * α))) ∧
        Tendsto (fun n =>
          |physicalBlockIncrement g m q.1 q.2 0 (h n) (fun _ => 1) -
            physicalBlockIncrement g m q.1 q.2 B (h n) (fun _ => 1)|) atTop (𝓝 0) ∧
        Tendsto (fun n =>
          (∑ j : Fin 4, physicalBlockIncrement g m q.1 q.2 B (h n) (Pi.single j 1)) -
            physicalBlockIncrement g m q.1 q.2 B (h n) (fun _ => 1)) atTop (𝓝 0) := by
  obtain ⟨h, hpos, hlim, hall⟩ := IsBlowup.exists_sorted_block_increment_limits hm hne H
  have hcoarse : Tendsto (fun n => physicalBlockIncrement g m q.1 q.2 0 (h n) (fun _ => 1))
      atTop (𝓝 (∑ j, (sortedClockSetting m hm hne).certRate a j)) := by
    have h1 : sortedBlockDirection m 0 (fun _ => 1) ∈ (sortedClockSetting m hm hne).cone :=
      sortedBlockDirection_mem_cone hm hne 0 (fun _ => 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h0 : sortedBlockDirection m 0 (fun _ => 0) ∈ (sortedClockSetting m hm hne).cone :=
      sortedBlockDirection_mem_cone hm hne 0 (fun _ => 0)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa only [physicalBlockIncrement, sub_zero, mul_one, mul_zero, add_zero] using
      hall 0 (fun _ => 1) (fun _ => 0) h1 h0
  refine ⟨h, hpos, hlim, ?_⟩
  intro B hB hmB
  have hinc (depth : Fin 4 → ℝ) (hd : ∀ j, depth j ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => physicalBlockIncrement g m q.1 q.2 B (h n) depth) atTop
        (𝓝 (∑ j, (sortedClockSetting m hm hne).certRate a j * depth j)) := by
    have h0 := sortedBlockDirection_cube_mem_cone hm hne hB hmB (fun _ => 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩)
    simpa only [physicalBlockIncrement, sub_zero, mul_zero, add_zero] using
      hall B depth (fun _ => 0) (sortedBlockDirection_cube_mem_cone hm hne hB hmB depth hd) h0
  have hcoord (j : Fin 4) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n => physicalBlockIncrement g m q.1 q.2 B (h n) (Pi.single j α))
        atTop (𝓝 ((sortedClockSetting m hm hne).certRate a j * α)) := by
    have hd (k : Fin 4) : (Pi.single j α : Fin 4 → ℝ) k ∈ Icc (0 : ℝ) 1 := by
      by_cases hk : k = j
      · simpa only [hk, Pi.single_eq_same] using hα
      · simp [Pi.single_apply, hk, Ne.symm hk]
    simpa [Pi.single_apply] using hinc (Pi.single j α) hd
  have hfull := hinc (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  simp only [mul_one] at hfull
  refine ⟨hcoord, ?_, ?_⟩
  · simpa only [sub_self, abs_zero] using (hcoarse.sub hfull).abs
  · have hs := tendsto_finset_sum univ (fun j _ => hcoord j 1 ⟨zero_le_one, le_rfl⟩)
    simpa only [mul_one, sub_self] using hs.sub hfull

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
