/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedBlockPreRecovery.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedBlockPreRecovery.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedBlockPreRecovery.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedBlockGridRecovery

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {Ω J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The ONE rounded pre-point and the full original-frame refinement
recover one another with bounded cost, under ANY additional observation.
This will be used before and after revealing the refined label. -/
theorem matchedBlock_pre_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε m i v h : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (extra : Ω → J) :
    let data := matchedPrefixData ε m v time normal V A
    let L := matchedApertureDepths m i v
    let base := finiteGridTag (dataDepthGrid ε L data)
    let pre := finiteGridTag (matchedBlockPreCode ε (ε ^ h) m i v time normal V A)
    let recorded := finiteGridTag (dataDepthGrid ε (fun j => L j + h) data)
    conditional μ (fun ω => ((base ω, extra ω), pre ω))
        (fun ω => ((base ω, extra ω), recorded ω)) ≤ 4 * Real.log 5 ∧
      conditional μ (fun ω => ((base ω, extra ω), recorded ω))
        (fun ω => ((base ω, extra ω), pre ω)) ≤ 4 * Real.log 1025 := by
  intro data L base pre recorded
  let parent := fun ω => (base ω, extra ω)
  let origin := fun q : (Finset.univ.image (dataDepthGrid ε L data)) × J =>
    fun j => (q.1.val j : ℝ) / (2 : ℝ) ^ parameterDepthLevel ε (L j)
  let ρ := ε ^ h
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hε h
  let y := fun ω => blockGridPoint ρ (matchedBlockResidual ε m i v time normal V A ω)
  let s := fun j => ((2 : ℝ) ^ parameterDepthLevel ε (L j + h))⁻¹
  let widths := matchedBlockWidths ε m i v
  have herror (ω : Ω) (j : Fin 4) :
      |y ω j - (data ω j - origin (parent ω) j) / widths j| ≤ ((1 : ℕ) : ℝ) * ρ := by
    have he := blockGridPoint_error hρ (matchedBlockResidual ε m i v time normal V A ω) j
    change |blockGridPoint ρ (matchedBlockResidual ε m i v time normal V A ω) j -
      matchedBlockResidual ε m i v time normal V A ω j| ≤ ((1 : ℕ) : ℝ) * ρ
    simpa only [Nat.cast_one, one_mul, abs_sub_comm] using he
  have hmeshes (j : Fin 4) : s j ≤ widths j * ρ ∧ widths j * ρ ≤ 256 * s j := by
    simpa only [mul_one] using matchedBlock_prefix_meshes (a := 1) hε hε1 hm hi hv hh zero_le_one j
  have hr := affineGrid_recovery_entropy μ parent origin data y s (fun _ => ρ) widths
    (fun j => inv_pos.mpr (pow_pos (by norm_num) _)) (fun _ => hρ)
    (matchedBlockWidths_pos hε m i v) 1 256 herror (fun j => (hmeshes j).1) (fun j => (hmeshes j).2)
  have hf : (fun ω j => (⌊data ω j / s j⌋ : ℤ)) =
      dataDepthGrid ε (fun j => L j + h) data := by
    funext ω j
    simp only [s, dataDepthGrid, scalarDepthBin, div_inv_eq_mul, mul_comm]
  have hg : (fun ω j => (⌊y ω j / ρ⌋ : ℤ)) =
      matchedBlockPreCode ε (ε ^ h) m i v time normal V A := by
    funext ω j
    change ⌊ρ * (matchedBlockPreCode ε (ε ^ h) m i v time normal V A ω j : ℝ) / ρ⌋ = _
    rw [mul_div_cancel_left₀ _ hρ.ne', Int.floor_intCast]
  dsimp only at hr
  rw [hf, hg] at hr
  exact hr

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
