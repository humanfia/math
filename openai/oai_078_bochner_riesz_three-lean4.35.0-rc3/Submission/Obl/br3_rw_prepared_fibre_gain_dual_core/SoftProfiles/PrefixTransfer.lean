/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/PrefixTransfer.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.RetainedPrefixes
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.FlatLower
import Submission.Obl.br3_weighted_graph_separation.Scales

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

/-- A smaller dyadic mesh has at least the original number of binary
levels, even when its block length is different. -/
theorem bit_depth_le_of_mesh_le {N k J j : ℕ} (hh : mesh J j ≤ mesh N k) :
    N * k ≤ J * j := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  exact le_of_one_div_le_one_div (by positivity : (0 : ℝ) < (2 : ℝ) ^ (J * j)) hh

/-- Changing block lengths preserves the occupied-prefix excess after
its explicit rounding factor. The small power budget is chosen before
the original block length. -/
theorem prefix_excess_new_grid {ρ s θ v θ' : ℝ} {N n k J n' : ℕ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hθ' : 0 ≤ θ')
    (hkn : k ≤ n) (hfine : mesh J n' ≤ mesh N k)
    (hcost : (2 : ℝ) ^ (-θ') * (((2 : ℝ) ^ J) ^ s) *
      ρ ^ (θ - v - θ') ≤ 1)
    (W : Finset Plane)
    (hexcess : ρ ^ (v - θ) * ((2 : ℝ) ^ (N * k)) ^ s <
      ((W.image (blockGrid N k)).card : ℝ)) :
    ∃ j : ℕ, j ≤ n' ∧
      (2 * ρ) ^ (-θ') * ((2 : ℝ) ^ (J * j)) ^ s <
        ((W.image (blockGrid J j)).card : ℝ) := by
  have hR1 : mesh N k ≤ 1 := by
    dsimp only [mesh]
    simpa only [div_one] using one_div_le_one_div_of_le
      (by norm_num : (0 : ℝ) < 1)
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ (2 : ℝ) ^ (N * k))
  obtain ⟨j, hjn', hhlo, hhhi⟩ := FlatLower.exists_mesh_below J n' hfine hR1
  have hdepth := bit_depth_le_of_mesh_le hhlo
  have hcount : (W.image (blockGrid N k)).card ≤ (W.image (blockGrid J j)).card := by
    have hbits := bit_grid_card_le W J j (N * k) hdepth
    have heq : blockGrid 1 (N * k) = blockGrid N k := by
      funext z i
      simp only [blockGrid, Nat.one_mul]
    simpa only [heq] using hbits
  have hpow : ((2 : ℝ) ^ (J * j)) ^ s ≤
      (((2 : ℝ) ^ J) ^ s) * ((2 : ℝ) ^ (N * k)) ^ s := by
    have hh : (2 : ℝ) ^ (J * j) ≤ (2 : ℝ) ^ J * (2 : ℝ) ^ (N * k) := by
      have hhhi' : 1 / (2 : ℝ) ^ (N * k) ≤ (2 : ℝ) ^ J / (2 : ℝ) ^ (J * j) := by
        simpa only [mesh, mul_one_div] using hhhi
      simpa only [one_mul] using
        (div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (N * k))
          (by positivity : (0 : ℝ) < (2 : ℝ) ^ (J * j))).mp hhhi'
    calc
      _ ≤ ((2 : ℝ) ^ J * (2 : ℝ) ^ (N * k)) ^ s :=
        Real.rpow_le_rpow (by positivity) hh hs
      _ = _ := Real.mul_rpow (by positivity) (by positivity)
  have hcoefficient : (2 * ρ) ^ (-θ') * (((2 : ℝ) ^ J) ^ s) ≤ ρ ^ (v - θ) := by
    calc
      _ = ((2 : ℝ) ^ (-θ') * (((2 : ℝ) ^ J) ^ s) *
          ρ ^ (θ - v - θ')) * ρ ^ (v - θ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hρ.le]
        have hp : ρ ^ (θ - v - θ') * ρ ^ (v - θ) = ρ ^ (-θ') := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        rw [← hp]
        ring
      _ ≤ 1 * ρ ^ (v - θ) := mul_le_mul_of_nonneg_right hcost (by positivity)
      _ = _ := one_mul _
  refine ⟨j, hjn', ?_⟩
  calc
    _ ≤ (2 * ρ) ^ (-θ') * ((((2 : ℝ) ^ J) ^ s) * ((2 : ℝ) ^ (N * k)) ^ s) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((2 * ρ) ^ (-θ') * (((2 : ℝ) ^ J) ^ s)) * ((2 : ℝ) ^ (N * k)) ^ s := by ring
    _ ≤ ρ ^ (v - θ) * ((2 : ℝ) ^ (N * k)) ^ s :=
      mul_le_mul_of_nonneg_right hcoefficient (by positivity)
    _ < ((W.image (blockGrid N k)).card : ℝ) := hexcess
    _ ≤ _ := Nat.cast_le.mpr hcount

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
