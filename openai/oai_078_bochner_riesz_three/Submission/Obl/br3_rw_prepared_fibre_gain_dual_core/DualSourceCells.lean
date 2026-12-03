/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/DualSourceCells.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseSources

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PreparedDualGain
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos cell)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid tubeSupport)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality

/-- The original supporting-point caps survive terminal rounding,
reflection, and a change to ANY new block grid. The loss coefficient
depends on the original block length, while the source population is
still the original `P.card`. -/
theorem dual_cell_original_source_bound {ρ ε t : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (N n : ℕ) (hscale : mesh N n ≤ ρ / 4)
    (P W : Finset Plane) (T G : Plane → Finset Plane)
    (hGT : ∀ x ∈ P, G x ⊆ T x)
    (hW : W ⊆ P.biUnion (terminalSubpencil (mesh N n) P T G))
    (hsource : ∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → ∀ l ∈ P.biUnion G,
      ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
        ρ ^ (-ε) * (mesh N k) ^ t * P.card)
    (J a : ℕ) (hρa : ρ ≤ mesh J a) (x : Plane) :
    (((cell (W.image dual) (blockGrid J a) x).biUnion
      (dualFamily P (terminalSubpencil (mesh N n) P T G))).card : ℝ) ≤
      (9 * (2 * (2 : ℝ) ^ N) ^ t) * ρ ^ (-ε) * (mesh J a) ^ t * P.card := by
  classical
  let h := mesh J a
  let V := terminalSubpencil (mesh N n) P T G
  let L := W.filter (fun l => dist l (dual x) ≤ 2 * h)
  have hh : 0 < h := mesh_pos J a
  have hsub : (cell (W.image dual) (blockGrid J a) x).biUnion (dualFamily P V) ⊆
      (L.biUnion (reverseFibre P V)).image dual := by
    intro z hz
    obtain ⟨y, hy, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hyW, hycell⟩ := mem_filter.mp hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hyW
    have hlball : dist l (dual x) ≤ 2 * h := by
      rw [← dual_dist l (dual x), dual_dual]
      exact (Submission.Obl.br3_rw_critical_endpoint.Boot.dist_lt_of_cell_eq hh
        ((grid_block_iff J a _ _).mpr hycell)).le
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
    simp only [dual_dual] at hv
    exact mem_image_of_mem dual
      (mem_biUnion.mpr ⟨l, mem_filter.mpr ⟨hl, hlball⟩, hv⟩)
  have hcard : (((cell (W.image dual) (blockGrid J a) x).biUnion (dualFamily P V)).card : ℝ) ≤
      ((L.biUnion (reverseFibre P V)).card : ℝ) := by
    simpa only [dual_card] using Nat.cast_le.mpr (card_le_card hsub)
  by_cases hsmall : 2 * h ≤ 1
  · have hbound := terminal_reverse_union_ball_bound hρ ht N n hscale P L T G hGT
      (fun l hl => hW (mem_filter.mp hl).1) hsource
      (show ρ ≤ 2 * h by dsimp [h] at *; linarith) hsmall (dual x)
      (fun l hl => (mem_filter.mp hl).2)
    refine hcard.trans (hbound.trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hh.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N)]
    dsimp [h]
    ring
  · have hLP : L.biUnion (reverseFibre P V) ⊆ P := by
      intro z hz
      obtain ⟨l, _, hz⟩ := mem_biUnion.mp hz
      exact (mem_filter.mp hz).1
    have hNC : 1 ≤ ρ ^ (-ε) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
    have hB : 1 ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hproduct : 1 ≤ (2 * (2 : ℝ) ^ N) * h := by
      have hhlarge : 1 < 2 * h := lt_of_not_ge hsmall
      nlinarith
    have hpower : 1 ≤ (2 * (2 : ℝ) ^ N) ^ t * h ^ t := by
      simpa only [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ N) hh.le]
        using Real.one_le_rpow hproduct ht
    have hone : 1 ≤ (9 * (2 * (2 : ℝ) ^ N) ^ t) * ρ ^ (-ε) * h ^ t := by
      have hh' := mul_le_mul hNC hpower (by norm_num : (0 : ℝ) ≤ 1)
        (Real.rpow_nonneg hρ.le (-ε))
      have hnon : 0 ≤ ρ ^ (-ε) * ((2 * (2 : ℝ) ^ N) ^ t * h ^ t) := by positivity
      nlinarith
    exact (hcard.trans (Nat.cast_le.mpr (card_le_card hLP))).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg P.card))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
