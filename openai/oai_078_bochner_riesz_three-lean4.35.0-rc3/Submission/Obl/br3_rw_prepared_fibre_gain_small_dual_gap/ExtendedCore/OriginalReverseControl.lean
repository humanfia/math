-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/OriginalReverseControl.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReversePrefixCompletion
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ReflectedPrefixes

/-!
# Reverse prefix control from the original incidence rate

This combines x0799's original-law pruning (7efacf3a, same LOT obligation)
with the fine/coarse completion and the reflected-grid conversion. The
output controls every binary level, and hence every independently chosen
dyadic block grid, of each actual terminal-bin reverse support.
-/

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.OriginalReverseControl

open Finset
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (grid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning
  (grid_mesh_image_card mesh_rpow_eq)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality (reflect)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (BinaryPrefixes)

/-- The original rate controls every reflected reverse prefix. Neither a
dual rate, a dual-core condition, exact fibre cell populations, nor a sparse
population cap is required. The original point allowance is `ε/64`. -/
theorem prune {s d t ε : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (ht2 : t ≤ 2)
    (hσ : 0 ≤ d - t) (hσ2 : d - t ≤ 2) (hε : 0 < ε) (hR : Inc s d t) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
      (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => q k z = q k x)).card =
          (P.filter (fun z => q k z = q k y)).card) →
      (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
        ρ ^ (-(ε / 64)) * ((2 : ℝ) ^ (N * k)) ^ d) →
      ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ ∑ x ∈ P, ((G x).card : ℝ) ∧
        ∀ b : Fin 2 → ℤ,
          BinaryPrefixes ρ ε (d - t)
            ((P.filter (fun x => ∃ l ∈ G x, q n l = b)).image reflect) := by
  classical
  let ζ := min (ε / 64) (1 / 2)
  have hζ : 0 < ζ := lt_min (by positivity) (by norm_num)
  have hζε : ζ ≤ ε / 64 := min_le_left _ _
  have hζhalf : ζ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨η, DR, hη, hDR, hprune⟩ := FrozenReversePrefixes.prune hs hs2 hd hd2 ht2
    (show 0 < ε / 16 by positivity) hζ hR
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨DN, hDN, hnear⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < 1 - ζ by linarith) (show 0 < (2 : ℝ) ^ N by positivity)
  obtain ⟨DC, hDC, hcoarse⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < ε / 4 - 2 * ζ by linarith) (show (0 : ℝ) < 36 by norm_num)
  obtain ⟨DF, hDF, hfine⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < ε / 4 - ε / 16 by linarith)
    (show 0 < 400 * ((2 : ℝ) ^ N) ^ 2 by positivity)
  obtain ⟨DB, hDB, hbinary⟩ := PrefixRigidity.reflected_binary_prefixes_of_original
    hε hσ N hN
  let D := min DR (min DN (min DC (min DF DB)))
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hreg hcap
  obtain ⟨hρDR, hρDN, hρDC, hρDF, hρDB⟩ :
      ρ < DR ∧ ρ < DN ∧ ρ < DC ∧ ρ < DF ∧ ρ < DB := by
    simpa only [D, lt_min_iff] using hρD
  obtain ⟨G, hGT, hmass, hmeso⟩ := hprune N n hN ρ hρ hρDR hρ1 hprev q hq
    P m T hcfg hreg (by
      intro k hk
      convert hcap k hk using 1 <;> ring)
  refine ⟨G, hGT, hmass, ?_⟩
  intro b
  let S := P.filter (fun x => ∃ l ∈ G x, q n l = b)
  have hS : S ⊆ P := filter_subset _ _
  have hSsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y :=
    fun x hx y hy hxy => hcfg.2.2.1 x (hS hx) y (hS hy) hxy
  obtain ⟨_, hcomplete⟩ := ReversePrefixCompletion.complete (ε := ε / 4) (ν := ε / 16)
    (ζ := ζ) (σ := d - t) N n hρ hρ1 hσ hσ2 hζ.le hscale
    (hnear ρ hρ hρDN) (hcoarse ρ hρ hρDC) (hfine ρ hρ hρDF) S
    (fun x hx => hcfg.2.1 x (hS hx)) hSsep (by
      intro k hk hlo hhi
      have h := hmeso k hk hlo hhi b
      rw [grid_mesh_image_card N q hq k S, mesh_rpow_eq]
      simpa only [neg_neg] using h)
  apply hbinary ρ hρ hρDB n hscale S hSsep
  intro k hk
  have hqeq : q k = blockGrid N k := by
    funext x i
    exact hq k x i
  rw [← hqeq, ← grid_mesh_image_card N q hq k S]
  simpa only [mesh_rpow_eq, neg_neg] using hcomplete k hk

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.OriginalReverseControl
