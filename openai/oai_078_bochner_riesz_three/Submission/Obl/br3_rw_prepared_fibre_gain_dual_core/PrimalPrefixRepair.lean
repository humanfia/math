/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/PrimalPrefixRepair.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, commit4a255645.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.GridTransfer
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.ReverseLayerBounds

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PreparedDualGain (dual)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning (Cfg)
open Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

/-- Actual original dual-row prefixes give the reverse-prefix bound in
the primal graph. The ambient source uses the ORIGINAL point grid; the
dual regularization and every final binary grid may differ from it.
Every loss is fixed before either block length. -/
theorem reflected_dual_rows_all_prefixes {σ Δ t v : ℝ}
    (hσ : 0 ≤ σ) (hσ2 : σ ≤ 2) (hΔ : 0 ≤ Δ) (hΔ2 : Δ ≤ 2)
    (ht : 0 ≤ t) (hv : 0 < v) (hR : Rate σ Δ t) :
    ∃ η : ℝ, 0 < η ∧ ∀ N J : ℕ, 0 < J →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
      ∀ P : Finset Plane,
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
        (∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-(v / 64)) * ((2 : ℝ) ^ (N * k)) ^ (σ + t)) →
      ∀ j : ℕ, 1 / (2 : ℝ) ^ (J * j) ≤ (2 * ρ) / 4 →
        (2 * ρ) / 4 < 1 / (2 : ℝ) ^ (J * (j - 1)) →
      ∀ (Z : Finset Plane) (m : ℕ) (V : Plane → Finset Plane),
        Cfg (2 * ρ) η σ Δ Z m V →
        (∀ k : ℕ, k ≤ j → ∀ x ∈ Z, ∀ y ∈ Z,
          (Z.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
            (Z.filter (fun z => blockGrid J k z = blockGrid J k y)).card) →
        (∀ k : ℕ, k ≤ j → ∀ x ∈ Z, ∀ y ∈ Z, ∀ l ∈ V x, ∀ l' ∈ V y,
          ((V x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
            ((V y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) →
        Z.biUnion V ⊆ P.image dual →
      ∀ y ∈ Z, ∀ k : ℕ,
        (((V y).image dual).image (blockGrid 1 k)).card ≤
          (2 * ρ) ^ (-v) * ((2 : ℝ) ^ k) ^ σ := by
  classical
  obtain ⟨η, hη, _, hprefix⟩ := CardFree.original_prefix_bound hσ hσ2 hΔ hΔ2 ht
    (show 0 < v / 32 by positivity) hR
  obtain ⟨Dc, hDc, hcoef⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < v / 32 by positivity) (show 0 < (4 / 3 : ℝ) by norm_num)
  refine ⟨η, hη, ?_⟩
  intro N J hJ
  obtain ⟨Da, hDa, hambient⟩ := reflected_prefix_allowance (add_nonneg hσ ht)
    (show 0 < v / 16 by positivity) N
  obtain ⟨Dp, hDp, hJprefix⟩ := hprefix J hJ
  obtain ⟨Dr, hDr, hreflect⟩ := reflected_prefix_allowance hσ hv J
  refine ⟨min (1 / 4) (min Da (min (Dp / 2) (min (Dc / 2) (Dr / 2)))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale P hPsep hPprefix j hjscale hjprev Z m V cfg hregZ hregV hsub
  obtain ⟨hρquarter, hρDa, hρDp, hρDc, hρDr⟩ :
      ρ < 1 / 4 ∧ ρ < Da ∧ ρ < Dp / 2 ∧ ρ < Dc / 2 ∧ ρ < Dr / 2 := by
    simpa only [lt_min_iff] using hρD
  have hδ : 0 < 2 * ρ := by positivity
  have hδ1 : 2 * ρ < 1 := by linarith
  have hδDp : 2 * ρ < Dp := by linarith
  have hδDc : 2 * ρ < Dc := by linarith
  have hδDr : 2 * ρ < Dr := by linarith
  have hpoint (k : ℕ) : (((P.image dual).image (blockGrid J k)).card : ℝ) ≤
      (2 * ρ) ^ (-(v / 16)) * ((2 : ℝ) ^ (J * k)) ^ (σ + t) :=
    hambient ρ hρ hρDa hρ1 (v / 64) (by linarith) n hscale P hPsep hPprefix J k
  have hweighted := hJprefix (2 * ρ) hδ hδDp hδ1 j hjscale hjprev
    (blockGrid J) (fun _ _ _ => rfl) Z m V cfg hregZ hregV
  have hcell (y : Plane) (hy : y ∈ Z) (k : ℕ) (hk : k ≤ j) :
      (((V y).image (blockGrid J k)).card : ℝ) ≤
        (2 * ρ) ^ (-(v / 8)) * ((2 : ℝ) ^ (J * k)) ^ σ := by
    have hh := CardFree.prefix_bound_of_ambient (blockGrid J k) hδ
      (show 0 < (2 : ℝ) ^ (J * k) by positivity) hsub (hweighted k hk y hy)
      (t := -t) (b := -(σ + t)) (by simpa only [neg_neg] using hpoint k)
    rw [show -t - (-(σ + t)) = σ by ring] at hh
    apply hh.trans
    exact mul_le_mul_of_nonneg_right
      (coefficient_rpow_le hδ hδ1.le (by norm_num : (0 : ℝ) ≤ 4 / 3)
        (hcoef (2 * ρ) hδ hδDc) (x := -(v / 32 + v / 16)) (y := -(v / 8)) (by linarith))
      (by positivity)
  intro y hy k
  have hh := hreflect (2 * ρ) hδ hδDr hδ1 (v / 8) (by linarith) j hjscale (V y)
    (cfg.2.2.2.2.2 y hy).2.2.1 (hcell y hy) 1 k
  simp only [Nat.one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hδ (by linarith) (by linarith : -v ≤ 0)) (by positivity))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
