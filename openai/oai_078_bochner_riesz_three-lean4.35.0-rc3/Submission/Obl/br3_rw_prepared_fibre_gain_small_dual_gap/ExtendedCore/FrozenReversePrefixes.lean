-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/FrozenReversePrefixes.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.MesoscopicReverse
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.RoundGridLabels

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.FrozenReversePrefixes

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (roundGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning (mesh_rpow_eq)

/-- The mesoscopic reverse prefix bound in the exact arbitrary floor labels
of the frozen problem. Reverse supports are grouped by the ACTUAL terminal
bin `q n`, including different original lines in the same bin. -/
theorem prune {s d t ε ζ : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 2)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (ht2 : t ≤ 2)
    (hε : 0 < ε) (hζ : 0 < ζ) (hR : Inc s d t) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ (N n : ℕ), 0 < N →
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
      (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane), Cfg ρ η s d P m T →
      (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
        (P.filter (fun z => q k z = q k x)).card =
          (P.filter (fun z => q k z = q k y)).card) →
      (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
        ρ ^ (-(ε / 4)) * ((2 : ℝ) ^ (N * k)) ^ d) →
      ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ ∑ x ∈ P, ((G x).card : ℝ) ∧
        ∀ k : ℕ, k ≤ n → ρ ≤ 1 / (2 : ℝ) ^ (N * k) →
          1 / (2 : ℝ) ^ (N * k) ≤ ρ ^ ζ → ∀ b : Fin 2 → ℤ,
          (((P.filter (fun x => ∃ l ∈ G x, q n l = b)).image (q k)).card : ℝ) ≤
            ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (d - t) := by
  classical
  obtain ⟨η, D, hη, hD, hprune⟩ := MesoscopicReverse.prune (B := Fin 2 → ℤ)
    hs hs2 hd hd2 ht2 hε hζ hR
  refine ⟨η, D, hη, hD, ?_⟩
  intro N n hN ρ hρ hρD hρ1 hprev q hq P m T hcfg hreg hcap
  have hqq (k : ℕ) : q k = Submission.Obl.br3_rw_regularize.blockGrid N k := by
    funext x i
    exact hq k x i
  have hreg' : ∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => roundGrid (mesh N k) z = roundGrid (mesh N k) x)).card =
        (P.filter (fun z => roundGrid (mesh N k) z = roundGrid (mesh N k) y)).card := by
    intro k hk x hx y hy
    simpa only [RoundGridLabels.cells_iff N q hq] using hreg k hk x hx y hy
  have hcap' : ∀ k : ℕ, k ≤ n → ((P.image (roundGrid (mesh N k))).card : ℝ) ≤
      ρ ^ (-(ε / 4)) * (mesh N k) ^ (-d) := by
    intro k hk
    simpa only [RoundGridLabels.image_card N q hq, mesh_rpow_eq, neg_neg] using hcap k hk
  have hrefine : ∀ k : ℕ, k ≤ n → ∀ l v : Plane, q n l = q n v →
      roundGrid (mesh N k) l = roundGrid (mesh N k) v := by
    intro k hk l v hlv
    apply (RoundGridLabels.cells_iff N q hq k l v).mpr
    rw [hqq n] at hlv
    rw [hqq k]
    exact Submission.Obl.br3_rw_regularize.blockGrid_nesting N k n hk l v hlv
  obtain ⟨G, hGT, hmass, hcells⟩ :=
    hprune N n hN ρ hρ hρD hρ1 hprev P m T hcfg hreg' hcap' (q n) hrefine
  refine ⟨G, hGT, hmass, ?_⟩
  intro k hk hlo hhi b
  simpa only [RoundGridLabels.image_card N q hq, mesh_rpow_eq, neg_neg] using
    hcells k hk hlo hhi b

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.FrozenReversePrefixes
