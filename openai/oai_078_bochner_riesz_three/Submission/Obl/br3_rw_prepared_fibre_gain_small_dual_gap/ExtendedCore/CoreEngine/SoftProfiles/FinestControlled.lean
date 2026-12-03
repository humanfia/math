-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/CoreEngine/SoftProfiles/FinestControlled.lean.
-- Existing source and provenance comments are retained below.
-- The generic finest engine is imported from gate-accepted o204.
-- This specialization extends o005/x0114 9f975790, using x0750's scalar core_boost.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.FinestControlled
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualRate

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

/-- The strict compact soft baseline supplies the upgraded dual rate;
the finest controlled gain consequently has no separate analytic input. -/
theorem finest_controlled_gain_on_core {κ γ s d θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hs : κ ≤ s) (hs1 : s ≤ 1 - κ)
    (hsd : s + κ ≤ d) (hd : d < 2 - s) (hgap : γ < (d - s) / 2)
    (hσgap : κ ≤ d - ((d + s) / 2 - γ)) (hγs : γ ≤ s / 2)
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ)
    (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    ∃ e η ψ D : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
        (∀ j : ℕ, ((P.image (blockGrid 1 j)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ d) →
        ρ ^ (-(s + θ)) ≤ (m : ℝ) →
      ρ ^ (-(((d + s) / 2 - γ) + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  let t := (d + s) / 2 - γ
  have hspos : 0 < s := hκ.trans_le hs
  obtain ⟨β, u, b, hβ, hβu, hu2, hqu, htb, hDual⟩ :=
    Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualRate.exists_raised_rate hκ hs hγs hd hgap hσgap hσhi (show 0 < θ / 2 by positivity) hbase
  exact Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.finest_controlled_gain hspos.le (by linarith) (by linarith) (by linarith)
    (show 0 ≤ t by dsimp [t]; linarith) (show 0 ≤ d - t by dsimp [t]; linarith)
    hθ (hbase s d hs hs1 hsd hd.le) hβ hβu hu2 htb hqu hDual


end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoreEngine.SoftProfiles
