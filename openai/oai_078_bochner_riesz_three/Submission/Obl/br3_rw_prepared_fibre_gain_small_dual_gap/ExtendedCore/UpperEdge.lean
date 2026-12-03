-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/UpperEdge.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.EndpointTransfer
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualParameters

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.UpperEdge

open Finset
open scoped Classical
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided (Configuration Rate)

/-- The endpoint transfer covers the larger range `sigma>1-s`, as observed
by x0766 in the o206 post of 2026-10-20T20:52Z. All constants precede N. -/
theorem fixed_gain_above_one_sub_s {s d γ : ℝ} (hs : 0 < s)
    (hs1 : s < 1) (hd : d < 2 - s)
    (hupper : 1 - s < d - ((d + s) / 2 - γ))
    (H : Rate s (2 - s) 1) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
      c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  let e := (s + d - 1 - ((d + s) / 2 - γ)) / 2
  have he : 0 < e := by
    dsimp [e]
    linarith
  obtain ⟨η, D, c, hη, hD, hc, h⟩ := EndpointTransfer.sparse_endpoint_rate
    hs hs1 hd.le H e he
  refine ⟨e, η, D, c, he, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hcard
  have hexp : -(s + d - 1) + e = -((d + s) / 2 - γ + e) := by
    dsimp [e]
    ring
  simpa only [hexp] using h ρ hρ hρD hρ1 P m T hcfg hcard

/-- The endpoint alone supplies the fibre-excess conclusion above the dual
core's upper edge. The constants precede every block grid. -/
theorem fixed_gain {κ s d γ : ℝ} (hκ : 0 < κ) (hs : κ ≤ s)
    (hs1 : s ≤ 1 - κ) (hd : d < 2 - s)
    (hupper : 1 - κ < d - ((d + s) / 2 - γ))
    (H : Rate s (2 - s) 1) :
    ∃ e η D c : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
      c * ρ ^ (-((d + s) / 2 - γ + e)) * m ≤ ((P.biUnion T).card : ℝ) := by
  exact fixed_gain_above_one_sub_s (hκ.trans_le hs) (by linarith) hd (by linarith) H

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.UpperEdge
