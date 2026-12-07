-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/DualParameters.lean.
-- Existing source and provenance comments are retained below.
import Mathlib

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualParameters

/-- At the actual reversed pair, the difference of the point and fibre
dimensions is `2s-2γ`. It is not the gap between the target and fibre dimensions. -/
theorem identities (s d γ : ℝ) :
    let t := (d + s) / 2 - γ
    let σ := d - t
    let D := s + t
    D - σ = 2 * s - 2 * γ ∧ D + σ = s + d ∧
      (D + σ) / 2 - γ = t ∧ t - σ = s - 2 * γ := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Once the dual fibre dimension lies in the supplied interval, the
remaining core inequalities hold for a positive point-dimension increase.
No lower bound by `κ` on `s-2γ` is required for applying the R-family. -/
theorem core_boost {κ s d γ : ℝ} (hs : κ ≤ s) (hγ : γ ≤ s / 2)
    (hd : d < 2 - s)
    (hσlo : κ ≤ d - ((d + s) / 2 - γ))
    (hσhi : d - ((d + s) / 2 - γ) ≤ 1 - κ) :
    ∃ v : ℝ, 0 < v ∧ ∀ w : ℝ, 0 ≤ w → w ≤ v →
      κ ≤ d - ((d + s) / 2 - γ) ∧
      d - ((d + s) / 2 - γ) ≤ 1 - κ ∧
      (d - ((d + s) / 2 - γ)) + κ ≤ s + ((d + s) / 2 - γ) + w ∧
      s + ((d + s) / 2 - γ) + w < 2 - (d - ((d + s) / 2 - γ)) ∧
      ((s + ((d + s) / 2 - γ) + w) + (d - ((d + s) / 2 - γ))) / 2 - γ =
        ((d + s) / 2 - γ) + w / 2 := by
  refine ⟨(2 - s - d) / 2, by linarith, ?_⟩
  intro w hw hwv
  refine ⟨hσlo, hσhi, by linarith, by linarith, ?_⟩
  ring

/-- The central dual range genuinely contains inputs with `s-2γ<κ`. -/
theorem small_target_gap_example :
    let κ : ℝ := 1 / 10
    let s : ℝ := 1 / 5
    let d : ℝ := 4 / 5
    let γ : ℝ := 2 / 25
    let t := (d + s) / 2 - γ
    let σ := d - t
    let D := s + t
    κ ≤ s ∧ s ≤ 1 - κ ∧ s + κ ≤ d ∧ d < 2 - s ∧
      γ < (d - s) / 2 ∧ γ ≤ s / 2 ∧ s - 2 * γ < κ ∧
      κ ≤ σ ∧ σ ≤ 1 - κ ∧ σ + κ ≤ D := by
  norm_num

/-- Above the dual core's upper edge, the endpoint-to-point-dimension
transfer exponent `s+d-1` would already give a strict gain. This is the
scalar reduction only, not a point-dimension transfer theorem. -/
theorem upper_edge_endpoint_gap {κ s d γ : ℝ} (hs : κ ≤ s)
    (hupper : 1 - κ < d - ((d + s) / 2 - γ)) :
    (d + s) / 2 - γ < s + d - 1 ∧ (2 - s - d) / 2 < γ := by
  constructor <;> linarith

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DualParameters
