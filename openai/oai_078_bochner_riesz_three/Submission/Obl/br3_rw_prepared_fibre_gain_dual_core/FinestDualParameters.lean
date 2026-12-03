/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/FinestDualParameters.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Lib.BR3TwoSided.Basic
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Frozen

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Submission.Lib.BR3TwoSided (Rate)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal (IncidenceBound)

/-- Regroup the accepted configuration predicate into the longitudinal
incidence API, preserving the common positive natural fibre size. -/
theorem incidence_bound_of_rate {s d b : ℝ} (h : Rate s d b) : IncidenceBound s d b := by
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, hest⟩ := h α hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T hm cfg
  exact hest ρ hρ hρD P m T ⟨cfg.nonempty, cfg.point_bound, cfg.point_sep,
    cfg.point_nc, hm, cfg.frozen_fibers⟩

/-- In the strict dual core, the compact soft baseline supplies an
incidence exponent strictly above `t` after adding a small actual
cardinality surplus to the dual point dimension. All parameters depend
only on the original exponents and the finest fibre surplus. -/
theorem exists_finest_dual_rate {κ γ s d t θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hκs : κ ≤ s) (hd : d < 2 - s)
    (hγgap : γ < (d - s) / 2) (ht : t = (d + s) / 2 - γ)
    (hσgap : κ ≤ d - t) (hsgap : κ ≤ s - 2 * γ) (hθ : 0 < θ)
    (hbase : ∀ v w : ℝ, κ ≤ v → v ≤ 1 - κ → v + κ ≤ w → w ≤ 2 - v →
      Rate v w ((w + v) / 2 - γ)) :
    ∃ β u b : ℝ, 0 ≤ β ∧ β < u ∧ u ≤ 2 ∧ u < (s + θ) + t ∧
      t < b ∧ IncidenceBound (d - t) β b := by
  let ζ := min θ ((2 - s - d) / 2)
  have hζ : 0 < ζ := lt_min hθ (by linarith)
  have hζθ : ζ ≤ θ := min_le_left _ _
  have hζspace : ζ ≤ (2 - s - d) / 2 := min_le_right _ _
  have hs : 0 < s := hκ.trans_le hκs
  have hts : s < t := by linarith
  let σ := d - t
  let β := s + t + ζ / 4
  let u := s + t + ζ / 2
  let b := (β + σ) / 2 - γ
  have hσ : 0 < σ := hκ.trans_le hσgap
  have hσ1 : σ ≤ 1 - κ := by dsimp [σ]; linarith
  have hβsum : β + σ = s + d + ζ / 4 := by dsimp [β, σ]; ring
  have husum : u + σ = s + d + ζ / 2 := by dsimp [u, σ]; ring
  have hβσ : σ + κ ≤ β := by dsimp [σ, β]; linarith
  have hβ2 : β ≤ 2 - σ := by linarith
  have hb : t < b := by dsimp [b]; linarith
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hβu : β < u := by dsimp [β, u]; linarith
  have hu2 : u ≤ 2 := by linarith
  have hqu : u < (s + θ) + t := by dsimp [u]; linarith
  exact ⟨β, u, b, hβ, hβu, hu2, hqu, hb,
    incidence_bound_of_rate (hbase σ β hσgap hσ1 hβσ hβ2)⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
