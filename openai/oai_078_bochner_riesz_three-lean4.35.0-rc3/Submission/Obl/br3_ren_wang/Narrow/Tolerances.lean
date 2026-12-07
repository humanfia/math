-- Integrated from this LOT tree, o005/x0093, commit dc20e737,
-- Narrow/Tolerances.lean; prior attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 836a8e09b1fa10010689216802470fd22a0464fe.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Tolerances.lean.
-- Existing provenance is retained; owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.Narrow.Model
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.RGrid

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.Narrow

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- Choosing a smaller final input tolerance preserves every source needed
by an estimate with a larger tolerance. -/
theorem Source.mono_eta {ρ η η' s d : ℝ} {N n : ℕ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (h : Source ρ η s d N n P m T) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hη : η ≤ η') : Source ρ η' s d N n P m T := by
  refine ⟨MI.cfrozen_mono_eta hρ hρ1 hη h.cfg, ?_, ?_,
    h.point_regular, h.pencil_regular⟩
  · exact h.point_cap.trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
  · exact h.pencil_cap.trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))

theorem PointExcess.mono_theta {ρ θ θ' d : ℝ} {N n : ℕ} {P : Finset Plane}
    (h : PointExcess ρ θ d N n P) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hθ : θ' ≤ θ) : PointExcess ρ θ' d N n P := by
  obtain ⟨k, hk, hexc⟩ := h
  refine ⟨k, hk, lt_of_le_of_lt ?_ hexc⟩
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
    (Real.rpow_nonneg (by positivity) _)

theorem Supercritical.mono_tau {ρ τ τ' : ℝ} {N n : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Supercritical ρ τ N n P T) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hτ : τ' ≤ τ) : Supercritical ρ τ' N n P T := by
  obtain ⟨a, b, hab, hbn, x, hx, hsuper⟩ := h
  refine ⟨a, b, hab, hbn, x, hx, lt_of_le_of_lt ?_ hsuper⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)

/-- Stronger excess thresholds restrict the sources, so a gain proved
at smaller positive allowances remains valid for the requested ones. -/
theorem SupercriticalTransfer.mono_allowances {s d θ θ' τ τ' γ : ℝ}
    (h : SupercriticalTransfer s d θ τ γ) (hθ : θ ≤ θ') (hτ : τ ≤ τ') :
    SupercriticalTransfer s d θ' τ' γ := by
  obtain ⟨e, η, he, hη, hbound⟩ := h
  refine ⟨e, η, he, hη, ?_⟩
  intro N hN
  obtain ⟨D, c, hD, hc, hDc⟩ := hbound N hN
  refine ⟨D, c, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 n hn1 hn2 P m T hsrc hexc hsuper
  exact hDc ρ hρ hρD hρ1 n hn1 hn2 P m T hsrc
    (hexc.mono_theta hρ hρ1.le hθ) (hsuper.mono_tau hρ hρ1.le hτ)

end Submission.Obl.br3_ren_wang.Narrow
