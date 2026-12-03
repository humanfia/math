-- Integrated from this LOT tree, o005/x0093, commit 6b754363,
-- Narrow/ReservedProfiles.lean; original attribution is retained.
import Submission.Obl.br3_ren_wang.Narrow.OriginalProfiles

namespace Submission.Obl.br3_ren_wang.Narrow

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior

/-- Discarding at most three terminal blocks preserves the finite
profile class after a fixed block error is absorbed into the horizon.
No error is accumulated separately at each prefix. -/
theorem FiniteOriginalProfiles.reserve {s d η E ε : ℝ} {n H : ℕ} {h f : ℕ → ℝ}
    (hp : FiniteOriginalProfiles s d η E n h f)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hη : 0 ≤ η) (hηε : η ≤ ε / 4)
    (hH : 3 ≤ H) (hHn : H ≤ n) (hnH : n ≤ H + 3)
    (hE : E ≤ ε * H) (hεH : 12 ≤ ε * H) :
    FiniteOriginalProfiles s d ε (ε * H) H h f := by
  have hnH' : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hH' : (3 : ℝ) ≤ H := by exact_mod_cast hH
  have hn2 : (n : ℝ) ≤ 2 * H := by linarith only [hnH', hH']
  have hηn : η * n ≤ ε / 2 * H := by
    have hh := mul_le_mul_of_nonneg_left hn2 hη
    have hh' := mul_le_mul_of_nonneg_right hηε (Nat.cast_nonneg H)
    nlinarith only [hh, hh']
  have hdstep : d * n ≤ d * H + 6 := by
    have hh := mul_le_mul_of_nonneg_left hnH' hd
    nlinarith only [hh, hd2]
  have hsstep : s * n ≤ s * H + 6 := by
    have hh := mul_le_mul_of_nonneg_left hnH' hs
    nlinarith only [hh, hs1]
  refine ⟨hp.point_zero, hp.pencil_zero,
    (fun a b hab hb => hp.point_mono a b hab (hb.trans hHn)),
    (fun a b hab hb => hp.pencil_mono a b hab (hb.trans hHn)),
    (fun a b hab hb => hp.point_growth a b hab (hb.trans hHn)), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab hb
    have hh := hp.pencil_growth a b hab (hb.trans hHn)
    linarith only [hh, hE]
  · intro k hk
    have hh := hp.point_lower k (hk.trans hHn)
    nlinarith only [hh, hηn, hE, hεH]
  · intro k hk
    have hh := hp.pencil_lower k (hk.trans hHn)
    nlinarith only [hh, hηn, hE, hεH]
  · have hh := hp.point_mono H n hHn le_rfl
    have hh' := hp.point_terminal
    nlinarith only [hh, hh', hdstep, hηn, hεH]
  · have hh := hp.pencil_mono H n hHn le_rfl
    have hh' := hp.pencil_terminal
    nlinarith only [hh, hh', hsstep, hηn, hεH]

/-- A point excess before the original terminal remains an excess on
the reserved horizon, with at most six point blocks and the explicit
original root error lost. -/
theorem FiniteOriginalProfiles.reserve_point_excess
    {s d η E θ C : ℝ} {n H : ℕ} {h f : ℕ → ℝ}
    (hp : FiniteOriginalProfiles s d η E n h f) (hd : 0 ≤ d)
    (hHn : H ≤ n) (hnH : n ≤ H + 3)
    (hbudget : 2 * (C + 6) ≤ θ * H)
    (hexcess : ∃ k ≤ n, d * k + θ * H - C < h k) :
    ∃ j ≤ H, d * j + (θ / 2) * H ≤ h j := by
  obtain ⟨k, hk, he⟩ := hexcess
  let j := min k H
  have hjk : j ≤ k := Nat.min_le_left _ _
  have hjH : j ≤ H := Nat.min_le_right _ _
  have hgap : k ≤ j + 3 := by dsimp only [j]; omega
  have hgap' : (k : ℝ) ≤ j + 3 := by exact_mod_cast hgap
  have hgrowth := hp.point_growth j k hjk hk
  have hdjk := mul_le_mul_of_nonneg_left (show (j : ℝ) ≤ k by exact_mod_cast hjk) hd
  refine ⟨j, hjH, ?_⟩
  nlinarith only [he, hgap', hgrowth, hdjk, hbudget]

/-- A post-block precision threshold forces every horizon within three
blocks of the finest source depth past any prescribed finite bound. -/
theorem exists_small_resolved_horizon {N : ℕ} (hN : 0 < N) (K : ℕ) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < Δ →
      ∀ n H : ℕ, mesh N n ≤ ρ → n ≤ H + 3 → K ≤ H := by
  let B := (N : ℝ) * Real.log 2
  have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))
  refine ⟨Real.exp (-B * ((K : ℝ) + 4)), Real.exp_pos _, ?_⟩
  intro ρ hρ hρΔ n H hscale hnH
  have hlog := Real.log_lt_log hρ hρΔ
  rw [Real.log_exp] at hlog
  have hprec := MI.original_precision_le_depth hρ hscale
  rw [one_div, Real.log_inv] at hprec
  have hnH' : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
  have hbound := mul_le_mul_of_nonneg_left hnH' hB.le
  have hKH : B * K ≤ B * H := by
    dsimp only [B] at *
    nlinarith only [hlog, hprec, hbound, hB.le]
  exact_mod_cast le_of_mul_le_mul_left hKH hB

end Submission.Obl.br3_ren_wang.Narrow
