import Submission.Obl.k4_uncapped_native_capping.UWE.DepthGrid
import Submission.Obl.k4_quadratic_atlas_normalization.Thickness
import Submission.Obl.k4_clean_cover_graph_atlas.CleanCaps
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.WindowNumerics
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Interface

/-!
Choose the original coarse density depth from ONE fixed finite grid.
When the desired real window extends past depth zero, the original world
polynomial cap is used instead; no negative profile depth is requested.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open Submission.Obl.k4_uncapped_native_capping.UWE (coarseDepthGrid)

theorem coarse_window_depth_choice {N L r γ pad ε : ℝ}
    (hN : 1 ≤ N) (hr0 : 0 ≤ r) (hrL : r ≤ L)
    (hγ : 0 ≤ γ) (hpad : 0 ≤ pad) (hε : 0 < ε) (hround : 2 ≤ N ^ pad) :
    (∃ r₀ ∈ coarseDepthGrid L ε, 0 ≤ r₀ ∧ r₀ ≤ r ∧
      r - r₀ < γ + pad + ε ∧ delta N r * N ^ γ ≤ delta N r₀) ∨
      r < γ + pad := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  by_cases hdepth : 0 ≤ r - (γ + pad)
  · obtain ⟨r₀, hmem, hbelow, hgap⟩ :=
      Submission.Obl.k4_uncapped_native_capping.UWE.exists_coarseDepthGrid hε hdepth
        (show r - (γ + pad) ≤ L by linarith)
    have hr₀0 := (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid_bounds
      (hr0.trans hrL) hε hmem).1
    left
    refine ⟨r₀, hmem, hr₀0, by linarith, by linarith, ?_⟩
    exact (Submission.Obl.k4_quadratic_atlas_normalization.delta_absorb_power
      hN0 hround r γ).trans (Submission.Obl.k4_clean_cover_graph_atlas.delta_antitone hN hbelow)
  · exact Or.inr (by linarith)

theorem coarse_window_profile_power {N L r r₀ γ pad ε τ d₁ δ₀ : ℝ}
    {f : ℝ → ℝ} (hN : 1 ≤ N) (hd₁ : 0 ≤ d₁)
    (hprofile : ∀ s, 0 ≤ s → s ≤ L → |f s - f 0 - d₁ * s| ≤ δ₀ * L)
    (hr0 : 0 ≤ r) (hrL : r ≤ L) (hr₀0 : 0 ≤ r₀) (hr₀L : r₀ ≤ L)
    (hgap : r - r₀ ≤ γ + pad + ε) :
    N ^ (f r - f r₀ + τ + 2 * δ₀ * L) ≤
      N ^ (d₁ * γ + τ + 4 * δ₀ * L + d₁ * (pad + ε)) := by
  have hprof := profile_increment_le hprofile hr₀0 hr₀L hr0 hrL
  have hmul := mul_le_mul_of_nonneg_left hgap hd₁
  apply Real.rpow_le_rpow_of_exponent_le hN
  nlinarith

theorem zero_window_profile_power {N L r γ pad τ d₁ δ₀ : ℝ}
    {f : ℝ → ℝ} (hN : 1 ≤ N) (hL : 0 ≤ L) (hd₁ : 0 ≤ d₁)
    (hprofile : ∀ s, 0 ≤ s → s ≤ L → |f s - f 0 - d₁ * s| ≤ δ₀ * L)
    (hr0 : 0 ≤ r) (hrL : r ≤ L) (hgap : r ≤ γ + pad) :
    N ^ (f r - f 0 + τ + 2 * δ₀ * L) ≤
      N ^ (d₁ * γ + τ + 4 * δ₀ * L + d₁ * pad) := by
  have hprof := profile_increment_le hprofile le_rfl hL hr0 hrL
  have hmul := mul_le_mul_of_nonneg_left hgap hd₁
  apply Real.rpow_le_rpow_of_exponent_le hN
  nlinarith

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
