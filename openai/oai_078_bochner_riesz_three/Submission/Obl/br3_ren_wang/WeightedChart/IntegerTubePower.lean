-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/IntegerTubePower.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.UniformProfileIntegerTubeCount
import Submission.Obl.br3_ren_wang.WindowPowerConversion

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open MI
open scoped Classical

/-- A finite tube scheme with positive gain realizes an actual ORIGINAL
power gain. All cuts and both profiles use original block units. Source
and certificate allowances precede N; the explicit positive coefficient
is independent of the coarse and fine exponents, for finite catalogs. -/
theorem uniform_tube_power_from_integer_cost {γ s α β t g : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      d ≤ 2 → Supercritical.Source ρ η s d N n P m T →
      ∀ a k : ℕ, a + k ≤ H → g * H ≤ (H : ℝ) - a - k →
      ∀ x₀ ∈ P,
      (∀ j ≤ k, α * j ≤ gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η * H) →
      (∀ u : ℕ, k ≤ u → a + u ≤ H →
        β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η * H) →
      ∀ (h : ℕ → ℝ) (C : ℝ),
      (∀ j ≤ H, ((N : ℝ) * Real.log 2) * h j =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) →
      (∀ oP oQ u v p q r z : ℕ,
        oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
        a + u ≤ p → p ≤ q → q ≤ a + u + k →
        a + v ≤ r → r ≤ z → z ≤ a + v + k →
        (t + g) * H ≤ fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v p q r z) →
      Real.exp (-3 * (t + g) * ((N : ℝ) * Real.log 2)) *
        ρ ^ (-(t + 3 * g / 4)) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨η, hη, hfamily⟩ := uniform_profile_integer_tube_count
    hγ hs hs1 hα hα1 hβ hβ1 hbase hend
    (show 0 < g / 4 by positivity) (show 0 < g / 2 by positivity)
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hcount⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src a k hfit hlength x₀ hx₀
    hcoarse htail h C hmatch hgain
  have hB : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
  have hscaleρ : mesh N n ≤ ρ := hscale.trans (by linarith only [hρ])
  have hprec := original_precision_le_depth hρ hscaleρ
  have hn2 : (n : ℝ) ≤ 2 * H := by
    have hh : (n : ℝ) ≤ H + 3 := by exact_mod_cast hnH
    have hh' : (3 : ℝ) ≤ H := by exact_mod_cast hH
    linarith only [hh, hh']
  have hclock := mul_le_mul_of_nonneg_right hn2 hB
  have hclock2 : Real.log (1 / ρ) ≤ 2 * ((N : ℝ) * Real.log 2) * H := by
    nlinarith only [hprec, hclock]
  have hdepth : (g / 2) * Real.log (1 / ρ) ≤
      ((H : ℝ) - a - k) * ((N : ℝ) * Real.log 2) := by
    have hh := mul_le_mul_of_nonneg_left hclock2 (show 0 ≤ g / 2 by positivity)
    have hh' := mul_le_mul_of_nonneg_right hlength hB
    nlinarith only [hh, hh']
  have hlog := hcount ρ hρ hρΔ hρ1 n hscale d P m T hd src a k H hHn hρH hfit hdepth
    x₀ hx₀ hcoarse htail h C ((t + g) * H) hmatch hgain
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr src.cfg.2.2.2.2.1
  have hL : 0 < ((P.biUnion T).card : ℝ) := by
    have hh := card_le_card (subset_biUnion_of_mem T hx₀)
    rw [(src.cfg.2.2.2.2.2 x₀ hx₀).1] at hh
    exact Nat.cast_pos.mpr (src.cfg.2.2.2.2.1.trans_le hh)
  have hpower := ControlledWindowInformation.power_bound_of_profile_gain_and_log_error
    hρ hm hL (show 0 ≤ g / 4 by positivity)
    (show 0 ≤ t + g - g / 4 by linarith only [ht, hg]) hscaleρ hnH
    (le_refl ((t + g) * ((N : ℝ) * Real.log 2) * H))
    (by nlinarith only [hlog])
  have heq : t + g - g / 4 = t + 3 * g / 4 := by ring
  simpa only [heq] using hpower

end Submission.Obl.br3_ren_wang.WeightedChart
