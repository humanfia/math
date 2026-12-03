-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/RobustChartAtoms.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.WindowProfile

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3ChartChain
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart
open scoped Classical

/-- Original mass restricted to an arbitrary selected event. It is NOT
renormalized, so global exceptional masses retain the original scale. -/
noncomputable def selectedIncidenceWeight {P : Finset Plane} {T : Plane → Finset Plane}
    (m : ℕ) (E : Finset (IΩ P T)) (ω : IΩ P T) : ℝ :=
  if ω ∈ E then unif P m else 0

/-- Actual full-profile inheritance excludes heavy ORIGINAL conditional
chart-prefix atoms on any original poverty event. No individual tube
probability, retained row size or retained regularity is assumed. -/
theorem uniform_original_chart_atoms {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (E : Finset (IΩ P T)) (I : ℝ),
      ∀ (a₀ k J j a qL : ℕ) (σ : ℝ), a₀ ≤ a → a + k ≤ qL → qL ≤ n →
      ρ ≤ mesh N qL → 0 < σ → σ ≤ mesh J j →
      cside N a₀ * mesh J j ≤ mesh N a →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      (∀ ω ∈ E, originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) →
      let w := selectedIncidenceWeight m E
      let g := tubeObservation N a₀ k P T
      let z := chartPrefixObservation N a₀ k J j σ P T
      let H := Real.log (((P.image (blockGrid N a)).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        originalWindowProfile N P (s / 2 - γ) a k - I - ε * Real.log (1 / ρ)
      (∑ ω : IΩ P T, if Real.exp (-H) * Submission.Lib.BR3Transport.fiberMass w g (g ω) ≤
          Submission.Lib.BR3Transport.fiberMass w (fun v => (z v, g v)) (z ω, g ω)
        then w ω else 0) < ρ ^ ζ := by
  obtain ⟨η, ζ₀, hη, hζ₀, hfamily⟩ :=
    uniform_robust_chart_profile hγ hs hs1 hbase hend (show 0 < ε / 4 by positivity)
  let ζ := min ζ₀ (ε / 4)
  have hζ : 0 < ζ := lt_min hζ₀ (by positivity)
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix hpoverty
  let w := selectedIncidenceWeight m E
  let g := tubeObservation N a₀ k P T
  let z := chartPrefixObservation N a₀ k J j σ P T
  let B := Real.log (((P.image (blockGrid N a)).card : ℝ)) -
    Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
    originalWindowProfile N P (s / 2 - γ) a k - I
  have hw : ∀ ω, 0 ≤ w ω := by
    intro ω
    dsimp only [w, selectedIncidenceWeight]
    split_ifs
    · exact (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le
    · exact le_rfl
  have hwle : ∀ ω, w ω ≤ unif P m := by
    intro ω
    dsimp only [w, selectedIncidenceWeight]
    split_ifs
    · exact le_rfl
    · exact (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le
  have hlogρ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hrecip : 1 / ρ ^ ζ = ρ ^ (-ζ) := by
    rw [Real.rpow_neg hρ.le, one_div]
  have hgap : -Real.log (Real.exp (-(B - ε * Real.log (1 / ρ)))) <
      B - ε / 2 * Real.log (1 / ρ) := by
    rw [Real.log_exp]
    nlinarith only [mul_pos hε hlogρ]
  have hrobust : ∀ q : IΩ P T → ℝ, (∀ ω, 0 ≤ q ω) →
      (∑ ω, q ω = 1) → (∀ ω, q ω ≤ (1 / ρ ^ ζ) * w ω) →
      B - ε / 2 * Real.log (1 / ρ) ≤ conditional (tableMeasure q) z g := by
    intro q hq hq1 hdom
    have hdomOld : ∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m := by
      intro ω
      rw [hrecip] at hdom
      exact (hdom ω).trans (mul_le_mul_of_nonneg_left (hwle ω) (by positivity))
    have hdom₀ : ∀ ω, q ω ≤ ρ ^ (-ζ₀) * unif P m := by
      intro ω
      exact (hdomOld ω).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
          (by have hh : ζ ≤ ζ₀ := min_le_left _ _; linarith only [hh]))
        (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le)
    have hinfo := hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ
      q hq hq1 hdom₀ a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix
    have hsupport (ω : IΩ P T) (hω : 0 < q ω) : ω ∈ E := by
      by_contra hnot
      have hh := hdom ω
      simp only [w, selectedIncidenceWeight, hnot, ite_false, mul_zero] at hh
      exact (not_lt_of_ge hh) hω
    have hupper := conditional_information_le_original_ratio_add_log_density
      (fun _ : IΩ P T => unif P m) q
      (fun _ => (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le) hq
      (sum_unif src.cfg.1 src.cfg.2.2.2.2.1
        (fun x hx => (src.cfg.2.2.2.2.2 x hx).1)) hq1
      (Real.rpow_pos_of_pos hρ (-ζ)) hdomOld g (cLab N qL P T) (cLab N a₀ P T)
    have havg : (∑ ω, q ω * originalObservationLogRatio
        (fun _ : IΩ P T => unif P m) g (cLab N qL P T) (cLab N a₀ P T) ω) ≤ I := by
      calc
        _ ≤ ∑ ω, q ω * I := by
          apply sum_le_sum
          intro ω _
          rcases (hq ω).eq_or_lt with hz | hpos
          · simp only [← hz, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left (hpoverty ω (hsupport ω hpos)) (hq ω)
        _ = I := by rw [← sum_mul, hq1, one_mul]
    have hlogK : Real.log (ρ ^ (-ζ)) = ζ * Real.log (1 / ρ) := by
      rw [Real.log_rpow hρ]
      simp only [one_div, Real.log_inv]
      ring
    rw [hlogK] at hupper
    have hdensity := mul_le_mul_of_nonneg_right (show ζ ≤ ε / 4 from min_le_right _ _) hlogρ.le
    dsimp only [B]
    linarith only [hinfo, hupper, havg, hdensity]
  have hmass := OriginalAtoms.heavy_mass_lt_of_robust_conditional_entropy w hw z g
    (Real.rpow_pos_of_pos hρ ζ) (Real.exp_pos (-(B - ε * Real.log (1 / ρ)))) hgap hrobust
  simpa only [w, g, z, B, Submission.Lib.BR3Transport.fiberMass, Prod.mk.injEq] using hmass

end Submission.Obl.br3_ren_wang.WeightedChart
