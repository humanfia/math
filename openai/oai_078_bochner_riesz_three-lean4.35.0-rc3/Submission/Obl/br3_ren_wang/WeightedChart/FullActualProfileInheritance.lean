-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullActualProfileInheritance.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.ChartEntropyTransfer
import Submission.Obl.br3_ren_wang.WeightedChart.FullOrdinaryInformation
import Submission.Obl.br3_ren_wang.Supercritical.ShortWindowCost

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_mono log_mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection
open MI SupercriticalChart.Chart

/-- The ACTUAL chart-prefix entropy inherits the FULL ordinary-window
profile cost, under EVERY sufficiently mildly dominated original law.
All profile, density, unresolved-window and finite geometry errors are
absorbed in `ε log(1/ρ)`. Tolerances and the partition bound precede `N`.
The supplied angular rate is certified only by ORIGINAL pencil prefixes;
the source pencil dimension and retained marginal may be different. -/
theorem uniform_actual_full_chart_profile_inheritance {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (hε : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (p : IΩ P T → ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      (∀ ω, p ω ≤ ρ ^ (-ζ) * unif P m) →
      ∀ (a₀ k J j a qL : ℕ) (σ : ℝ), a₀ ≤ a → a + k ≤ qL → qL ≤ n →
      ρ ≤ mesh N qL → 0 < σ → σ ≤ mesh J j →
      cside N a₀ * mesh J j ≤ mesh N a →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      ∃ part : SuperlinearPartition (gridLogProfile N P) a (a + k) K 0 (ε / 8),
      ∃ u v : ℕ, u ≤ v ∧ v ≤ K ∧
        Real.log (((P.image (blockGrid N a)).card : ℝ)) -
            Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
            fullOriginalWindowCost N P s γ a (a + k) (part.cut u) (part.cut v) -
            ε * Real.log (1 / ρ) ≤
          conditional (tableMeasure p) (chartPrefixObservation N a₀ k J j σ P T)
              (tubeObservation N a₀ k P T) +
            information (tableMeasure p) (tubeObservation N a₀ k P T)
              (cLab N qL P T) (cLab N a₀ P T) := by
  classical
  obtain ⟨K, hK, hparts⟩ := Supercritical.exists_dominated_full_coarse_partition_bound
    hγ hs hs1 hbase hend (show 0 < ε / 8 by positivity)
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let ℓ := ε / (8 * K)
  have hℓ : 0 < ℓ := div_pos hε (by positivity)
  obtain ⟨η, ζ₀, hη, hζ₀, hfamily⟩ := hparts ℓ (ε / 8) hℓ (by positivity)
  let ζ := min ζ₀ (ε / 8)
  have hζ : 0 < ζ := lt_min hζ₀ (by positivity)
  let C₀ := 1 + ε / 8 * Real.log 4 + Real.log 121
  let C := (K : ℝ) * C₀ + Real.log 2952 + Real.log 220
  refine ⟨K, hK, η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨D, hD, hchoice⟩ := hfamily N hN
  refine ⟨min D (Real.exp ((-2 * (C + 1)) / ε)),
    lt_min hD (Real.exp_pos _), ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ p hp hprob hdom
    a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix
  have hdom₀ : ∀ ω, p ω ≤ ρ ^ (-ζ₀) * unif P m := by
    intro ω
    exact (hdom ω).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
        (by have hh : ζ ≤ ζ₀ := min_le_left _ _; linarith only [hh]))
      (unif_pos src.cfg.1 src.cfg.2.2.2.2.1).le)
  obtain ⟨part, u, v, huv, hvK, hcost⟩ := hchoice ρ hρ
    (hρΔ.trans_le (min_le_left _ _)) hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ
    p hp hprob hdom₀ a (a + k) (by omega) (haq.trans hqn)
    (by simpa only [Nat.add_sub_cancel_left] using hprefix)
  have htransfer := actual_chart_entropy_transfer src ha₀ haq hqn hρq p hp hprob
    (Real.rpow_pos_of_pos hρ (-ζ)) hdom hσ hσr hfit
  have hterminal : ρ ≤ mesh N (part.cut K) := by
    rw [part.last]
    exact hρq.trans (mesh_mono N haq)
  have hshort := Supercritical.short_window_length_sum_le hρ hρ1 hℓ.le N K part.cut part.mono hterminal
  have hKℓ : (K : ℝ) * ℓ = ε / 8 := by
    dsimp only [ℓ]
    field_simp
  rw [hKℓ] at hshort
  have hlogρ : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ).mpr hρ1.le)
  have hlength : ((N : ℝ) * Real.log 2) * k ≤ Real.log (1 / ρ) := by
    have hh := Real.log_le_log hρ (hρq.trans (mesh_mono N (by omega : k ≤ qL)))
    rw [log_mesh] at hh
    simp only [one_div, Real.log_inv]
    nlinarith only [hh]
  have hprofile := mul_le_mul_of_nonneg_left hlength (by positivity : 0 ≤ ε / 4)
  have hdensity : ζ * Real.log (1 / ρ) ≤ ε / 8 * Real.log (1 / ρ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hlogρ
  have hconst : C ≤ ε / 2 * Real.log (1 / ρ) := by
    have hh := Real.log_lt_log hρ (hρΔ.trans_le (min_le_right _ _))
    rw [Real.log_exp] at hh
    have hm := mul_lt_mul_of_pos_right hh hε
    rw [div_mul_cancel₀ _ hε.ne'] at hm
    simp only [one_div, Real.log_inv]
    nlinarith only [hm.le]
  have hlogK : Real.log (ρ ^ (-ζ)) = ζ * Real.log (1 / ρ) := by
    rw [Real.log_rpow hρ]
    simp only [one_div, Real.log_inv]
    ring
  rw [hlogK] at htransfer
  have hcost' : fullOriginalWindowCost N P s γ a (a + k) (part.cut u) (part.cut v) -
      ε / 4 * (((N : ℝ) * Real.log 2) * k) - (K : ℝ) * C₀ -
      (∑ i ∈ range K, if ρ ≤ mesh N (part.cut (i + 1)) ∧
          wmesh N (part.cut i) (part.cut (i + 1)) ≤ ρ ^ ℓ then 0 else
        ((N : ℝ) * Real.log 2) * ((part.cut (i + 1) : ℝ) - part.cut i)) ≤
      information (tableMeasure p) (gLab N a (a + k) P T)
        (cLab N (a + k) P T) (cLab N a P T) := by
    rw [fullOriginalWindowCost_grid hN]
    dsimp only [C₀]
    convert hcost using 1 <;> push_cast <;> ring
  dsimp only [C] at hconst
  refine ⟨part, u, v, huv, hvK, ?_⟩
  nlinarith only [hcost', htransfer, hshort, hprofile, hdensity, hconst]

/-- A deterministic original full-window profile lower-bounds EVERY
dominated-law chart entropy plus its ACTUAL coarse information. This
form is ready for robust exclusion of heavy ORIGINAL conditional atoms. -/
theorem uniform_robust_full_chart_profile {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (p : IΩ P T → ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω, p ω = 1) →
      (∀ ω, p ω ≤ ρ ^ (-ζ) * unif P m) →
      ∀ (a₀ k J j a qL : ℕ) (σ : ℝ), a₀ ≤ a → a + k ≤ qL → qL ≤ n →
      ρ ≤ mesh N qL → 0 < σ → σ ≤ mesh J j →
      cside N a₀ * mesh J j ≤ mesh N a →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      Real.log (((P.image (blockGrid N a)).card : ℝ)) -
          Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
          fullOriginalWindowProfile N P s γ a k - ε * Real.log (1 / ρ) ≤
        conditional (tableMeasure p) (chartPrefixObservation N a₀ k J j σ P T)
            (tubeObservation N a₀ k P T) +
          information (tableMeasure p) (tubeObservation N a₀ k P T)
            (cLab N qL P T) (cLab N a₀ P T) := by
  obtain ⟨K, hK, η, ζ, hη, hζ, hfamily⟩ :=
    uniform_actual_full_chart_profile_inheritance hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ p hp hprob hdom
    a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix
  obtain ⟨part, u, v, huv, hvK, hcost⟩ := hchoice ρ hρ hρΔ hρ1 n hscale
    s₀ d P m T hs₀ hs₀1 src hΩ p hp hprob hdom a₀ k J j a qL σ
    ha₀ haq hqn hρq hσ hσr hfit hprefix
  have hmin := fullOriginalWindowProfile_le N P s γ
    (part.bounds u (huv.trans hvK)).1 (part.mono u v huv hvK) (part.bounds v hvK).2
  linarith only [hcost, hmin]

end Submission.Obl.br3_ren_wang.WeightedChart
