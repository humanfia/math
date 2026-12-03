import Submission.Obl.br3_ren_wang.WeightedChart.ActualProfileInheritance

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI SupercriticalChart.Chart

def originalWindowCuts (a k : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc a (a + k)).product (Icc a (a + k))).filter (fun q => q.1 ≤ q.2)

theorem originalWindowCuts_nonempty (a k : ℕ) : (originalWindowCuts a k).Nonempty := by
  refine ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ?_, le_rfl⟩⟩
  exact ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

/-- The full three-branch ordinary-window profile, minimizing over ALL
original grid cuts rather than replacing it by one lower prefix slope. -/
noncomputable def originalWindowProfile (N : ℕ) (P : Finset Plane) (κ : ℝ) (a k : ℕ) : ℝ :=
  (originalWindowCuts a k).inf' (originalWindowCuts_nonempty a k)
    (fun q => originalWindowCost N P κ a (a + k) q.1 q.2)

theorem originalWindowProfile_le (N : ℕ) (P : Finset Plane) (κ : ℝ)
    {a k u v : ℕ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ a + k) :
    originalWindowProfile N P κ a k ≤ originalWindowCost N P κ a (a + k) u v := by
  have hmem : (u, v) ∈ originalWindowCuts a k := mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨hau, huv.trans hvb⟩, mem_Icc.mpr ⟨hau.trans huv, hvb⟩⟩, huv⟩
  exact Finset.inf'_le (fun q : ℕ × ℕ => originalWindowCost N P κ a (a + k) q.1 q.2) hmem

/-- A deterministic original full-window profile lower-bounds EVERY
dominated-law chart entropy plus its ACTUAL coarse information. This
form is ready for robust exclusion of heavy ORIGINAL conditional atoms. -/
theorem uniform_robust_chart_profile {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s < 1)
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
          originalWindowProfile N P (s / 2 - γ) a k - ε * Real.log (1 / ρ) ≤
        conditional (tableMeasure p) (chartPrefixObservation N a₀ k J j σ P T)
            (tubeObservation N a₀ k P T) +
          information (tableMeasure p) (tubeObservation N a₀ k P T)
            (cLab N qL P T) (cLab N a₀ P T) := by
  obtain ⟨K, hK, η, ζ, hη, hζ, hfamily⟩ :=
    uniform_actual_chart_profile_inheritance hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ p hp hprob hdom
    a₀ k J j a qL σ ha₀ haq hqn hρq hσ hσr hfit hprefix
  obtain ⟨part, u, v, huv, hvK, hcost⟩ := hchoice ρ hρ hρΔ hρ1 n hscale
    s₀ d P m T hs₀ hs₀1 src hΩ p hp hprob hdom a₀ k J j a qL σ
    ha₀ haq hqn hρq hσ hσr hfit hprefix
  have hmin := originalWindowProfile_le N P (s / 2 - γ)
    (part.bounds u (huv.trans hvK)).1 (part.mono u v huv hvK) (part.bounds v hvK).2
  linarith only [hcost, hmin]

end Submission.Obl.br3_ren_wang.WeightedChart
