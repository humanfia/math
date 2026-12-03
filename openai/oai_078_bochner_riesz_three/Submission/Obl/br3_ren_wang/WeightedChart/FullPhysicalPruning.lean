-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullPhysicalPruning.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullPrefixPruning
import Submission.Obl.br3_ren_wang.WeightedChart.WholeCellRetention
import Submission.Obl.br3_ren_wang.WeightedChart.PhysicalParent

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3ChartChain
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open MI
open scoped Classical

/-- One original subset satisfies every resolved native prefix cap with
its EXPLICIT physical original parent. The actual full profile and original
coarse-information poverty are retained, without any parent-map callback. -/
theorem uniform_physical_full_chart_caps {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (E : Finset (IΩ P T)) (I : ℝ),
      ∀ (a₀ k J qL : ℕ) (σ : ℝ) (S : Finset ℕ),
      qL ≤ n → ρ ≤ mesh N qL → 0 < σ → a₀ + k ≤ qL →
      (∀ j ∈ S, σ ≤ mesh J j) →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      (∀ ω ∈ E, originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) →
      let g := tubeObservation N a₀ k P T
      let z := fun j => chartPrefixObservation N a₀ k J j σ P T
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        fullOriginalWindowProfile N P s γ (chartParentLevel N a₀ k qL J j) k - I - ε * Real.log (1 / ρ)
      ∃ R ⊆ E,
        (1 / 2 : ℝ) * E.card - S.card * ρ ^ ζ * P.card * m ≤ R.card ∧
        (∀ b : IΩ P T, (R.filter (fun ω => g ω = b)).Nonempty →
          (1 / 2 : ℝ) * (E.filter (fun ω => g ω = b)).card ≤
            (R.filter (fun ω => g ω = b)).card) ∧
        ∀ ω ∈ R, ∀ j ∈ S,
          ((R.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ) ≤
            2 * Real.exp (-H j) * (R.filter (fun v => g v = g ω)).card := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_simultaneous_full_chart_caps hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J qL σ S hqn hρq hσ hlength hresolve hprefix hpoverty
  exact hchoice ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J qL σ S (chartParentLevel N a₀ k qL J) hqn hρq hσ
    (by
      intro j hj
      obtain ⟨hlo, hhi, hfit⟩ := chartParentLevel_bounds N a₀ k qL J j hlength
      exact ⟨hlo, hhi, hresolve j hj, hfit⟩)
    hprefix hpoverty

/-- Actual original-profile pruning AND large ORIGINAL reference-tube
fractions on ONE retained set. Whole selected fibers keep all point caps
unchanged. There is no inverse-theta loss or tube-count factor. -/
theorem uniform_large_physical_full_chart_caps {γ s ε : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧
      ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 →
      ∀ (s₀ d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      0 ≤ s₀ → s₀ ≤ 1 → Supercritical.RegularSource ρ η s₀ d N n P m T →
      ∀ (_ : Nonempty (IΩ P T)) (G E : Finset (IΩ P T)) (I θ : ℝ), E ⊆ G → 0 ≤ θ →
      ∀ (a₀ k J qL : ℕ) (σ : ℝ) (S : Finset ℕ),
      qL ≤ n → ρ ≤ mesh N qL → 0 < σ → a₀ + k ≤ qL →
      (∀ j ∈ S, σ ≤ mesh J j) →
      (∀ x ∈ P, ∀ t ≤ k,
        (((T x).image (blockGrid N 0)).card : ℝ) ≤
          ρ ^ (-η) * (mesh N t) ^ s * ((T x).image (blockGrid N t)).card) →
      (∀ ω ∈ E, originalObservationLogRatio (fun _ : IΩ P T => unif P m)
        (tubeObservation N a₀ k P T) (cLab N qL P T) (cLab N a₀ P T) ω ≤ I) →
      let g := tubeObservation N a₀ k P T
      let z := fun j => chartPrefixObservation N a₀ k J j σ P T
      let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
        Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
        fullOriginalWindowProfile N P s γ (chartParentLevel N a₀ k qL J j) k - I - ε * Real.log (1 / ρ)
      ∃ R ⊆ E,
        (1 / 2 : ℝ) * E.card - S.card * ρ ^ ζ * P.card * m - θ * G.card ≤ R.card ∧
        (∀ b : IΩ P T, (R.filter (fun ω => g ω = b)).Nonempty →
          θ * ((G.filter (fun ω => g ω = b)).card : ℝ) ≤
            (R.filter (fun ω => g ω = b)).card ∧
          (1 / 2 : ℝ) * (E.filter (fun ω => g ω = b)).card ≤
            (R.filter (fun ω => g ω = b)).card) ∧
        ∀ ω ∈ R, ∀ j ∈ S,
          ((R.filter (fun v => z j v = z j ω ∧ g v = g ω)).card : ℝ) ≤
            2 * Real.exp (-H j) * (R.filter (fun v => g v = g ω)).card := by
  obtain ⟨η, ζ, hη, hζ, hfamily⟩ := uniform_physical_full_chart_caps hγ hs hs1 hbase hend hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hchoice⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ G E I θ hEG hθ
    a₀ k J qL σ S hqn hρq hσ hlength hresolve hprefix hpoverty
  let g := tubeObservation N a₀ k P T
  let z := fun j => chartPrefixObservation N a₀ k J j σ P T
  let H := fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a₀ k qL J j))).card : ℝ)) -
    Real.log (((P.image (blockGrid N a₀)).card : ℝ)) +
    fullOriginalWindowProfile N P s γ (chartParentLevel N a₀ k qL J j) k - I - ε * Real.log (1 / ρ)
  obtain ⟨F, hFE, hsizeF, hrowsF, hcapsF⟩ := hchoice
    ρ hρ hρΔ hρ1 n hscale s₀ d P m T hs₀ hs₀1 src hΩ E I
    a₀ k J qL σ S hqn hρq hσ hlength hresolve hprefix hpoverty
  obtain ⟨R, hRF, hsizeR, hrowsR⟩ := exists_whole_reference_cells G F (hFE.trans hEG) g hθ
  refine ⟨R, hRF.trans hFE, ?_, ?_, ?_⟩
  · linarith only [hsizeF, hsizeR]
  · intro b hb
    have hFb : (F.filter (fun ω => g ω = b)).Nonempty :=
      hb.mono (filter_subset_filter _ hRF)
    have hrow := hrowsF b hFb
    rw [← (hrowsR b hb).2] at hrow
    exact ⟨(hrowsR b hb).1, hrow⟩
  · exact joint_caps_of_whole_cells F R hRF g z S (fun j => 2 * Real.exp (-H j))
      (fun b hb => (hrowsR b hb).2) hcapsF

end Submission.Obl.br3_ren_wang.WeightedChart
