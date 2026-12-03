import Submission.Obl.br3_ren_wang.Supercritical.DominatedWindowInformation
import Submission.Obl.br3_ren_wang.Supercritical.WindowDensityBudgets

namespace Submission.Obl.br3_ren_wang.Supercritical

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)
open MI

/-- An ordinary-window rate on every later small-power-dominated law.
Only the ORIGINAL configuration needs exact populations. -/
def DominatedWindowInformationAt (σ v r ℓ ε η ζ : ℝ) (N : ℕ) (D : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
  ∀ n a b : ℕ, a ≤ b → b ≤ n → mesh N n ≤ ρ / 4 →
    ρ ≤ mesh N b → wmesh N a b ≤ ρ ^ ℓ →
  ∀ (s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
    0 ≤ s → s ≤ 1 → RegularSource ρ η s d N n P m T →
    (∀ k : ℕ, a ≤ k → k ≤ b →
      v * ((k : ℝ) - a) ≤ gridLogProfile N P k - gridLogProfile N P a) →
    (∀ x ∈ P, ∀ j ≤ b - a,
      (((T x).image (blockGrid N 0)).card : ℝ) ≤
        ρ ^ (-η) * (mesh N j) ^ σ * ((T x).image (blockGrid N j)).card) →
    ∀ (_ : Nonempty (IΩ P T)) (q : IΩ P T → ℝ),
      (∀ ω, 0 ≤ q ω) → (∑ ω, q ω = 1) →
      (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) →
      (r - ε) * Real.log (1 / wmesh N a b) - Real.log 2 ≤
        information (tableMeasure q) (gLab N a b P T) (cLab N b P T) (cLab N a P T)

/-- A finite grid of ACTUAL incidence rates gives uniformly controlled
ordinary information on all later dominated laws. The source tolerance
and allowed density power BOTH precede the block length. -/
theorem uniform_finite_dominated_window_rates (K : ℕ) (σ v r : ℕ → ℝ)
    (hσ : ∀ i < K, 0 ≤ σ i) (hσ1 : ∀ i < K, σ i ≤ 1)
    (hv : ∀ i < K, 0 ≤ v i) (hv2 : ∀ i < K, v i ≤ 2)
    (hr2 : ∀ i < K, r i ≤ 2) (hR : ∀ i < K, RFrozen (σ i) (v i) (r i))
    {ℓ ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) :
    ∃ η ζ : ℝ, 0 < η ∧ 0 < ζ ∧ ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ i < K, DominatedWindowInformationAt (σ i) (v i) (r i) ℓ ε η ζ N D := by
  obtain ⟨η, ξ, hη, hξ, hfamily⟩ := uniform_finite_power_window_likelihood K σ v r
    hσ hσ1 hv hv2 hr2 hR hℓ (show 0 < ε / 4 by positivity)
  obtain ⟨ζ, D₀, hζ, hD₀, hbudget⟩ := exists_window_density_budget hξ hℓ hε
  refine ⟨η, ζ, hη, hζ, ?_⟩
  intro N hN
  obtain ⟨D₁, hD₁, hchoice⟩ := hfamily N hN
  refine ⟨min D₁ D₀, lt_min hD₁ hD₀, ?_⟩
  intro i hi ρ hρ hρD hρ1 n a b hab hb hscale hρmesh hwindow s d P m T
    hs hs1 hsrc hlower hprefix hΩ q hq hq1 hdom
  letI := hΩ
  obtain ⟨hsmall, hcost⟩ := hbudget ρ (wmesh N a b) (r i) hρ
    (hρD.trans_le (min_le_right _ _)) hρ1 (wmesh_pos N a b) hwindow (hr2 i hi)
  have hK : 1 ≤ ρ ^ (-ζ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hw := (hchoice i hi).dominated_information_ge hρ
    (hρD.trans_le (min_le_left _ _)) hρ1 hℓ hab hb hscale hρmesh hwindow
    hs hs1 hsrc hlower hprefix q hq hq1 hK hdom hsmall
  exact hcost.trans hw

end Submission.Obl.br3_ren_wang.Supercritical
