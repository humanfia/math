-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/ActualJointProfileSource.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.JointProfileSource
import Submission.Obl.br3_ren_wang.WeightedChart.ActualTubeSource

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Supercritical (RegularSource)
open SupercriticalChart.Chart
open scoped Classical

/-- The actual rounded tube coordinates admit ONE regular source and ONE
old-atom law preserving both full original profiles. Only literal original
conditional count caps enter. The clock and all cutoffs precede the source. -/
theorem exists_actual_tube_source_with_both_profiles {C τ κ : ℝ}
    (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hκ : 0 < κ) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ (N a k : ℕ) (ρ : ℝ) (P : Finset Plane),
      ∀ {Ω : Type} [Fintype Ω] (G F : Finset Ω) (oldPt oldLn : Ω → Plane) (H A : ℕ → ℝ),
        G.Nonempty → (G.card : ℝ) ≤ σ ^ (-C) → F ⊆ G →
        σ ^ κ * G.card ≤ (F.card : ℝ) →
        ρ ≤ twidth N a k → ρ / (4 * twidth N a k) ≤ σ →
        (∀ ω ∈ G, oldPt ω ∈ P) →
        (∀ ω ∈ G, |residual (oldPt ω) (oldLn ω)| ≤ ρ) →
      let pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
      let ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)

      (∀ j ≤ n, ∀ b : Fin 2 → ℤ,
        ((F.filter (fun ω => blockGrid J j (pt ω) = b)).card : ℝ) ≤
          Real.exp (-H j) * F.card) →
      (∀ j ≤ n, 0 < A j) →
      (∀ j ≤ n, ∀ y ∈ G.image pt, ∀ z : Plane,
        ((G.filter (fun ω => pt ω = y ∧ dist (ln ω) z ≤ 2 * mesh J j)).card : ℝ) ≤
          A j * (G.filter (fun ω => pt ω = y)).card) →
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ RegularSource (8 * σ) 0 0 0 J n Q m W ∧ Q ⊆ G.image pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ G.image (fun x => (pt x, ln x)) ∧
          K ≤ (G.filter (fun x => (pt x, ln x) = (y, l))).card) ∧
        σ ^ (τ + 2 * κ) * G.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ y ∈ Q, Q.card * ((G.filter (fun x => pt x = y)).card : ℝ) ≤
          (386 * σ ^ (-(2 * κ))) * G.card) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ σ ^ (-(τ + 2 * κ)) * atomLaw G ω) ∧
        (∀ ω, 0 < q ω → ω ∈ F) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (pt ω, ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) ∧
        (∀ j ≤ n, H j - (τ + 2 * κ) * Real.log (1 / σ) ≤
          Real.log ((Q.image (blockGrid J j)).card : ℝ)) ∧
        (∀ j ≤ n, ∀ y ∈ Q,
          -Real.log (A j) - (τ + 4 * κ) * Real.log (1 / σ) - Real.log 386 ≤
            Real.log (((W y).image (blockGrid J j)).card : ℝ)) := by
  classical
  obtain ⟨J, hJ, D₀, hD₀, hD₀1, hreg⟩ :=
    exists_regular_chart_with_both_profiles hC hτ hτ1 hκ
  refine ⟨J, hJ, min D₀ (1 / 4), lt_min hD₀ (by norm_num),
    (min_le_left _ _).trans hD₀1, ?_⟩
  intro σ hσ hσD
  have hσ4 : σ ≤ 1 / 4 := hσD.le.trans (min_le_right _ _)
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg σ hσ (hσD.trans_le (min_le_left _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro N a k ρ P Ω _ G F oldPt oldLn H A hG hcap hFG hlarge hwidth hmesh hpt hinc
  let Pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
  let Ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
  dsimp only
  intro hpoint hA hball
  obtain ⟨hbox, hsep, hlbox, hlsep, hinc'⟩ :=
    actual_tube_chart_geometry G oldPt oldLn N a k ρ σ P hσ hσ4 hwidth hmesh hpt hinc
  exact hchoice G F Pt Ln H A hG hcap hFG hlarge hbox hsep hlbox hlsep hinc'
    hpoint hA hball

end Submission.Obl.br3_ren_wang.WeightedChart
