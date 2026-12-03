-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/ActualTubeSource.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.EightConfiguration
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeLabels

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (roundGrid_separated)
open SupercriticalChart.Chart

/-- The literal rounded tube maps have the required chart geometry on
ANY original subset. These facts are independent of later population or
profile selection, so both constructors use the same actual maps. -/
theorem actual_tube_chart_geometry
    {Ω : Type} [Fintype Ω] (H : Finset Ω) (oldPt oldLn : Ω → Plane)
    (N a k : ℕ) (ρ σ : ℝ) (P : Finset Plane)
    (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4)
    (hwidth : ρ ≤ twidth N a k) (hmesh : ρ / (4 * twidth N a k) ≤ σ)
    (hpt : ∀ ω ∈ H, oldPt ω ∈ P)
    (hinc : ∀ ω ∈ H, |residual (oldPt ω) (oldLn ω)| ≤ ρ) :
    let Pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
    let Ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
    (∀ y ∈ H.image Pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1) ∧
    (∀ y ∈ H.image Pt, ∀ y' ∈ H.image Pt, y ≠ y' → σ ≤ dist y y') ∧
    (∀ y ∈ H.image Pt, ∀ l ∈ row (H.image (fun ω => (Pt ω, Ln ω))) y,
      |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ y ∈ H.image Pt, ∀ l ∈ row (H.image (fun ω => (Pt ω, Ln ω))) y,
      ∀ l' ∈ row (H.image (fun ω => (Pt ω, Ln ω))) y,
      l ≠ l' → σ ≤ dist l l') ∧
    (∀ ω ∈ H, |Pt ω 1 - Ln ω 0 * Pt ω 0 - Ln ω 1| ≤ 8 * σ) := by
  classical
  have hσ1 : σ ≤ 1 := by linarith
  let Pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
  let Ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
  have hbox : ∀ y ∈ H.image Pt, |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
    intro y hy
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
    exact chartPt_box hσ hσ4 hwidth (hpt ω hω) (hinc ω hω)
  have hsep : ∀ y ∈ H.image Pt, ∀ y' ∈ H.image Pt, y ≠ y' → σ ≤ dist y y' := by
    intro y hy y' hy' hne
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
    obtain ⟨ω', hω', rfl⟩ := mem_image.mp hy'
    exact roundGrid_separated hσ _ _ hne
  have hlbox : ∀ y ∈ H.image Pt, ∀ l ∈ row (H.image (fun ω => (Pt ω, Ln ω))) y,
      |l 0| ≤ 1 ∧ |l 1| ≤ 1 := by
    intro y hy l hl
    obtain ⟨ω, hω, he⟩ := mem_image.mp ((mem_row _ _ _).mp hl)
    have heL : Ln ω = l := congrArg Prod.snd he
    rw [← heL]
    exact chartLn_box hσ hσ4 (oldPt ω) (oldLn ω)
  have hlsep : ∀ y ∈ H.image Pt, ∀ l ∈ row (H.image (fun ω => (Pt ω, Ln ω))) y,
      ∀ l' ∈ row (H.image (fun ω => (Pt ω, Ln ω))) y, l ≠ l' → σ ≤ dist l l' := by
    intro y hy l hl l' hl' hne
    obtain ⟨ω, hω, he⟩ := mem_image.mp ((mem_row _ _ _).mp hl)
    obtain ⟨ω', hω', he'⟩ := mem_image.mp ((mem_row _ _ _).mp hl')
    have heL : Ln ω = l := congrArg Prod.snd he
    have heL' : Ln ω' = l' := congrArg Prod.snd he'
    rw [← heL, ← heL']
    have hneL : Ln ω ≠ Ln ω' := by rw [heL, heL']; exact hne
    exact roundGrid_separated hσ _ _ hneL
  have hinc' : ∀ ω ∈ H, |Pt ω 1 - Ln ω 0 * Pt ω 0 - Ln ω 1| ≤ 8 * σ := by
    intro ω hω
    exact chartPt_chartLn_incident hσ hσ1 hmesh hwidth (hpt ω hω) (hinc ω hω)
  exact ⟨hbox, hsep, hlbox, hlsep, hinc'⟩

/-- The actual rounded zoomed-tube maps admit an exactly regular chart
source with its law on the old atoms. Both initial dimensions may be zero:
ordinary chart windows later use the actual exact point and pencil profiles.
No global positive chart dimension or chart lower ball law is assumed. -/
theorem exists_actual_tube_source {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ σ : ℝ, 0 < σ → σ < D → ∃ n : ℕ,
        mesh J n ≤ (8 * σ) / 4 ∧ (8 * σ) / 4 < mesh J (n - 1) ∧
      ∀ (N a k : ℕ) (ρ : ℝ) (P : Finset Plane),
      ∀ {Ω : Type} [Fintype Ω] (H : Finset Ω) (oldPt oldLn : Ω → Plane),
        H.Nonempty → (H.card : ℝ) ≤ σ ^ (-C) →
        ρ ≤ twidth N a k → ρ / (4 * twidth N a k) ≤ σ →
        (∀ ω ∈ H, oldPt ω ∈ P) →
        (∀ ω ∈ H, |residual (oldPt ω) (oldLn ω)| ≤ ρ) →
      let Pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
      let Ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
      ∃ (Q : Finset Plane) (m K : ℕ) (W : Plane → Finset Plane) (q : Ω → ℝ),
        0 < m ∧ 0 < K ∧ Supercritical.RegularSource (8 * σ) τ 0 0 J n Q m W ∧
        Q ⊆ H.image Pt ∧
        (∀ y ∈ Q, ∀ l ∈ W y, (y, l) ∈ H.image (fun ω => (Pt ω, Ln ω)) ∧
          K ≤ (H.filter (fun ω => (Pt ω, Ln ω) = (y, l))).card) ∧
        σ ^ τ * H.card ≤ K * m * (Q.card : ℝ) ∧
        (∀ ω, 0 ≤ q ω) ∧ (∑ ω, q ω = 1) ∧
        (∀ ω, q ω ≤ σ ^ (-τ) * atomLaw H ω) ∧
        (∀ y l : Plane, fiberMass q (fun ω => (Pt ω, Ln ω)) (y, l) =
          if y ∈ Q ∧ l ∈ W y then 1 / ((m : ℝ) * Q.card) else 0) := by
  classical
  obtain ⟨J, hJ, D₀, hD₀, hD₀1, hreg⟩ := exists_eight_chart_regularization hC hτ hτ1
  refine ⟨J, hJ, min D₀ (1 / 4), lt_min hD₀ (by norm_num),
    (min_le_left _ _).trans hD₀1, ?_⟩
  intro σ hσ hσD
  have hσ4 : σ ≤ 1 / 4 := hσD.le.trans (min_le_right _ _)
  have hσ1 : σ ≤ 1 := by linarith
  obtain ⟨n, hscale, hprev, hchoice⟩ := hreg σ hσ (hσD.trans_le (min_le_left _ _))
  refine ⟨n, hscale, hprev, ?_⟩
  intro N a k ρ P Ω _ H oldPt oldLn hH hcap hwidth hmesh hpt hinc
  let Pt := fun ω => chartPt N a k σ P (oldPt ω) (oldLn ω)
  let Ln := fun ω => chartLn N a k σ P (oldPt ω) (oldLn ω)
  obtain ⟨hbox, hsep, hlbox, hlsep, hinc'⟩ :=
    actual_tube_chart_geometry H oldPt oldLn N a k ρ σ P hσ hσ4 hwidth hmesh hpt hinc
  have hpoint : ∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ((H.filter (fun ω => dist (Pt ω) z ≤ r)).card : ℝ) ≤
        σ ^ (-(0 : ℝ)) * r ^ (0 : ℝ) * H.card := by
    intro z r hr hr1
    simpa only [neg_zero, Real.rpow_zero, one_mul] using
      (Nat.cast_le.mpr (card_le_card (filter_subset (fun ω => dist (Pt ω) z ≤ r) H)) :
        ((H.filter (fun ω => dist (Pt ω) z ≤ r)).card : ℝ) ≤ H.card)
  have hline : ∀ y ∈ H.image Pt, ∀ (z : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      ((H.filter (fun ω => Pt ω = y ∧ dist (Ln ω) z ≤ r)).card : ℝ) ≤
        σ ^ (-(0 : ℝ)) * r ^ (0 : ℝ) * (H.filter (fun ω => Pt ω = y)).card := by
    intro y hy z r hr hr1
    simp only [neg_zero, Real.rpow_zero, one_mul]
    exact Nat.cast_le.mpr (card_le_card (by
      intro ω hω
      have hh := mem_filter.mp hω
      exact mem_filter.mpr ⟨hh.1, hh.2.1⟩))
  obtain ⟨Q, m, K, W, q, hm, hK, hsrc, hQH, hpair, hret,
      hq0, hq1, hqdom, hqpair, _, _⟩ :=
    hchoice H Pt Ln 0 0 0 (by norm_num) (by norm_num) hH hcap hbox hsep hlbox hlsep hinc' hpoint hline
  exact ⟨Q, m, K, W, q, hm, hK, by simpa only [zero_add] using hsrc,
    hQH, hpair, hret, hq0, hq1, hqdom, hqpair⟩

end Submission.Obl.br3_ren_wang.WeightedChart
