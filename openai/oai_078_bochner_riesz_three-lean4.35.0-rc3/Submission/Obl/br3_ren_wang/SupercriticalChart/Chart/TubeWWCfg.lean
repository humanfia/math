-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/TubeWWCfg.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/TubeWWCfg.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeNC

/-!
# Every tube of the retained law is a weighted chart configuration

Own code of session x0827. On the retained law of a graph `W ⊆ T`, with the tube label
`lab tubeKey` and the rounded chart labels, the conditional configuration of every tube with
positive mass is x0782's `WWCfg` at the chart mesh `σ` with incidence constant `8`, as soon as
the two count bounds hold: chart balls of radius `r` carry at most `A r^D` of the tube's retained
incidences, and chart-line balls of radius `r` at a chart point carry at most `A r^S` of that
chart point's retained incidences. The count bounds are supplied by `tube_ball_weight_le` and
`tube_line_weight_le`.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WeightedRobust
  (WWCfg)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (IΩ lab lab_eq_iff lab_key roundGrid roundGrid_separated mem_incPairs)
open scoped Classical

variable {N a₀ k : ℕ} {σ : ℝ} {P : Finset Plane} {T W : Plane → Finset Plane}

section Labels

variable (N a₀ k σ P T)

/-- The tube label on the incidence space. -/
noncomputable def tubeLab [Nonempty (IΩ P T)] : IΩ P T → IΩ P T :=
  lab (fun ω : IΩ P T => tubeKey N a₀ k P ω.1.1 ω.1.2)

/-- The chart point label. -/
noncomputable def chartPtLab (ω : IΩ P T) : Plane := chartPt N a₀ k σ P ω.1.1 ω.1.2

/-- The chart line label. -/
noncomputable def chartLnLab (ω : IΩ P T) : Plane := chartLn N a₀ k σ P ω.1.1 ω.1.2

end Labels

/-- A mass of the retained law inside one tube, cut out by its chart point and chart line, is a
count of retained incidences. -/
theorem retained_sMass (hW : ∀ x ∈ P, W x ⊆ T x) [Nonempty (IΩ P T)] (ω₀ : IΩ P T)
    (F : Plane → Plane → Prop) :
    sMass (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T)
        (chartLnLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀) F =
      (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l =
        tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧ F (chartPt N a₀ k σ P x l)
          (chartLn N a₀ k σ P x l))).card : ℝ)) / retTotal P W := by
  have h := sum_retLaw_filter hW (fun x l => tubeKey N a₀ k P x l =
    tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧ F (chartPt N a₀ k σ P x l) (chartLn N a₀ k σ P x l))
  unfold sMass
  refine Eq.trans ?_ (h.trans ?_)
  · apply Finset.sum_congr rfl
    intro ω _
    have hiff : tubeLab N a₀ k P T ω = tubeLab N a₀ k P T ω₀ ↔
        tubeKey N a₀ k P ω.1.1 ω.1.2 = tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 := by
      unfold tubeLab; rw [lab_eq_iff]
    unfold chartPtLab chartLnLab
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨hiff.mp h1.1, h1.2⟩ h2
    · exact absurd ⟨hiff.mpr h2.1, h2.2⟩ h1
    · rfl
  · congr 1
    apply Finset.sum_congr rfl
    intro x _
    congr 2
    exact Finset.filter_congr_decidable _ _ _

/-- The tube mass in the table, as a count. -/
theorem retained_tube_total (hW : ∀ x ∈ P, W x ⊆ T x) [Nonempty (IΩ P T)] (ω₀ : IΩ P T) :
    sMass (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T)
        (chartLnLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀) (fun _ _ => True) =
      tubeMass N a₀ k P W (tubeKey N a₀ k P ω₀.1.1 ω₀.1.2) / retTotal P W := by
  rw [retained_sMass hW ω₀]
  unfold tubeMass rowIn
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 2
  ext l
  simp

/-- Every tube of positive mass of the retained law is a weighted chart configuration, given the
two count bounds. -/
theorem concrete_tube_wwcfg (hW : ∀ x ∈ P, W x ⊆ T x) {ρ : ℝ}
    (hinc0 : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) (hρ : ρ ≤ twidth N a₀ k)
    (hσ : 0 < σ) (hσ4 : σ ≤ 1 / 4) (hρσ : ρ / (4 * twidth N a₀ k) ≤ σ)
    {A S D : ℝ} (hA : 0 ≤ A) [Nonempty (IΩ P T)] (ω₀ : IΩ P T) (hpos : 0 < retTotal P W)
    (hmass : 0 < tubeMass N a₀ k P W (tubeKey N a₀ k P ω₀.1.1 ω₀.1.2))
    (hpoint : ∀ (ζ : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧
        dist (chartPt N a₀ k σ P x l) ζ ≤ r)).card : ℝ)) ≤
        A * r ^ D * tubeMass N a₀ k P W (tubeKey N a₀ k P ω₀.1.1 ω₀.1.2))
    (hline : ∀ (y ζ : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧
        chartPt N a₀ k σ P x l = y ∧ dist (chartLn N a₀ k σ P x l) ζ ≤ r)).card : ℝ)) ≤
        A * r ^ S * ∑ x ∈ P, (((W x).filter (fun l =>
          tubeKey N a₀ k P x l = tubeKey N a₀ k P ω₀.1.1 ω₀.1.2 ∧
            chartPt N a₀ k σ P x l = y)).card : ℝ)) :
    WWCfg σ A 8 S D
      (sY (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀))
      (sw (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀))
      (sSp (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T)
        (chartLnLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀))
      (sν (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T)
        (chartLnLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀)) := by
  have hp : ∀ ω, 0 ≤ retLaw P T W ω := retLaw_nonneg
  have hsZ := retained_tube_total (N := N) (a₀ := a₀) (k := k) (σ := σ) hW ω₀
  have hz : 0 < sZ (retLaw P T W) (tubeLab N a₀ k P T) (tubeLab N a₀ k P T ω₀) := by
    rw [sZ_eq_sMass (Pt := chartPtLab N a₀ k σ P T) (Ln := chartLnLab N a₀ k σ P T), hsZ]
    exact div_pos hmass hpos
  have hmem : ∀ ω : IΩ P T, ω.1.1 ∈ P ∧ ω.1.2 ∈ T ω.1.1 := fun ω => mem_incPairs.mp ω.2
  apply tube_wwcfg hp hA hz
  · intro ω _ _
    exact chartPt_box hσ hσ4 hρ (hmem ω).1 (hinc0 _ (hmem ω).1 _ (hmem ω).2)
  · intro ω ω' _ _ _ _ hne
    exact roundGrid_separated hσ _ _ hne
  · intro ω _ _
    exact chartLn_box hσ hσ4 _ _
  · intro ω ω' _ _ _ _ _ hne
    exact roundGrid_separated hσ _ _ hne
  · intro ω _ _
    exact chartPt_chartLn_incident hσ (by linarith) hρσ hρ (hmem ω).1
      (hinc0 _ (hmem ω).1 _ (hmem ω).2)
  · intro ζ r hσr hr1
    rw [sum_sw_filter' (Ln := chartLnLab N a₀ k σ P T) hp, retained_sMass hW ω₀, hsZ,
      div_div_div_cancel_right₀ hpos.ne', div_le_iff₀ hmass]
    exact hpoint ζ r hσr hr1
  · intro y hy ζ r hσr hr1
    rw [sum_sν_filter' hp]
    have hdpos : 0 < sMass (retLaw P T W) (tubeLab N a₀ k P T) (chartPtLab N a₀ k σ P T)
        (chartLnLab N a₀ k σ P T) (tubeLab N a₀ k P T ω₀) (fun y' _ => y' = y) := by
      rw [← sZY_eq_sMass]
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact hω.1 ▸ sZY_pos hp hω.2
    rw [retained_sMass hW ω₀] at hdpos
    rw [retained_sMass hW ω₀, retained_sMass hW ω₀, div_div_div_cancel_right₀ hpos.ne',
      div_le_iff₀ ((div_pos_iff_of_pos_right hpos).mp hdpos)]
    convert hline y ζ r hσr hr1

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
