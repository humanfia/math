import Submission.Obl.br3_ren_wang.WeightedChart.PrefixInformation
import Submission.Obl.br3_ren_wang.WeightedChart.ActualRectangles

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_regularize (blockGrid blockGrid_coordinate_close)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open SupercriticalChart.Chart
open scoped Classical

local instance prefixRecoveryPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

/-- An ORIGINAL terminal point cell and ACTUAL tube key locate the
rounded native chart point with the displayed coordinate ambiguity. -/
theorem chart_point_close_of_original_cell
    {N a₀ k qL : ℕ} {σ : ℝ} {P : Finset Plane}
    (hσ : 0 < σ) {x l y l' : Plane}
    (hgrid : blockGrid N qL x = blockGrid N qL y)
    (hkey : tubeKey N a₀ k P x l = tubeKey N a₀ k P y l') (hl : |l 0| ≤ 1)
    (i : Fin 2) :
    |chartPt N a₀ k σ P x l i - chartPt N a₀ k σ P y l' i| ≤
      2 * σ + 3 * mesh N qL / (4 * twidth N a₀ k) := by
  let v := zpt (cside N a₀) (twidth N a₀ k) (cellRep N a₀ P x) (tubeAnchor N a₀ k P x l) x
  let u := zpt (cside N a₀) (twidth N a₀ k) (cellRep N a₀ P y) (tubeAnchor N a₀ k P y l') y
  have hrep := cellRep_congr (P := P) (congrArg Prod.fst hkey)
  have hanchor := tubeAnchor_congr hkey
  have hw : 0 < twidth N a₀ k := twidth_pos N a₀ k
  have hr : 0 < cside N a₀ := cside_pos N a₀
  have hwle : twidth N a₀ k ≤ cside N a₀ :=
    mul_le_of_le_one_left hr.le (smesh_le_one N k)
  have hc (j : Fin 2) : |x j - y j| ≤ mesh N qL :=
    (blockGrid_coordinate_close N qL x y hgrid j).le
  have hraw : ∀ j : Fin 2, |v j - u j| ≤ 3 * mesh N qL / (4 * twidth N a₀ k) := by
    intro j
    fin_cases j
    · change |v 0 - u 0| ≤ _
      dsimp only [v, u]
      rw [zpt_zero, zpt_zero, hrep, ← sub_div]
      have he : (x 0 - cellRep N a₀ P y 0) - (y 0 - cellRep N a₀ P y 0) = x 0 - y 0 := by ring
      rw [he, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * cside N a₀)]
      calc
        _ ≤ mesh N qL / (4 * cside N a₀) := div_le_div_of_nonneg_right (hc 0) (by positivity)
        _ ≤ mesh N qL / (4 * twidth N a₀ k) :=
          div_le_div_of_nonneg_left (mesh_pos N qL).le (by positivity) (by linarith only [hwle])
        _ ≤ _ := by
          have hp := div_nonneg (mesh_pos N qL).le
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hw.le)
          simpa only [mul_div_assoc] using
            le_mul_of_one_le_left hp (by norm_num : (1 : ℝ) ≤ 3)
    · change |v 1 - u 1| ≤ _
      dsimp only [v, u]
      rw [zpt_one, zpt_one, ← hanchor, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * twidth N a₀ k)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hslope := tube_anchor_slope_le_two (N := N) (a₀ := a₀) (k := k) (P := P) x l hl
      have hprod := mul_le_mul hslope (hc 0) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
      have he : Submission.Lib.BR3Incidence.residual x (tubeAnchor N a₀ k P x l) - Submission.Lib.BR3Incidence.residual y (tubeAnchor N a₀ k P x l) =
          (x 1 - y 1) - tubeAnchor N a₀ k P x l 0 * (x 0 - y 0) := by unfold Submission.Lib.BR3Incidence.residual; ring
      rw [he]
      have hh := abs_sub (x 1 - y 1) (tubeAnchor N a₀ k P x l 0 * (x 0 - y 0))
      rw [abs_mul] at hh
      linarith only [hh, hprod, hc 1]
  change |roundGrid σ v i - roundGrid σ u i| ≤ _
  have hvr := roundGrid_coordinate_close hσ v i
  have hur : |u i - roundGrid σ u i| ≤ σ := by
    rw [abs_sub_comm]
    exact roundGrid_coordinate_close hσ u i
  have ht₁ := abs_sub_le (roundGrid σ v i) (v i) (roundGrid σ u i)
  have ht₂ := abs_sub_le (v i) (u i) (roundGrid σ u i)
  linarith only [hvr, hur, ht₁, ht₂, hraw i]

/-- The NATIVE terminal point prefix is recovered from ORIGINAL Q_qL
and the actual tube key with a fixed entropy loss. The estimate holds
under EVERY later law, including the final retained chart mixture. -/
theorem native_prefix_original_grid_ambiguity
    {N a₀ k qL J t : ℕ} {σ B : ℝ} {P : Finset Plane} {T : Plane → Finset Plane}
    [Nonempty (IΩ P T)] (hσ : 0 < σ) (hB : 0 ≤ B) (hσt : σ ≤ mesh J t)
    (hfit : mesh N qL ≤ B * twidth N a₀ k * mesh J t)
    (hbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1) :
    conditional (tableMeasure q) (chartPrefixObservation N a₀ k J t σ P T)
      (fun ω => (cLab N qL P T ω, tubeObservation N a₀ k P T ω)) ≤
        Real.log (9 * (4 * B + 17) * (B + 2)) := by
  let pt := fun ω : IΩ P T => chartPt N a₀ k σ P ω.1.1 ω.1.2
  let query := fun ω : IΩ P T => (cLab N qL P T ω, tubeObservation N a₀ k P T ω)
  let rep : (IΩ P T × IΩ P T) → IΩ P T := Function.invFun query
  let center := fun z => pt (rep z)
  have hrecover (ω : IΩ P T) : query (rep (query ω)) = query ω := Function.invFun_eq ⟨ω, rfl⟩
  have hgeom (ω : IΩ P T) : ∀ i : Fin 2, |pt ω i - center (query ω) i| ≤ (B + 2) * mesh J t := by
    have hgrid : blockGrid N qL ω.1.1 = blockGrid N qL (rep (query ω)).1.1 := by
      have hh := (congrArg Prod.fst (hrecover ω)).symm
      simpa only [query, cLab, lab_eq_iff] using hh
    have hkey : tubeKey N a₀ k P ω.1.1 ω.1.2 =
        tubeKey N a₀ k P (rep (query ω)).1.1 (rep (query ω)).1.2 := by
      have hh := (congrArg Prod.snd (hrecover ω)).symm
      simpa only [query, tubeObservation, lab_eq_iff] using hh
    intro i
    have hh := chart_point_close_of_original_cell hσ hgrid hkey
      (hbox ω.1.1 (mem_incPairs.mp ω.2).1 ω.1.2 (mem_incPairs.mp ω.2).2) i
    have hratio : 3 * mesh N qL / (4 * twidth N a₀ k) ≤ B * mesh J t := by
      apply (div_le_iff₀ (by have := twidth_pos N a₀ k; positivity)).mpr
      have hp := mul_nonneg (mul_nonneg hB (twidth_pos N a₀ k).le) (mesh_pos J t).le
      nlinarith only [hfit, hp]
    change |pt ω i - center (query ω) i| ≤ _ at hh
    linarith only [hh, hratio, hσt]
  have hh := WindowRectangles.conditional_point_window_entropy q hq hq1 pt query
    (fun _ => 0) (fun z => center z 1) (fun z => center z 0)
    (r := mesh J t) (R := (B + 2) * mesh J t) (A := B + 2)
    (mesh_pos J t) (by have := mesh_pos J t; nlinarith only [hB, this]) (by linarith only [hB])
    (by
      intro ω hω
      refine ⟨by norm_num, hgeom ω 0, ?_⟩
      simpa only [zero_mul, sub_zero] using hgeom ω 1)
  have htag : (fun ω : IΩ P T => fun i : Fin 2 => ⌊pt ω i / mesh J t⌋) =
      (fun ω => blockGrid J t (pt ω)) := by
    funext ω i
    simp only [blockGrid, mesh, one_div, div_inv_eq_mul, mul_comm]
  rw [htag, mul_div_cancel_right₀ _ (mesh_pos J t).ne'] at hh
  change conditional (tableMeasure q) (lab (fun ω => blockGrid J t (pt ω))) query ≤ _
  calc
    _ ≤ Real.log (9 * (4 * (B + 2) + 9) * (B + 2)) := hh
    _ = _ := by congr 1; ring

end Submission.Obl.br3_ren_wang.WeightedChart
