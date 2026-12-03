-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/LineCaps.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 431a33460056d2593c356e73b346dad4d35addeb.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/LineCaps.lean.
-- Original attribution and proof retained; owned namespace/imports adapted.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeAtoms
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.PencilCounts

/-!
# Per-scale chart line caps from the original pencil counts

Own code of session x0827. At every chart radius `r`, the atoms of a tube at one chart point
whose chart line lies in a chart-line ball of radius `r` are at most `(28 μ_j / μmin)` times
all atoms at that chart point. Here `j` is any original pencil level whose mesh exceeds the
slope width `2 r 2^{-Nk}` and the incidence width, `μ_j` is the exact level-`j` pencil cell
population, and `μmin` is the row lower bound of the retained graph. This is the original
conditional row-event cap of x0826's `pencil_prefix_certificate_of_original_ball_bounds`
(branch x0826, ChartRegular.PencilTransport). With exact regularity `μ_j = m / F_j`, so the
cap is `log A_j = log (28 m / μmin) - log F_j`: the chart pencil profile `f(j) - f(k)`,
with no linearization of the pencil.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI (IΩ)
open scoped Classical

variable {N a₀ k : ℕ} {σ : ℝ} {P : Finset Plane} {T W : Plane → Finset Plane}

/-- The per-scale chart line cap of a tube. -/
theorem tube_atoms_line_cap (hW : ∀ x ∈ P, W x ⊆ T x) (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    {ρ : ℝ} (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    {μmin : ℕ} (hμmin : 0 < μmin) {κ : (Fin 2 → ℤ) × (ℤ × ℤ)}
    (hrow : ∀ x ∈ P, ∀ l ∈ W x, tubeKey N a₀ k P x l = κ → μmin ≤ rowIn N a₀ k P W κ x)
    (hσ : 0 < σ) {r : ℝ} (hσr : σ ≤ r) {j : ℕ} {μj : ℕ}
    (hwj : 2 * r * smesh N k ≤ mesh N j) (hρj : ρ ≤ mesh N j)
    (hreg : ∀ x ∈ P, ∀ g ∈ (T x).image (blockGrid N j),
      ((T x).filter (fun l => blockGrid N j l = g)).card = μj) (y ζ : Plane) :
    (((tubeAtoms N a₀ k P T W κ).filter (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y ∧
        dist (chartLn N a₀ k σ P ω.1.1 ω.1.2) ζ ≤ r)).card : ℝ) ≤
      (28 * μj / μmin) * (((tubeAtoms N a₀ k P T W κ).filter
        (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) := by
  have hμ : (0 : ℝ) < μmin := Nat.cast_pos.mpr hμmin
  have hr0 : 0 ≤ r := hσ.le.trans hσr
  have hpen : ∀ x ∈ P, ∀ c : ℝ,
      (((T x).filter (fun l => |l 0 - c| ≤ 2 * r * smesh N k)).card : ℝ) ≤
        (28 * μj / μmin) * r ^ (0 : ℝ) * μmin := by
    intro x hx c
    rw [Real.rpow_zero, mul_one, div_mul_cancel₀ _ hμ.ne']
    exact slope_interval_count (N := N) (j := j) (hPbox x hx)
      (by have := smesh_pos N k; positivity) hwj hρj (fun l hl => hinc x hx l hl)
      (hreg x hx)
  have h := tube_atoms_line_count (σ := σ) hW hrow hσ hσr hpen
    (by rw [Real.rpow_zero, mul_one]; positivity) y ζ
  rwa [Real.rpow_zero, mul_one] at h

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

-- Adapted from this LOT tree, o209/x0827, commit fcbad5f0f94196027cd71322465ad43ea6c5cdc5.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/LineCaps.lean. Own original-row retention proof.

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)
open scoped Classical

variable {N a₀ k : ℕ} {P : Finset Plane} {T W : Plane → Finset Plane}

/-- Long tube rows keep all but `7 μmin F_k` incidences per point, where `F_k` is the number of
level-`k` cells of the original pencil. -/
theorem longRows_retention (hW : ∀ x ∈ P, W x ⊆ T x) (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    {ρ : ℝ} (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ) (hρ : ρ ≤ twidth N a₀ k)
    {μk F : ℕ}
    (hreg : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card = μk)
    (hF : ∀ x ∈ P, ((T x).image (blockGrid N k)).card ≤ F) (μmin : ℕ) :
    (∑ x ∈ P, ((W x).card : ℝ)) - 7 * μmin * F * P.card ≤
      ∑ x ∈ P, ((longRows N a₀ k P W μmin x).card : ℝ) := by
  have hper : ∀ x ∈ P, ((W x).card : ℝ) - 7 * μmin * F ≤
      ((longRows N a₀ k P W μmin x).card : ℝ) := by
    intro x hx
    have h1 := longRows_loss (N := N) (a₀ := a₀) (k := k) (P := P) (W := W) μmin x
    have h2 := tubes_of_point_le (N := N) (a₀ := a₀) (k := k) hW hPbox hinc hρ hreg hx
    have h3 : (((T x).image (blockGrid N k)).card : ℝ) ≤ F := by exact_mod_cast hF x hx
    have hμ : (0 : ℝ) ≤ μmin := Nat.cast_nonneg _
    nlinarith
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
