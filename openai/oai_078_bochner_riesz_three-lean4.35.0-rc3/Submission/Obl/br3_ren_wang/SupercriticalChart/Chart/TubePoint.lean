-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/TubePoint.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/TubePoint.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeWWCfg
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

/-!
# The point count bound of a tube from canonical degree budgets

Own code of session x0827. At each chart radius `r` a spatial level `a` between the zoom level
`a₀` and a finest level `amax` fits the chart ball (`exists_mesh_near`); there the canonical
degree bound `H a` caps the chart ball population (`tube_ball_weight_le`). A budget inequality
`81 H a μ ≤ A (mesh a / (48 2^N r₀))^D M_κ` at every such level, plus the trivial bound at
radii comparable to one, gives the count form of the chart point nonconcentration required
by `concrete_tube_wwcfg`.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos mesh_mono exists_mesh_near)
open scoped Classical

variable {N a₀ k : ℕ} {σ : ℝ} {P : Finset Plane} {T W : Plane → Finset Plane}

theorem cside_eq_mesh (N a₀ : ℕ) : cside N a₀ = mesh N a₀ := rfl
theorem smesh_eq_mesh (N k : ℕ) : smesh N k = mesh N k := rfl

/-- The retained incidences of a tube in a chart ball are among those of the tube. -/
theorem tube_ball_count_le_mass (κ : (Fin 2 → ℤ) × (ℤ × ℤ)) (ζ : Plane) (r : ℝ) :
    (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
      dist (chartPt N a₀ k σ P x l) ζ ≤ r)).card : ℝ)) ≤ tubeMass N a₀ k P W κ := by
  unfold tubeMass rowIn
  apply Finset.sum_le_sum
  intro x _
  have hsub : (W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
      dist (chartPt N a₀ k σ P x l) ζ ≤ r) ⊆ (W x).filter (fun l => tubeKey N a₀ k P x l = κ) := by
    intro l hl
    simp only [Finset.mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.1⟩
  exact_mod_cast Finset.card_le_card hsub

/-- The count form of the chart point nonconcentration of a tube from canonical degree budgets. -/
theorem tube_point_count (hW : ∀ x ∈ P, W x ⊆ T x) (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (μ : ℕ) (hμ : ∀ x ∈ P, ∀ κ, rowIn N a₀ k P W κ x ≤ μ)
    {κ : (Fin 2 → ℤ) × (ℤ × ℤ)} (hκ : ∃ x ∈ P, ∃ l ∈ W x, tubeKey N a₀ k P x l = κ)
    {A D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D) {amax : ℕ} (ha0 : a₀ ≤ amax)
    (hamax : mesh N amax ≤ 48 * cside N a₀ * σ)
    (hinc : ∀ x ∈ P, ∀ l ∈ W x, |residual x l| ≤ smesh N k * mesh N amax)
    (H : ℕ → ℝ) (hH : ∀ a, 0 ≤ H a)
    (hdeg : ∀ a, a₀ ≤ a → a ≤ amax → ∀ c ∈ P.image (blockGrid N a), ∀ j : ℤ × ℤ,
      ((P.filter (fun x => blockGrid N a x = c ∧ j ∈ (W x).image
        (canonicalCell (smesh N k * mesh N a) (smesh N k)
          (Coarse.rep P (blockGrid N a) c)))).card : ℝ) ≤ H a)
    (hbudget : ∀ a, a₀ ≤ a → a ≤ amax →
      81 * H a * μ ≤ A * (mesh N a / ((2 : ℝ) ^ N * (48 * cside N a₀))) ^ D *
        tubeMass N a₀ k P W κ)
    (htriv : 1 ≤ A * (1 / ((2 : ℝ) ^ N * 48)) ^ D) :
    ∀ (ζ : Plane) (r : ℝ), σ ≤ r → r ≤ 1 →
      (∑ x ∈ P, (((W x).filter (fun l => tubeKey N a₀ k P x l = κ ∧
        dist (chartPt N a₀ k σ P x l) ζ ≤ r)).card : ℝ)) ≤ A * r ^ D * tubeMass N a₀ k P W κ := by
  intro ζ r hσr hr1
  have hr0 : 0 < r := hσ.trans_le hσr
  have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have hc0 := cside_pos N a₀
  have hmass0 : 0 ≤ tubeMass N a₀ k P W κ :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  by_cases htop : 1 / ((2 : ℝ) ^ N * 48) ≤ r
  · -- large radii: the trivial bound
    have hA : 1 ≤ A * r ^ D := by
      refine htriv.trans ?_
      have hA0 : 0 ≤ A := by
        by_contra hneg
        push Not at hneg
        have : A * (1 / ((2 : ℝ) ^ N * 48)) ^ D < 0 :=
          mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by positivity) D)
        linarith
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) htop hD) hA0
    calc _ ≤ tubeMass N a₀ k P W κ := tube_ball_count_le_mass κ ζ r
      _ = 1 * tubeMass N a₀ k P W κ := (one_mul _).symm
      _ ≤ A * r ^ D * tubeMass N a₀ k P W κ := mul_le_mul_of_nonneg_right hA hmass0
  · push Not at htop
    -- select the spatial level of the chart radius
    set u := 48 * cside N a₀ * r with hu
    have hlo : mesh N amax ≤ u := hamax.trans (by rw [hu]; gcongr)
    have hhi : u ≤ mesh N a₀ := by
      rw [← cside_eq_mesh, hu]
      have : 48 * r < 1 / (2 : ℝ) ^ N := by
        rw [lt_div_iff₀ (by positivity)]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N * 48)).mp htop
        nlinarith
      have h1 : 1 / (2 : ℝ) ^ N ≤ 1 := by
        rw [div_le_one (by positivity)]; exact h2N
      nlinarith
    obtain ⟨a, ha₀, haM, hua, hau⟩ := exists_mesh_near N a₀ amax ha0 u hlo hhi
    have hma := mesh_pos N a
    have hMpos : (0 : ℝ) < (2 : ℝ) ^ (N * a) := by positivity
    have hmeshM : mesh N a = 1 / (2 : ℝ) ^ (N * a) := rfl
    have hball := tube_ball_weight_le (σ := σ) (N := N) (a₀ := a₀) (k := k) hW hTbox μ hμ hκ
      (r := r) (M := (2 : ℝ) ^ (N * a)) (H := H a) hσ hσr hMpos (hH a)
      (by
        rw [show (2 : ℝ) ^ (N * a) * (16 * cside N a₀ * (3 * r)) = u / mesh N a by
          rw [hmeshM, hu]; field_simp; ring]
        rw [div_le_one hma]; exact hua)
      (by
        rw [← hmeshM]
        calc 4 * cside N a₀ * (3 * r) ≤ u := by rw [hu]; nlinarith
          _ ≤ mesh N a := hua)
      (by
        intro x hx l hl
        refine (hinc x hx l hl).trans ?_
        rw [← hmeshM]
        exact mul_le_mul_of_nonneg_left (mesh_mono N haM) (smesh_pos N k).le)
      (by
        intro c hc j
        exact hdeg a ha₀ haM c hc j)
      ζ
    refine hball.trans ((hbudget a ha₀ haM).trans ?_)
    have hratio : mesh N a / ((2 : ℝ) ^ N * (48 * cside N a₀)) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      calc mesh N a ≤ (2 : ℝ) ^ N * u := hau
        _ = r * ((2 : ℝ) ^ N * (48 * cside N a₀)) := by rw [hu]; ring
    have hA0 : 0 ≤ A := by
      by_contra hneg
      push Not at hneg
      have : A * (1 / ((2 : ℝ) ^ N * 48)) ^ D < 0 :=
        mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos (by positivity) D)
      linarith
    apply mul_le_mul_of_nonneg_right _ hmass0
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hratio hD) hA0

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
