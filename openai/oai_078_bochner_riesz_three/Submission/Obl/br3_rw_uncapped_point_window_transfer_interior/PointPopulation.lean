/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/PointPopulation.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart
import Submission.Obl.br3_rw_multiscale_of_expansion.Windows

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (cell mesh mesh_pos mesh_window_factor window_ball_card_le_all)

noncomputable def pointUnchart (r : ℝ) (o z : Plane) : Plane :=
  (4 * r) • z + o

theorem pointChart_pointUnchart {r : ℝ} (hr : 0 < r) (o z : Plane) :
    pointChart r o (pointUnchart r o z) = z := by
  have hm : (4 * r)⁻¹ * (4 * r) = 1 := inv_mul_cancel₀ (by positivity)
  simp only [pointChart, pointUnchart, add_sub_cancel_right, smul_smul, hm, one_smul]

theorem pointUnchart_pointChart {r : ℝ} (hr : 0 < r) (o x : Plane) :
    pointUnchart r o (pointChart r o x) = x := by
  apply pointChart_injective hr o
  rw [pointChart_pointUnchart hr]

theorem pointChart_dist {r : ℝ} (hr : 0 < r) (o x y : Plane) :
    dist (pointChart r o x) (pointChart r o y) = dist x y / (4 * r) := by
  rw [pointChart, pointChart, dist_smul₀, dist_sub_right]
  rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 4 * r)]
  ring

theorem pointChart_ball_preimage {r t : ℝ} (hr : 0 < r) (o y z : Plane)
    (hy : dist (pointChart r o y) z ≤ t) :
    dist y (pointUnchart r o z) ≤ 4 * r * t := by
  have hh := pointChart_dist hr o y (pointUnchart r o z)
  rw [pointChart_pointUnchart hr] at hh
  rw [hh] at hy
  exact (div_le_iff₀ (by positivity : 0 < 4 * r)).mp hy |>.trans_eq (by ring)

/-- Original population ratios give ball bounds for the actual point-cell
chart. There is no discretization of the points and no discarded population. -/
theorem pointChart_window_nonconcentrated (N a b : ℕ) (hab : a ≤ b)
    (P : Finset Plane) (p : ℕ → ℕ)
    (hpop : ∀ k, k ≤ b → ∀ x ∈ P, (cell P (blockGrid N k) x).card = p k)
    {d K δ : ℝ} (hd : 0 ≤ d) (hK : 1 ≤ K)
    (hprofile : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ d * p a)
    {x : Plane} (hx : x ∈ P) (o : Plane)
    (hmesh : mesh N (b - a) / 4 ≤ δ) :
    Nonconcentrated δ d (9 * K * (4 * (2 : ℝ) ^ N) ^ d)
      ((cell P (blockGrid N a) x).image (pointChart (mesh N a) o)) := by
  classical
  intro z t hδt _
  let S := cell P (blockGrid N a) x
  have hsub : (S.image (pointChart (mesh N a) o)).filter (fun y => dist y z ≤ t) ⊆
      (S.filter (fun y => dist y (pointUnchart (mesh N a) o z) ≤
        4 * mesh N a * t)).image (pointChart (mesh N a) o) := by
    intro y hy
    obtain ⟨hy, hvz⟩ := mem_filter.mp hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_filter.mpr
      ⟨hv, pointChart_ball_preimage (mesh_pos N a) o v z hvz⟩)
  have hlarge : mesh N b ≤ 4 * mesh N a * t := by
    rw [mesh_window_factor N a b hab]
    have hh : mesh N (b - a) ≤ 4 * t := by linarith [hmesh.trans hδt]
    nlinarith [mesh_pos N a]
  have hcount := window_ball_card_le_all N a b hab P p hpop hd hK hprofile hx
    (pointUnchart (mesh N a) o z) hlarge
  have ht : 0 < t := by linarith [mesh_pos N (b - a), hmesh.trans hδt]
  have hratio : (4 * mesh N a * t) / mesh N a = 4 * t := by
    field_simp [ne_of_gt (mesh_pos N a)]
  rw [hratio, Real.mul_rpow (by norm_num) ht.le] at hcount
  rw [card_image_of_injective _ (pointChart_injective (mesh_pos N a) o)]
  calc
    _ ≤ (((S.filter (fun y => dist y (pointUnchart (mesh N a) o z) ≤
        4 * mesh N a * t)).image (pointChart (mesh N a) o)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ ((S.filter (fun y => dist y (pointUnchart (mesh N a) o z) ≤
        4 * mesh N a * t)).card : ℝ) := Nat.cast_le.mpr card_image_le
    _ ≤ (9 * K * ((2 : ℝ) ^ N) ^ d) * ((4 : ℝ) ^ d * t ^ d) * S.card := hcount
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      ring

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
