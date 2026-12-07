/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/RelativeWindow.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Reused from this obligation o005, peer x0093, audited commit298af90d.
-- Existing source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.CardinalityWindow

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain

open Submission.Obl.br3_rw_multiscale_of_expansion

/-- A long suffix has a small relative mesh, with the fraction of scales
appearing as an actual power of the original precision. -/
theorem relative_mesh_le_rpow {N n a : ℕ} {ρ κ : ℝ}
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hscale : mesh N n ≤ ρ)
    (hlen : κ * n ≤ (n - a : ℕ)) :
    mesh N (n - a) ≤ ρ ^ κ := by
  have hlog := Real.log_le_log (mesh_pos N n) hscale
  rw [log_mesh] at hlog
  have hκlog := mul_le_mul_of_nonneg_left hlog hκ
  have hlenlog := mul_le_mul_of_nonneg_left hlen
    (by positivity : (0 : ℝ) ≤ (N : ℝ) * Real.log 2)
  apply (Real.log_le_log_iff (mesh_pos N (n - a)) (Real.rpow_pos_of_pos hρ κ)).mp
  rw [log_mesh, Real.log_rpow hρ]
  nlinarith only [hκlog, hlenlog]

/-- The actual point radius for the profile-matched relative mesh is
comparable to its original parent-cell mesh, retaining the block constant. -/
theorem relative_radius_bounds {N n a : ℕ} {ρ : ℝ}
    (hn : 0 < n) (han : a ≤ n)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1)) :
    4 * mesh N a ≤ ρ / mesh N (n - a) ∧
      ρ / mesh N (n - a) < (4 * (2 : ℝ) ^ N) * mesh N a := by
  have hR := mesh_pos N (n - a)
  have hfactor := mesh_window_factor N a n han
  have hprevfactor : mesh N (n - 1) = (2 : ℝ) ^ N * mesh N n := by
    rw [mesh_succ N (n - 1), Nat.sub_add_cancel hn]
  constructor
  · apply (le_div_iff₀ hR).mpr
    rw [mul_assoc, ← hfactor]
    linarith
  · apply (div_lt_iff₀ hR).mpr
    rw [hprevfactor, hfactor] at hprev
    nlinarith only [hprev]

/-- Beyond the first three levels the matched point radius is at most one. -/
theorem relative_radius_le_one {N n a : ℕ} {ρ : ℝ}
    (hN : 0 < N) (han : a ≤ n) (ha : 3 ≤ a)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1)) :
    ρ / mesh N (n - a) ≤ 1 := by
  have hn : 0 < n := by omega
  have hh := (relative_radius_bounds hn han hscale hprev).2
  have hmesh := mesh_mono N ha
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * N) := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 * 1 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega : 2 * 1 ≤ 2 * N)
  have hbase : (4 * (2 : ℝ) ^ N) * mesh N 3 ≤ 1 := by
    have heq : (4 * (2 : ℝ) ^ N) * mesh N 3 = 4 / (2 : ℝ) ^ (2 * N) := by
      rw [mesh, show N * 3 = N + 2 * N by omega, pow_add]
      field_simp
    rw [heq]
    exact (div_le_one (by positivity)).mpr hpow
  exact hh.le.trans ((mul_le_mul_of_nonneg_left hmesh (by positivity)).trans hbase)

/-- The point Frostman loss in the matched local chart is a fixed constant
depending on the block size; it does not consume a source power. -/
theorem conditional_point_loss_le {N n a : ℕ} {ρ β : ℝ}
    (hn : 0 < n) (han : a ≤ n) (hβ : 0 ≤ β)
    (hscale : mesh N n ≤ ρ / 4) (hprev : ρ / 4 < mesh N (n - 1)) :
    (3600 * ((9 * ((2 : ℝ) ^ N) ^ β) * (mesh N a) ^ (-β))) *
        (6 * (ρ / mesh N (n - a))) ^ β ≤
      (3600 * 9 * ((2 : ℝ) ^ N) ^ β) * (24 * (2 : ℝ) ^ N) ^ β := by
  have hmesh : 0 < mesh N a := mesh_pos N a
  have hradius := relative_radius_bounds hn han hscale hprev
  have hradius0 : 0 < ρ / mesh N (n - a) :=
    (by positivity : 0 < 4 * mesh N a).trans_le hradius.1
  have hbound : 6 * (ρ / mesh N (n - a)) ≤ (24 * (2 : ℝ) ^ N) * mesh N a := by
    nlinarith only [hradius.2]
  calc
    _ ≤ (3600 * ((9 * ((2 : ℝ) ^ N) ^ β) * (mesh N a) ^ (-β))) *
        ((24 * (2 : ℝ) ^ N) * mesh N a) ^ β := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) hbound hβ
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (mesh_pos N a).le,
        Real.rpow_neg (mesh_pos N a).le]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hmesh β)]

/-- At the first three levels the original point Frostman constant is
bounded by a fixed block-dependent constant for a direct global estimate. -/
theorem initial_point_constant_le {N a : ℕ} {β : ℝ}
    (ha : a ≤ 2) (hβ : 0 ≤ β) :
    (9 * ((2 : ℝ) ^ N) ^ β) * (mesh N a) ^ (-β) ≤
      (9 * ((2 : ℝ) ^ N) ^ β) * (mesh N 2) ^ (-β) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_rpow_of_nonpos (mesh_pos N 2) (mesh_mono N ha) (by linarith)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.RegularDualGain
