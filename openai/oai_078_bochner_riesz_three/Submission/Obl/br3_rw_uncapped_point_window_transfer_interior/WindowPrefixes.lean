/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/WindowPrefixes.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart
import Submission.Obl.br3_rw_multiscale_of_expansion.WindowGeometry

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos mesh_succ mesh_mono mesh_window_factor pow_window_factor
    windowPoint zoom zoom_windowPoint_coordinate)

/-- The canonical fine-cell corner in the point chart, with room for its
attached line parameters. -/
noncomputable def windowCorner (N a b : ℕ) (x y : Plane) : Plane :=
  (1 / 4 : ℝ) • windowPoint N a b x y

theorem windowCorner_apply (N a b : ℕ) (x y : Plane) (i : Fin 2) :
    windowCorner N a b x y i = windowPoint N a b x y i / 4 := by
  simp [windowCorner, div_eq_mul_inv, mul_comm]

theorem windowCorner_close (N a b : ℕ) (hab : a ≤ b) (x y : Plane) (i : Fin 2) :
    |windowCorner N a b x y i - zoom N a x y i / 4| ≤ mesh N (b - a) / 4 := by
  rw [windowCorner_apply, ← sub_div, abs_div]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [abs_sub_comm]
  exact (zoom_windowPoint_coordinate N a b hab x y i).le

/-- Equal original prefix labels keep normalized fine corners close. This
retains the original prefix, rather than assuming a new regular chart. -/
theorem windowCorner_coordinate_diameter (N a b l : ℕ) (hab : a ≤ b)
    (x y y' : Plane) (hq : blockGrid N l y = blockGrid N l y') (i : Fin 2) :
    |windowCorner N a b x y i - windowCorner N a b x y' i| ≤
      ((2 : ℝ) ^ (N * a) * mesh N l) / 4 + mesh N (b - a) / 2 := by
  have hleft := windowCorner_close N a b hab x y i
  have hright := windowCorner_close N a b hab x y' i
  have hmid : |zoom N a x y i / 4 - zoom N a x y' i / 4| ≤
      ((2 : ℝ) ^ (N * a) * mesh N l) / 4 := by
    have heq : zoom N a x y i / 4 - zoom N a x y' i / 4 =
        ((2 : ℝ) ^ (N * a) / 4) * (y i - y' i) := by
      change ((2 : ℝ) ^ (N * a) * y i - (blockGrid N a x i : ℝ)) / 4 -
        ((2 : ℝ) ^ (N * a) * y' i - (blockGrid N a x i : ℝ)) / 4 = _
      ring
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ (N * a) / 4)]
    have hclose := (Submission.Obl.br3_rw_regularize.blockGrid_coordinate_close
      N l y y' hq i).le
    calc
      _ ≤ ((2 : ℝ) ^ (N * a) / 4) * mesh N l :=
        mul_le_mul_of_nonneg_left hclose (by positivity)
      _ = _ := by ring
  have hh := abs_sub_le (windowCorner N a b x y i) (zoom N a x y i / 4)
    (windowCorner N a b x y' i)
  have hh' := abs_sub_le (zoom N a x y i / 4) (zoom N a x y' i / 4)
    (windowCorner N a b x y' i)
  rw [abs_sub_comm (zoom N a x y' i / 4)] at hh'
  linarith

/-- The finer companion to the accepted larger-mesh selection. -/
theorem exists_mesh_below (N a b : ℕ) (hab : a ≤ b) {r : ℝ}
    (hlo : mesh N b ≤ r) (hhi : r ≤ mesh N a) :
    ∃ l : ℕ, a ≤ l ∧ l ≤ b ∧ mesh N l ≤ r ∧ r ≤ (2 : ℝ) ^ N * mesh N l := by
  obtain ⟨k, hak, hkb, hrk, hkr⟩ :=
    Submission.Obl.br3_rw_multiscale_of_expansion.exists_mesh_near N a b hab r hlo hhi
  by_cases hk : k = b
  · refine ⟨b, hab, le_rfl, hlo, ?_⟩
    have hB : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hrb : r ≤ mesh N b := by simpa only [hk] using hrk
    exact hrb.trans (le_mul_of_one_le_left (mesh_pos N b).le hB)
  · refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
    · have hh := hkr
      rw [mesh_succ N k] at hh
      exact (mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ) ^ N)).mp hh
    · rwa [← mesh_succ N k]

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
