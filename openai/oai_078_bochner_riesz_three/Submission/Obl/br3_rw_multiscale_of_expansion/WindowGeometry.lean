import Submission.Obl.br3_rw_multiscale_of_expansion.WindowPoints

namespace Submission.Obl.br3_rw_multiscale_of_expansion

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- The actual affine change from a parent grid cell to the unit square. -/
noncomputable def zoom (N a : ℕ) (x y : Plane) : Plane :=
  WithLp.toLp 2 (fun i => (2 : ℝ) ^ (N * a) * y i - blockGrid N a x i)

noncomputable def unzoom (N a : ℕ) (x z : Plane) : Plane :=
  WithLp.toLp 2 (fun i => mesh N a * (z i + blockGrid N a x i))

theorem zoom_windowPoint_coordinate (N a b : ℕ) (hab : a ≤ b) (x y : Plane)
    (i : Fin 2) :
    |zoom N a x y i - windowPoint N a b x y i| < mesh N (b - a) := by
  have hM : (0 : ℝ) < (2 : ℝ) ^ (N * (b - a)) := by positivity
  have heq : zoom N a x y i - windowPoint N a b x y i =
      ((2 : ℝ) ^ (N * b) * y i - (blockGrid N b y i : ℝ)) /
        (2 : ℝ) ^ (N * (b - a)) := by
    simp only [zoom, windowPoint, latticePoint_apply]
    change (2 : ℝ) ^ (N * a) * y i - (blockGrid N a x i : ℝ) -
      (((blockGrid N b y i : ℝ) -
        ((2 ^ (N * (b - a)) : ℕ) : ℝ) * (blockGrid N a x i : ℝ)) /
          ((2 ^ (N * (b - a)) : ℕ) : ℝ)) = _
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_window_factor N a b hab]
    field_simp
    ring
  have h0 : 0 ≤ (2 : ℝ) ^ (N * b) * y i - (blockGrid N b y i : ℝ) :=
    sub_nonneg.mpr (Int.floor_le _)
  have h1 : (2 : ℝ) ^ (N * b) * y i - (blockGrid N b y i : ℝ) < 1 := by
    have h := Int.lt_floor_add_one ((2 : ℝ) ^ (N * b) * y i)
    change (2 : ℝ) ^ (N * b) * y i < (blockGrid N b y i : ℝ) + 1 at h
    linarith
  rw [heq, abs_of_nonneg (div_nonneg h0 hM.le)]
  exact (div_lt_div_iff_of_pos_right hM).mpr h1

/-- A ball in normalized corner coordinates lifts into a slightly larger ball
in the original parent square. -/
theorem windowPoint_ball_preimage (N a b : ℕ) (hab : a ≤ b) (x y z : Plane)
    {r : ℝ} (hr : mesh N (b - a) ≤ r) (hy : dist (windowPoint N a b x y) z ≤ r) :
    dist y (unzoom N a x z) ≤ 4 * mesh N a * r := by
  have hr0 : 0 < r := (mesh_pos N (b - a)).trans_le hr
  have hc (i : Fin 2) : |y i - unzoom N a x z i| ≤ 2 * mesh N a * r := by
    have heq : y i - unzoom N a x z i = mesh N a * (zoom N a x y i - z i) := by
      change y i - mesh N a * (z i + (blockGrid N a x i : ℝ)) =
        mesh N a * ((2 : ℝ) ^ (N * a) * y i - (blockGrid N a x i : ℝ) - z i)
      unfold mesh
      field_simp
      ring
    have hclose := (zoom_windowPoint_coordinate N a b hab x y i).le
    have hb := (coordinate_dist_le (windowPoint N a b x y) z i).trans hy
    have hsum : |zoom N a x y i - z i| ≤ 2 * r := by
      calc
        _ ≤ |zoom N a x y i - windowPoint N a b x y i| +
            |windowPoint N a b x y i - z i| := abs_sub_le _ _ _
        _ ≤ mesh N (b - a) + r := add_le_add hclose hb
        _ ≤ 2 * r := by linarith
    rw [heq, abs_mul, abs_of_pos (mesh_pos N a)]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hsum (mesh_pos N a).le
  have hdist := Submission.Lib.BR3Incidence.plane_dist_le y (unzoom N a x z)
  nlinarith [hc 0, hc 1]

end Submission.Obl.br3_rw_multiscale_of_expansion
