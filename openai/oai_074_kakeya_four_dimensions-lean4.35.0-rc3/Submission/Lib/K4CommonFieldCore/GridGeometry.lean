/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/GridGeometry.lean. -/
import Mathlib

namespace Submission.Lib.K4CommonFieldCore

noncomputable def gridX (u v t z : ℝ) : ℝ := (z-v*t)/(u-v)
noncomputable def gridY (u v t z : ℝ) : ℝ := (u*t-z)/(u-v)

theorem grid_time {u v : ℝ} (huv : u ≠ v) (t z : ℝ) :
    gridX u v t z + gridY u v t z = t := by
  unfold gridX gridY
  field_simp [sub_ne_zero.mpr huv]
  ring

theorem grid_position {u v : ℝ} (huv : u ≠ v) (t z : ℝ) :
    u*gridX u v t z + v*gridY u v t z = z := by
  unfold gridX gridY
  field_simp [sub_ne_zero.mpr huv]
  ring

theorem gridY_intercept {u v : ℝ} (huv : u ≠ v) (t z : ℝ) :
    (v-u)*gridY u v t z = z-u*t := by
  unfold gridY
  field_simp [sub_ne_zero.mpr huv]
  ring

theorem grid_trajectory (u v b w t : ℝ) :
    gridX u v t (b+t*w) = b/(u-v)+t*((w-v)/(u-v)) ∧
    gridY u v t (b+t*w) = -b/(u-v)+t*((u-w)/(u-v)) := by
  unfold gridX gridY
  constructor <;> ring

theorem gridX_swap {u v : ℝ} (huv : u ≠ v) (t z : ℝ) :
    gridX v u t z=gridY u v t z := by
  unfold gridX gridY
  field_simp [sub_ne_zero.mpr huv,sub_ne_zero.mpr huv.symm]
  ring

theorem gridY_swap {u v : ℝ} (huv : u ≠ v) (t z : ℝ) :
    gridY v u t z=gridX u v t z := gridX_swap huv.symm t z |>.symm

theorem grid_coordinates_bound {u v t z B H γ : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hγ : 0 < γ) (hgap : γ ≤ |u-v|)
    (hu : |u| ≤ H) (hv : |v| ≤ H) (ht : |t| ≤ B) (hz : |z| ≤ B) :
    |gridX u v t z| ≤ B*(1+H)/γ ∧ |gridY u v t z| ≤ B*(1+H)/γ := by
  have hquot (a : ℝ) (ha : |a| ≤ B*(1+H)) : |a/(u-v)| ≤ B*(1+H)/γ := by
    rw [abs_div]
    exact (div_le_div_of_nonneg_right ha (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) hγ hgap)
  constructor
  · apply hquot
    calc |z-v*t| ≤ |z|+|v*t| := abs_sub _ _
      _ ≤ B+H*B := by rw [abs_mul]; exact add_le_add hz (mul_le_mul hv ht (abs_nonneg _) hH)
      _ = _ := by ring
  · apply hquot
    calc |u*t-z| ≤ |u*t|+|z| := abs_sub _ _
      _ ≤ H*B+B := by rw [abs_mul]; exact add_le_add (mul_le_mul hu ht (abs_nonneg _) hH) hz
      _ = _ := by ring

/-- An actual witness with direction close to the first grid axis has
coarse intercept near a center depending only on the snapped row. -/
theorem grid_row_intercept_bound {u v b w t tq zq c δ ω H : ℝ}
    (huv : u ≠ v) (hH : 2 ≤ H) (hδ : 0 ≤ δ) (hω : 0 ≤ ω) (hδω : δ ≤ ω)
    (hu : |u| ≤ H) (hv : |v| ≤ H) (ht : |t| ≤ 1)
    (hvel : |w-u| ≤ δ) (htime : |t-tq| ≤ δ)
    (hpos : |b+t*w-zq| ≤ δ) (hrow : |gridY u v tq zq-c| ≤ ω) :
    |b-(v-u)*c| ≤ 4*H*ω := by
  have hH0 : 0 ≤ H := by linarith
  have huvB : |v-u| ≤ 2*H := (abs_sub _ _).trans (by linarith)
  have heq : b-(v-u)*c = (b+t*w-zq)+(u-w)*t+u*(tq-t)+
      (v-u)*(gridY u v tq zq-c) := by
    rw [mul_sub (v-u), gridY_intercept huv]
    ring
  rw [heq]
  calc _ ≤ |b+t*w-zq|+|(u-w)*t|+|u*(tq-t)|+
        |(v-u)*(gridY u v tq zq-c)| :=
          (abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ δ+δ*1+H*δ+(2*H)*ω := by
      simp only [abs_mul]
      exact add_le_add (add_le_add (add_le_add hpos
        (mul_le_mul (by simpa only [abs_sub_comm] using hvel) ht (abs_nonneg _) hδ))
        (mul_le_mul hu (by simpa only [abs_sub_comm] using htime) (abs_nonneg _) hH0))
        (mul_le_mul huvB hrow (abs_nonneg _) (by positivity))
    _ = (H+2)*δ+2*H*ω := by ring
    _ ≤ (H+2)*ω+2*H*ω := by gcongr
    _ ≤ 4*H*ω := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) hω]

/-- Snapping the old state to a grid row changes a local affine model by
only the grid width times its slope. -/
theorem row_fit_after_snapping {F Fq a₀ a₁ t r s e H ω : ℝ}
    (hF : |Fq-F| ≤ e) (hmodel : |F-a₀-a₁*t| ≤ H*e)
    (hslope : |a₁| ≤ H) (hH : 0 ≤ H) (_hω : 0 ≤ ω) (hωe : ω ≤ e)
    (htime : |t-r-s| ≤ 3*ω) :
    |Fq-((a₀+a₁*s)+a₁*r)| ≤ (1+4*H)*e := by
  have heq : Fq-((a₀+a₁*s)+a₁*r) = (Fq-F)+(F-a₀-a₁*t)+a₁*(t-r-s) := by ring
  rw [heq]
  calc _ ≤ |Fq-F|+|F-a₀-a₁*t|+|a₁*(t-r-s)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ e+H*e+H*(3*ω) := by
      exact add_le_add (add_le_add hF hmodel)
        (by rw [abs_mul]; exact mul_le_mul hslope htime (abs_nonneg _) hH)
    _ ≤ e+H*e+H*(3*e) := by gcongr
    _ = (1+4*H)*e := by ring

end Submission.Lib.K4CommonFieldCore
