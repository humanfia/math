/- Adapted from: here:o088
 Original finite weighted ABC helpers by x0331. -/
import Submission.Lib.BR3ScalarExpansion

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- Shift a fine intercept bin into the unit chart of its coarse strip. -/
noncomputable def stripGridCoord (δ r : ℝ) (i n : ℤ) : ℝ :=
  (δ * (n : ℝ) - r * (i : ℝ) + δ) / (2 * r)

theorem stripGridCoord_unit {δ r u : ℝ} {i n : ℤ}
    (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r)
    (hn : ⌊u / δ⌋ = n) (hi : ⌊u / r⌋ = i) :
    stripGridCoord δ r i n ∈ Set.Icc (0 : ℝ) 1 := by
  have hflo : (n : ℝ) * δ ≤ u :=
    (le_div_iff₀ hδ).mp (by simpa only [hn] using Int.floor_le (u / δ))
  have hfhi : u < ((n : ℝ) + 1) * δ :=
    (div_lt_iff₀ hδ).mp (by simpa only [hn] using Int.lt_floor_add_one (u / δ))
  have hclo : (i : ℝ) * r ≤ u :=
    (le_div_iff₀ hr).mp (by simpa only [hi] using Int.floor_le (u / r))
  have hchi : u < ((i : ℝ) + 1) * r :=
    (div_lt_iff₀ hr).mp (by simpa only [hi] using Int.lt_floor_add_one (u / r))
  constructor
  · exact div_nonneg (by nlinarith) (by positivity)
  · apply (div_le_iff₀ (show 0 < 2 * r by positivity)).mpr
    nlinarith

theorem stripGridCoord_separated {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (i n m : ℤ) (hnm : n ≠ m) :
    δ / (2 * r) ≤ |stripGridCoord δ r i n - stripGridCoord δ r i m| := by
  have habs : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
    have hp : (0 : ℤ) < |n - m| := abs_pos.mpr (sub_ne_zero.mpr hnm)
    exact_mod_cast (show (1 : ℤ) ≤ |n - m| by omega)
  have heq : stripGridCoord δ r i n - stripGridCoord δ r i m =
      (δ / (2 * r)) * ((n : ℝ) - (m : ℝ)) := by dsimp [stripGridCoord]; ring
  rw [heq, abs_mul, abs_of_pos (div_pos hδ (by positivity))]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs
    (show 0 ≤ δ / (2 * r) by positivity)

theorem floor_cell_left_unit {r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    r * (⌊x / r⌋ : ℤ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hlo : (0 : ℝ) ≤ (⌊x / r⌋ : ℤ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (div_nonneg hx.1 hr.le))
  have hhi := (le_div_iff₀ hr).mp (Int.floor_le (x / r))
  exact ⟨mul_nonneg hr.le hlo, by nlinarith [hx.2]⟩

/-- At delta = r squared, the new ABC mesh is exactly r/2. Quantizing both
intercepts and the original longitudinal coordinate changes the projection by
at most three of these new mesh units. No alignment of the grids is assumed. -/
theorem stripGridCoord_projection_close {δ r x y w₀ w : ℝ}
    (hr : 0 < r) (hδ : δ = r * r) (hww : |w₀ - w| ≤ r) (i : ℤ) :
    |stripGridCoord δ r i ⌊(y - w₀ * x) / δ⌋ +
        ((w₀ - w) / (2 * r)) * (r * (⌊x / r⌋ : ℤ)) -
      stripGridCoord δ r i ⌊(y - w * x) / δ⌋| ≤ 3 * (r / 2) := by
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hfirst : |δ * (⌊(y - w₀ * x) / δ⌋ : ℤ) - (y - w₀ * x)| ≤ δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hδpos (y - w₀ * x)
  have hlast : |(y - w * x) - δ * (⌊(y - w * x) / δ⌋ : ℤ)| ≤ δ := by
    simpa only [Real.dist_eq] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hδpos (y - w * x)
  have hx : |r * (⌊x / r⌋ : ℤ) - x| ≤ r := by
    simpa only [Real.dist_eq, abs_sub_comm] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hr x
  have hmiddle : |(w₀ - w) * (r * (⌊x / r⌋ : ℤ) - x)| ≤ δ := by
    rw [abs_mul, hδ]
    exact mul_le_mul hww hx (abs_nonneg _) hr.le
  let num := δ * (⌊(y - w₀ * x) / δ⌋ : ℤ) +
    (w₀ - w) * (r * (⌊x / r⌋ : ℤ)) - δ * (⌊(y - w * x) / δ⌋ : ℤ)
  have hnum : |num| ≤ 3 * δ := by
    calc
      _ = |(δ * (⌊(y - w₀ * x) / δ⌋ : ℤ) - (y - w₀ * x)) +
          (w₀ - w) * (r * (⌊x / r⌋ : ℤ) - x) +
          ((y - w * x) - δ * (⌊(y - w * x) / δ⌋ : ℤ))| := by
        congr 1
        dsimp [num]
        ring
      _ ≤ |δ * (⌊(y - w₀ * x) / δ⌋ : ℤ) - (y - w₀ * x)| +
          |(w₀ - w) * (r * (⌊x / r⌋ : ℤ) - x)| +
          |(y - w * x) - δ * (⌊(y - w * x) / δ⌋ : ℤ)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 3 * δ := by linarith
  have heq : stripGridCoord δ r i ⌊(y - w₀ * x) / δ⌋ +
      ((w₀ - w) / (2 * r)) * (r * (⌊x / r⌋ : ℤ)) -
      stripGridCoord δ r i ⌊(y - w * x) / δ⌋ = num / (2 * r) := by
    dsimp [stripGridCoord, num]
    ring
  rw [heq, abs_div, abs_of_pos (show 0 < 2 * r by positivity)]
  apply (div_le_iff₀ (show 0 < 2 * r by positivity)).mpr
  nlinarith [hδ]

end Submission.Lib.BR3ABCTools
