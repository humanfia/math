/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Support/DescendantBoxes.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Support/DescendantBoxes.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/DescendantBoxes.lean. Existing attributions are retained below.
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support.Interface
import Submission.Obl.k4_clean_cover_graph_atlas.Frames
import Submission.Lib.K4XInterface.Charts

/-!
# Base boxes of descendant packets in an ancestor's frame

In the frame of a packet `b` (`zc_b = Q_b⁻¹ (y - c_b - t u_b)`), the lines of a descendant `d`
stay, during `d`'s block, within `(∑ |Q_b⁻¹|) (∑ |Q_d|) 2 κ + |t - t_d| 2 κ 2^{T_b}` of the frame
point of one reference line of `d` at `d`'s block midpoint: two lines of `d` differ by `Q_d` times
a vector of size at most `2 κ`, and a line of `b` moves by at most `2 κ 2^{T_b}` per unit time.
Also `∑ |Q⁻¹| = ∑ |Q| / |det Q|` for `2 × 2` matrices.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support

noncomputable section

open Set Matrix
open Submission.Obl.k4_clean_cover_graph_atlas Submission.Lib.K4XInterface

/-- **Descendant boxes.** -/
theorem descendant_frame_close {Q_b Q_d : Matrix (Fin 2) (Fin 2) ℝ} (hQd : Q_d.det ≠ 0)
    {c_b u_b c_d u_d : EuclideanSpace ℝ (Fin 2)} {κ : ℝ} {T_b : ℕ} {l l₀ : ℕ × (Fin 6 → ℝ)}
    {t t_d : ℝ}
    (hl : ‖Matrix.toEuclideanLin Q_d⁻¹ (gy l t - c_d - t • u_d)‖ ≤ κ)
    (hl₀ : ‖Matrix.toEuclideanLin Q_d⁻¹ (gy l₀ t - c_d - t • u_d)‖ ≤ κ)
    (hv₀ : ‖Matrix.toEuclideanLin Q_b⁻¹ (gv l₀ - u_b)‖ ≤ 2 * κ * (2 : ℝ) ^ T_b) :
    ‖zc Q_b c_b u_b l t - zc Q_b c_b u_b l₀ t_d‖ ≤
      (∑ e : Fin 2, ∑ e' : Fin 2, |Q_b⁻¹ e e'|) * (∑ e : Fin 2, ∑ e' : Fin 2, |Q_d e e'|) *
        (2 * κ) + |t - t_d| * (2 * κ * (2 : ℝ) ^ T_b) := by
  have hsplit : zc Q_b c_b u_b l t - zc Q_b c_b u_b l₀ t_d =
      Matrix.toEuclideanLin Q_b⁻¹ (gy l t - gy l₀ t) +
        (t - t_d) • Matrix.toEuclideanLin Q_b⁻¹ (gv l₀ - u_b) := by
    unfold zc
    have h1 := gy_offset_eq l₀ c_b u_b t_d t
    have h3 : gy l t - c_b - t • u_b = (gy l t - gy l₀ t) + (gy l₀ t - c_b - t • u_b) := by abel
    rw [h3, h1, map_add, map_add, map_smul]
    abel
  -- two lines of the descendant differ by `Q_d` times a vector of size at most `2 κ`
  have hdiff : gy l t - gy l₀ t = Matrix.toEuclideanLin Q_d
      (Matrix.toEuclideanLin Q_d⁻¹ (gy l t - c_d - t • u_d) -
        Matrix.toEuclideanLin Q_d⁻¹ (gy l₀ t - c_d - t • u_d)) := by
    rw [← map_sub, Submission.Lib.K4XInterface.toEuclideanLin_inv_cancel Q_d hQd]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hdiff]
    have hsb : 0 ≤ ∑ e : Fin 2, ∑ e' : Fin 2, |Q_b⁻¹ e e'| := by positivity
    have hsd : 0 ≤ ∑ e : Fin 2, ∑ e' : Fin 2, |Q_d e e'| := by positivity
    have hvec : ‖Matrix.toEuclideanLin Q_d⁻¹ (gy l t - c_d - t • u_d) -
        Matrix.toEuclideanLin Q_d⁻¹ (gy l₀ t - c_d - t • u_d)‖ ≤ 2 * κ := by
      calc _ ≤ ‖Matrix.toEuclideanLin Q_d⁻¹ (gy l t - c_d - t • u_d)‖ +
            ‖Matrix.toEuclideanLin Q_d⁻¹ (gy l₀ t - c_d - t • u_d)‖ := norm_sub_le _ _
        _ ≤ κ + κ := add_le_add hl hl₀
        _ = 2 * κ := by ring
    refine (norm_toEuclideanLin_le_sum _ _).trans ?_
    calc (∑ e : Fin 2, ∑ e' : Fin 2, |Q_b⁻¹ e e'|) * ‖Matrix.toEuclideanLin Q_d
          (Matrix.toEuclideanLin Q_d⁻¹ (gy l t - c_d - t • u_d) -
            Matrix.toEuclideanLin Q_d⁻¹ (gy l₀ t - c_d - t • u_d))‖
        ≤ (∑ e : Fin 2, ∑ e' : Fin 2, |Q_b⁻¹ e e'|) * ((∑ e : Fin 2, ∑ e' : Fin 2, |Q_d e e'|) *
          ‖Matrix.toEuclideanLin Q_d⁻¹ (gy l t - c_d - t • u_d) -
            Matrix.toEuclideanLin Q_d⁻¹ (gy l₀ t - c_d - t • u_d)‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_sum _ _) hsb
      _ ≤ (∑ e : Fin 2, ∑ e' : Fin 2, |Q_b⁻¹ e e'|) * ((∑ e : Fin 2, ∑ e' : Fin 2, |Q_d e e'|) *
          (2 * κ)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvec hsd) hsb
      _ = _ := by ring
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hv₀ (abs_nonneg _)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Support
