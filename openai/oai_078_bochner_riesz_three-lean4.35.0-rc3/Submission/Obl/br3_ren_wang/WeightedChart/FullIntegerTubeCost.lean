-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/FullIntegerTubeCost.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FullOriginalScalarClock

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ProfileSelection (gridLogProfile)

/-- The actual relative point profile is an exact block-unit sample.
Occupied original root cells are retained in the constant. -/
theorem relative_grid_profile_log_match {N : ℕ} (hN : 0 < N)
    (P : Finset Plane) (j : ℕ) :
    ((N : ℝ) * Real.log 2) * (gridLogProfile N P j - gridLogProfile N P 0) =
      Real.log (((P.image (blockGrid N j)).card : ℝ)) -
        Real.log (((P.image (blockGrid N 0)).card : ℝ)) := by
  have hB : (N : ℝ) * Real.log 2 ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr hN) (Real.log_pos (by norm_num))).ne'
  unfold gridLogProfile
  field_simp

/-- The full ordinary cost in original block units, at natural cuts. -/
noncomputable def fullIntegerWindowCost (h : ℕ → ℝ) (s γ : ℝ)
    (a b u v : ℕ) : ℝ := fullLogWindowCost h 1 s γ a b u v

/-- The full head/coarse tube cost at natural ORIGINAL cuts. Coarse
cuts are absolute point levels. The fine outer branch is raw central. -/
noncomputable def fullIntegerBallCost (h : ℕ → ℝ) (sH sC γ κ : ℝ)
    (M a k oP oQ u v p q r z : ℕ) : ℝ :=
  fullIntegerWindowCost h sH γ 0 a oP oQ +
    ((h (a + u) - h a + fullIntegerWindowCost h sC γ (a + u) (a + u + k) p q) +
      (h (a + v) - h a + fullIntegerWindowCost h sC γ (a + v) (a + v + k) r z)) / 2 +
    κ * ((v : ℝ) - u) + ((M : ℝ) - a - k - v)

/-- Exact block-unit samples preserve every full ordinary branch. -/
theorem fullIntegerWindowCost_sampled {N M a b u v : ℕ} (hN : 0 < N)
    (P : Finset Plane) {h : ℕ → ℝ} {s γ C : ℝ}
    (ha : a ≤ M) (hu : u ≤ M) (hv : v ≤ M)
    (hmatch : ∀ j ≤ M, ((N : ℝ) * Real.log 2) * h j =
      Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) :
    ((N : ℝ) * Real.log 2) * fullIntegerWindowCost h s γ a b u v =
      fullOriginalWindowCost N P s γ a b u v := by
  let B := (N : ℝ) * Real.log 2
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hA : B * (h u - h a) = Real.log (((P.image (blockGrid N u)).card : ℝ)) -
      Real.log (((P.image (blockGrid N a)).card : ℝ)) := by
    nlinarith only [hmatch u hu, hmatch a ha]
  have hV : B * (h v - h a) = Real.log (((P.image (blockGrid N v)).card : ℝ)) -
      Real.log (((P.image (blockGrid N a)).card : ℝ)) := by
    nlinarith only [hmatch v hv, hmatch a ha]
  unfold fullIntegerWindowCost fullOriginalWindowCost fullLogWindowCost
  simp only [one_mul]
  rw [← cutCost_nonneg_homogeneous hB, hA, hV]

/-- An ALL-NATURAL-cut gain realizes the actual inherited finite
infimum directly. No continuum interpolation or point-profile regularity
is needed, and no point-profile rounding error is paid. -/
theorem full_integer_gain_realizes_original_profiles
    {N J a k M t : ℕ} (hN : 0 < N)
    (hfit : a + k ≤ M) (hmesh : tubeClockScale N a k M ≤ mesh J t)
    (P : Finset Plane) (h : ℕ → ℝ) {sH sC γ E κ G C : ℝ}
    (hend : (N : ℝ) * (M - (a + k) : ℕ) ≤ (J : ℝ) * t + E)
    (hmatch : ∀ j ≤ M, ((N : ℝ) * Real.log 2) * h j =
      Real.log (((P.image (blockGrid N j)).card : ℝ)) - C)
    (hgain : ∀ oP oQ u v p q r z : ℕ,
      oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ M →
      a + u ≤ p → p ≤ q → q ≤ a + u + k →
      a + v ≤ r → r ≤ z → z ≤ a + v + k →
      G ≤ fullIntegerBallCost h sH sC γ κ M a k oP oQ u v p q r z) :
    ((N : ℝ) * Real.log 2) * G - (((|κ| + 1) * N + E) * Real.log 2) ≤
      fullOriginalWindowProfile N P sH γ 0 a +
        inheritedWindowProfile J
          (fun j => Real.log (((P.image (blockGrid N (chartParentLevel N a k M J j))).card : ℝ)) -
            Real.log (((P.image (blockGrid N a)).card : ℝ)) +
            fullOriginalWindowProfile N P sC γ (chartParentLevel N a k M J j) k) κ 0 t := by
  apply clocked_cut_infimum_lower hN hfit hmesh
    (fun j => Real.log (((P.image (blockGrid N j)).card : ℝ)))
    (fullOriginalWindowCost N P sH γ) (fullOriginalWindowCost N P sC γ) hend
  intro oP oQ u v p q r z hoPQ hoQa huv hvM hup hpq hq hvr hrz hz
  have hB : 0 ≤ (N : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hscaled := mul_le_mul_of_nonneg_left
    (hgain oP oQ u v p q r z hoPQ hoQa huv hvM hup hpq hq hvr hrz hz) hB
  have hO := fullIntegerWindowCost_sampled (s := sH) (γ := γ) (b := a) hN P
    (Nat.zero_le M) (by omega : oP ≤ M) (by omega : oQ ≤ M) hmatch
  have hU := fullIntegerWindowCost_sampled (s := sC) (γ := γ) (b := a + u + k) hN P
    (by omega : a + u ≤ M) (by omega : p ≤ M) (by omega : q ≤ M) hmatch
  have hV := fullIntegerWindowCost_sampled (s := sC) (γ := γ) (b := a + v + k) hN P
    (by omega : a + v ≤ M) (by omega : r ≤ M) (by omega : z ≤ M) hmatch
  have ha := hmatch a (by omega)
  have hu := hmatch (a + u) (by omega)
  have hv := hmatch (a + v) (by omega)
  rw [Nat.cast_sub hfit, Nat.cast_add]
  unfold fullIntegerBallCost at hscaled
  nlinarith only [hscaled, hO, hU, hV, ha, hu, hv]

end Submission.Obl.br3_ren_wang.WeightedChart
