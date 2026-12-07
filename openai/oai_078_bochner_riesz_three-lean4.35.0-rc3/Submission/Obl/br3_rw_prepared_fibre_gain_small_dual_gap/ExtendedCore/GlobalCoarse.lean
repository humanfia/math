-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/GlobalCoarse.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.CoarseMixture
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowGeometry

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.GlobalCoarse

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
  (roundGrid roundGrid_box roundGrid_coordinate_close roundGrid_close roundGrid_separated WCfg)

/-- The original incidence relation remains accurate after rounding both
coordinates to a common coarser grid. -/
theorem rounded_incidence {ρ : ℝ} {M : ℕ} (hM : 0 < M) (hρ : ρ ≤ 1 / (M : ℝ))
    (x l : Plane) (hx : |x 0| ≤ 1) (hl : ∀ i : Fin 2, |l i| ≤ 1)
    (hinc : |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    |roundGrid (1 / (M : ℝ)) x 1 - roundGrid (1 / (M : ℝ)) l 0 *
        roundGrid (1 / (M : ℝ)) x 0 - roundGrid (1 / (M : ℝ)) l 1| ≤
      5 * (1 / (M : ℝ)) := by
  let h := 1 / (M : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  let X := roundGrid h x
  let L := roundGrid h l
  have hX0 : |X 0 - x 0| ≤ h := roundGrid_coordinate_close hh x 0
  have hX1 : |X 1 - x 1| ≤ h := roundGrid_coordinate_close hh x 1
  have hL0 : |L 0 - l 0| ≤ h := roundGrid_coordinate_close hh l 0
  have hL1 : |L 1 - l 1| ≤ h := roundGrid_coordinate_close hh l 1
  have hLb : |L 0| ≤ 1 := roundGrid_box M hM l hl 0
  have hp1 : |L 0 * (X 0 - x 0)| ≤ h := by
    rw [abs_mul]
    exact (mul_le_mul hLb hX0 (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hp2 : |(L 0 - l 0) * x 0| ≤ h := by
    rw [abs_mul]
    exact (mul_le_mul hL0 hx (abs_nonneg _) hh.le).trans_eq (mul_one _)
  have hid : X 1 - L 0 * X 0 - L 1 =
      (x 1 - l 0 * x 0 - l 1) + (X 1 - x 1) -
        L 0 * (X 0 - x 0) - (L 0 - l 0) * x 0 - (L 1 - l 1) := by ring
  change |X 1 - L 0 * X 0 - L 1| ≤ 5 * h
  rw [hid]
  have h1 := abs_add_le (x 1 - l 0 * x 0 - l 1) (X 1 - x 1)
  have h2 := abs_sub_le ((x 1 - l 0 * x 0 - l 1) + (X 1 - x 1)) 0 (L 0 * (X 0 - x 0))
  have h3 := abs_sub_le (((x 1 - l 0 * x 0 - l 1) + (X 1 - x 1)) -
    L 0 * (X 0 - x 0)) 0 ((L 0 - l 0) * x 0)
  have h4 := abs_sub_le ((((x 1 - l 0 * x 0 - l 1) + (X 1 - x 1)) -
    L 0 * (X 0 - x 0)) - (L 0 - l 0) * x 0) 0 (L 1 - l 1)
  simp only [sub_zero, zero_sub, abs_neg] at h2 h3 h4
  change ρ ≤ h at hρ
  linarith

/-- A global coarse weighted configuration, with the actual ordinary grid
labels for lines. Its point laws average all original incidences in a coarse
point cell; all such cells have their original common population. -/
theorem configuration {ρ C s d : ℝ} {M : ℕ} (hM : 0 < M) (hρ : 0 < ρ)
    (hρM : ρ ≤ 1 / (M : ℝ)) (hC : 1 ≤ C)
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (P : Finset Plane) (T : Plane → Finset Plane) (m π : ℕ)
    (hP : P.Nonempty) (hm : 0 < m) (hπ : 0 < π)
    (hpop : ∀ y ∈ P.image (roundGrid (1 / (M : ℝ))),
      (CoarseMixture.fibre P (roundGrid (1 / (M : ℝ))) y).card = π)
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hPb : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hTb : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (hPNC : Nonconcentrated ρ d C P)
    (hTNC : ∀ x ∈ P, Nonconcentrated ρ s C (T x))
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    WCfg (1 / (M : ℝ)) (9 * C) 5 s d
      (P.image (roundGrid (1 / (M : ℝ))))
      (CoarseMixture.lines P T (roundGrid (1 / (M : ℝ))))
      (CoarseMixture.weight P T (roundGrid (1 / (M : ℝ))) m) := by
  have hh : 0 < 1 / (M : ℝ) := by positivity
  have hbox (v : Plane) (hv : |v 0| ≤ 1 ∧ |v 1| ≤ 1) (i : Fin 2) : |v i| ≤ 1 := by
    fin_cases i
    · exact hv.1
    · exact hv.2
  apply CoarseMixture.configuration hρ hρM hC hs hs2 hd hd2 P T _ m π hP hm hπ hpop hcard
  · intro x hx
    exact roundGrid_close hh x
  · intro x hx l hl
    exact roundGrid_close hh l
  · intro x hx
    exact ⟨roundGrid_box M hM x (hbox x (hPb x hx)) 0,
      roundGrid_box M hM x (hbox x (hPb x hx)) 1⟩
  · intro x hx l hl
    exact ⟨roundGrid_box M hM l (hbox l (hTb x hx l hl)) 0,
      roundGrid_box M hM l (hbox l (hTb x hx l hl)) 1⟩
  · exact roundGrid_separated hh
  · exact hPNC
  · exact hTNC
  · intro x hx l hl
    exact rounded_incidence hM hρM x l (hPb x hx).1 (hbox l (hTb x hx l hl)) (hinc x hx l hl)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.GlobalCoarse
