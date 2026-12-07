-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- SupercriticalChart/Chart/PencilCounts.lean; existing attribution follows.
-- Adapted from this LOT tree, o209/x0827, commit 310deabaf25b2040e7c6eecb4910fdf3d5ed2323.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/Chart/PencilCounts.lean.
-- Original attribution and proof retained; owned namespace/imports adapted.
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.TubeLabels
import Submission.Lib.BR3PrefixMass

/-!
# Pencil lines in short slope intervals

Own code of session x0827. Lines through one point with incidence width `ρ` and slopes in an
interval of length `2 w`, with `w, ρ` at most the grid mesh `2^{-Nj}`, meet at most `16` cells of
the level-`j` grid. If every occupied level-`j` cell of the pencil holds exactly `μ` lines
(exact pencil regularity), the interval holds at most `16 μ` lines.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.Chart

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (residual)
open Submission.Obl.br3_ren_wang.SupercriticalChart.P157
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- The cells of the lines through `x` with slopes near `c` lie in a `4 × 4` box. -/
theorem slope_interval_cells {N j : ℕ} {x : Plane} {c w ρ : ℝ} {T : Finset Plane}
    (hx : |x 0| ≤ 1) (hw : 0 ≤ w) (hwm : w ≤ 1 / (2 : ℝ) ^ (N * j))
    (hρm : ρ ≤ 1 / (2 : ℝ) ^ (N * j))
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ) :
    (T.filter (fun l => |l 0 - c| ≤ w)).image (blockGrid N j) ⊆
      (Finset.Icc (⌊(2 : ℝ) ^ (N * j) * (c - w)⌋) (⌊(2 : ℝ) ^ (N * j) * (c - w)⌋ + 3) ×ˢ
        Finset.Icc (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ - 3)
          (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ + 3)).image
        (fun p : ℤ × ℤ => ![p.1, p.2]) := by
  intro g hg
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hg
  obtain ⟨hlT, hlc⟩ := mem_filter.mp hl
  set M : ℝ := (2 : ℝ) ^ (N * j) with hMdef
  have hM : 0 < M := by positivity
  have hMw : M * w ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hwm hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  have hMρ : M * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hρm hM.le
    rwa [mul_one_div_cancel hM.ne'] at this
  rw [abs_le] at hlc
  have hres := hinc l hlT
  rw [abs_le] at hres
  -- slope coordinate
  have hs1 : ⌊M * (c - w)⌋ ≤ ⌊M * l 0⌋ := Int.floor_mono (by nlinarith)
  have hs2 : ⌊M * l 0⌋ ≤ ⌊M * (c - w)⌋ + 3 := by
    have h1 : M * l 0 ≤ M * (c - w) + 2 := by nlinarith
    have h2 := Int.floor_le (M * (c - w))
    have h3 := Int.lt_floor_add_one (M * (c - w))
    have h4 := Int.floor_le (M * l 0)
    have : (⌊M * l 0⌋ : ℝ) < ⌊M * (c - w)⌋ + 4 := by linarith
    exact_mod_cast (show (⌊M * l 0⌋ : ℝ) ≤ ⌊M * (c - w)⌋ + 3 by
      have := Int.cast_lt.mp (show ((⌊M * l 0⌋ : ℤ) : ℝ) < ((⌊M * (c - w)⌋ + 4 : ℤ) : ℝ) by
        push_cast; linarith)
      exact_mod_cast (Int.lt_add_one_iff.mp (by linarith [this] : ⌊M * l 0⌋ < ⌊M * (c - w)⌋ + 3 + 1)))
  -- intercept coordinate: l 1 is close to x 1 - c x 0
  have hx0 := abs_le.mp hx
  have hint : |l 1 - (x 1 - c * x 0)| ≤ w + ρ := by
    have he : l 1 - (x 1 - c * x 0) = -(x 1 - l 0 * x 0 - l 1) + (c - l 0) * x 0 := by ring
    rw [he]
    calc |-(x 1 - l 0 * x 0 - l 1) + (c - l 0) * x 0|
        ≤ |-(x 1 - l 0 * x 0 - l 1)| + |(c - l 0) * x 0| := abs_add_le _ _
      _ ≤ ρ + w * 1 := by
          rw [abs_neg, abs_mul]
          refine add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
          exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) hx (abs_nonneg _) hw
      _ = w + ρ := by ring
  rw [abs_le] at hint
  have hi1 : ⌊M * (x 1 - c * x 0)⌋ - 3 ≤ ⌊M * l 1⌋ := by
    have h1 : M * (x 1 - c * x 0) - 2 ≤ M * l 1 := by nlinarith
    have h2 := Int.floor_le (M * (x 1 - c * x 0))
    have h3 := Int.lt_floor_add_one (M * l 1)
    have : ((⌊M * (x 1 - c * x 0)⌋ : ℤ) : ℝ) - 3 < (⌊M * l 1⌋ : ℝ) + 1 := by linarith
    have : ⌊M * (x 1 - c * x 0)⌋ - 3 < ⌊M * l 1⌋ + 1 := by exact_mod_cast this
    omega
  have hi2 : ⌊M * l 1⌋ ≤ ⌊M * (x 1 - c * x 0)⌋ + 3 := by
    have h1 : M * l 1 ≤ M * (x 1 - c * x 0) + 2 := by nlinarith
    have h2 := Int.lt_floor_add_one (M * (x 1 - c * x 0))
    have h3 := Int.floor_le (M * l 1)
    have : (⌊M * l 1⌋ : ℝ) < ((⌊M * (x 1 - c * x 0)⌋ : ℤ) : ℝ) + 3 := by linarith
    have : ⌊M * l 1⌋ < ⌊M * (x 1 - c * x 0)⌋ + 3 := by exact_mod_cast this
    omega
  refine mem_image.mpr ⟨(⌊M * l 0⌋, ⌊M * l 1⌋), ?_, ?_⟩
  · rw [mem_product, mem_Icc, mem_Icc]
    exact ⟨⟨hs1, hs2⟩, ⟨hi1, hi2⟩⟩
  · funext i
    fin_cases i <;> rfl

/-- Lines through one point in a short slope interval: at most `28 μ` under exact pencil
regularity at a level whose mesh exceeds the interval half-length and the incidence width. -/
theorem slope_interval_count {N j : ℕ} {x : Plane} {c w ρ : ℝ} {T : Finset Plane} {μ : ℕ}
    (hx : |x 0| ≤ 1) (hw : 0 ≤ w) (hwm : w ≤ 1 / (2 : ℝ) ^ (N * j))
    (hρm : ρ ≤ 1 / (2 : ℝ) ^ (N * j))
    (hinc : ∀ l ∈ T, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hμ : ∀ g ∈ T.image (blockGrid N j), (T.filter (fun l => blockGrid N j l = g)).card = μ) :
    ((T.filter (fun l => |l 0 - c| ≤ w)).card : ℝ) ≤ 28 * μ := by
  classical
  set S := T.filter (fun l => |l 0 - c| ≤ w)
  have hsub := slope_interval_cells (N := N) (j := j) (c := c) (T := T) hx hw hwm hρm hinc
  have hcells : ((S.image (blockGrid N j)).card : ℝ) ≤ 28 := by
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := Finset.Icc (⌊(2 : ℝ) ^ (N * j) * (c - w)⌋)
        (⌊(2 : ℝ) ^ (N * j) * (c - w)⌋ + 3) ×ˢ
      Finset.Icc (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ - 3)
        (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ + 3)) (f := fun p : ℤ × ℤ => ![p.1, p.2])
    rw [card_product, Int.card_Icc, Int.card_Icc] at h2
    have h3 : (⌊(2 : ℝ) ^ (N * j) * (c - w)⌋ + 3 + 1 - ⌊(2 : ℝ) ^ (N * j) * (c - w)⌋).toNat *
        (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ + 3 + 1 -
          (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ - 3)).toNat = 28 := by
      have e1 : ⌊(2 : ℝ) ^ (N * j) * (c - w)⌋ + 3 + 1 - ⌊(2 : ℝ) ^ (N * j) * (c - w)⌋ = 4 := by
        ring
      have e2 : ⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ + 3 + 1 -
          (⌊(2 : ℝ) ^ (N * j) * (x 1 - c * x 0)⌋ - 3) = 7 := by ring
      rw [e1, e2]; rfl
    rw [h3] at h2
    exact_mod_cast h1.trans h2
  have hfib := Finset.card_eq_sum_card_fiberwise (f := blockGrid N j) (s := S)
    (t := S.image (blockGrid N j)) (fun l hl => mem_image_of_mem _ hl)
  have hle : ∀ g ∈ S.image (blockGrid N j), (S.filter (fun l => blockGrid N j l = g)).card ≤ μ := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hg
    have hlT : l ∈ T := (mem_filter.mp hl).1
    rw [← hμ (blockGrid N j l) (mem_image_of_mem _ hlT)]
    apply card_le_card
    intro z hz
    obtain ⟨hzS, hzg⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_filter.mp hzS).1, hzg⟩
  calc (S.card : ℝ) = ∑ g ∈ S.image (blockGrid N j), ((S.filter (fun l => blockGrid N j l = g)).card : ℝ) := by
        exact_mod_cast hfib
    _ ≤ ∑ _g ∈ S.image (blockGrid N j), (μ : ℝ) := sum_le_sum (fun g hg => by exact_mod_cast hle g hg)
    _ = (S.image (blockGrid N j)).card * μ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 28 * μ := mul_le_mul_of_nonneg_right hcells (Nat.cast_nonneg _)

end Submission.Obl.br3_ren_wang.SupercriticalChart.Chart
