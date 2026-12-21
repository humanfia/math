/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/GridOccurrences.lean. -/
import Submission.Lib.K4CommonFieldCore.GridField

namespace Submission.Lib.K4CommonFieldCore

open Finset
open scoped Classical

/-- A grid vertex may carry many original occurrences and field values.
Selecting the row model as its representative gives one field fitting every
occurrence at each retained vertex, with no choice of a preferred occurrence. -/
theorem exists_grid_field_of_occurrences {Ω ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (w : ι → κ → ℝ) (Occ : ι → κ → Set Ω) (f g : Ω → ℝ)
    (x : ι → ℝ) (y : κ → ℝ)
    (row : κ → ℝ × ℝ) (column : ι → ℝ × ℝ)
    (rowConst : κ → ℝ) (columnConst : ι → ℝ)
    {M K γ e : ℝ} {G : ℕ}
    (hw : ∀ i j, 0 ≤ w i j) (hM : 0 < M) (hcap : ∀ i j, w i j ≤ M)
    (hK : 1 ≤ K) (hγ : 0 < γ) (he : 0 ≤ e)
    (hy : ∀ j, |y j| ≤ K)
    (hrow : ∀ j, |(row j).1| ≤ K ∧ |(row j).2| ≤ K)
    (hrowConst : ∀ j, |rowConst j| ≤ K)
    (hoccupied : ∀ i j, 0 < w i j → (Occ i j).Nonempty)
    (hrowFit : ∀ i j, ∀ a ∈ Occ i j,
      |f a - ((row j).1 + (row j).2 * x i)| ≤ e ∧ |g a - rowConst j| ≤ e)
    (hcolFit : ∀ i j, ∀ a ∈ Occ i j,
      |f a - ((column i).1 + (column i).2 * y j)| ≤ e ∧
        |g a - columnConst i| ≤ e)
    (hnear : ∀ j, (univ.filter fun j' => |y j - y j'| < γ).card ≤ G)
    (hpos : 0 < (∑ i, ∑ j, w i j) ^ 3 / (M ^ 2 * (Fintype.card ι : ℝ) ^ 2) -
      G * Fintype.card κ * ∑ i, ∑ j, w i j) :
    ∃ (β : Fin 4 → ℝ) (c : ℝ),
      (∀ i, |β i| ≤ 2 * K ^ 2 / γ) ∧ |c| ≤ K ∧
      ((∑ i, ∑ j, w i j) ^ 3 / (M ^ 2 * (Fintype.card ι : ℝ) ^ 2) -
        G * Fintype.card κ * ∑ i, ∑ j, w i j) / (Fintype.card κ : ℝ) ^ 2 ≤
        ∑ i, ∑ j, if (∀ a ∈ Occ i j,
          |f a - bilinearValue β (x i) (y j)| ≤ 3 * e + 16 * e * K / γ ∧
            |g a - c| ≤ 7 * e) then w i j else 0 := by
  classical
  let f₀ (i : ι) (j : κ) := (row j).1 + (row j).2 * x i
  let g₀ (_i : ι) (j : κ) := rowConst j
  have hcolumn (i : ι) (j : κ) (hij : 0 < w i j) :
      |f₀ i j - ((column i).1 + (column i).2 * y j)| ≤ 2 * e ∧
        |g₀ i j - columnConst i| ≤ 2 * e := by
    obtain ⟨a, ha⟩ := hoccupied i j hij
    obtain ⟨hr, hrc⟩ := hrowFit i j a ha
    obtain ⟨hc, hcc⟩ := hcolFit i j a ha
    constructor
    · exact (abs_sub_le (f₀ i j) (f a) _).trans
        (by dsimp [f₀]; rw [abs_sub_comm _ (f a)]; linarith)
    · exact (abs_sub_le (g₀ i j) (g a) _).trans
        (by dsimp [g₀]; rw [abs_sub_comm _ (g a)]; linarith)
  obtain ⟨β, c, hβ, hc, hmass⟩ := exists_grid_field w f₀ g₀ x y row column
    rowConst columnConst hw hM hcap hK hγ (mul_nonneg (by norm_num) he)
    hy hrow hrowConst
    (fun i j _ => by simp [f₀, g₀]; positivity) hcolumn hnear hpos
  refine ⟨β, c, hβ, hc, hmass.trans ?_⟩
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split_ifs with hfit hall
  · rfl
  · exfalso
    apply hall
    intro a ha
    obtain ⟨hr, hrc⟩ := hrowFit i j a ha
    constructor
    · calc |f a - bilinearValue β (x i) (y j)|
          ≤ |f a - f₀ i j| + |f₀ i j - bilinearValue β (x i) (y j)| :=
            abs_sub_le _ _ _
        _ ≤ e + (2 * e + 8 * (2 * e) * K / γ) := add_le_add hr hfit.1
        _ = 3 * e + 16 * e * K / γ := by ring
    · calc |g a - c| ≤ |g a - g₀ i j| + |g₀ i j - c| := abs_sub_le _ _ _
        _ ≤ e + 3 * (2 * e) := add_le_add hrc hfit.2
        _ = 7 * e := by ring
  · exact hw i j
  · rfl

end Submission.Lib.K4CommonFieldCore
