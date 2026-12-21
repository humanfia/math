import Mathlib
import Submission.Lib.K4ProjectedGroups.BadWindows

/-!
# Oscillating windows of a piecewise regular function

If `f` is continuous on an interval `D`, and `D` is cut at finitely many points `bs` into pieces,
then a point whose `w`-window oscillates by more than `a` either lies within `w` of a cut, or
the oscillation is already seen inside its own piece. So the oscillating set of `D` is covered
by the oscillating sets of the pieces and the `w`-neighbourhoods of the cuts. On each piece the native signal on a hidden sheet is either constant or hits each level
boundedly often (degenerate levels of `U + V √Δ`), which `volume_oscillating_le` then bounds.

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/PiecewiseWindows.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open Set MeasureTheory

noncomputable section

/-- A point whose window oscillates is near a cut, or its own piece oscillates. -/
theorem oscillating_subset_pieces {D : Set ℝ} {f : ℝ → ℝ}
    {a w : ℝ} (bs : Finset ℝ) (piece : ℝ → Set ℝ)
    (hcut : ∀ x ∈ D, ∀ y ∈ D, y ∉ piece x → ∃ b ∈ bs, b ∈ uIcc x y) :
    {x | x ∈ D ∧ ∃ y ∈ D, |y - x| ≤ w ∧ a < |f y - f x|} ⊆
      (⋃ b ∈ bs, Icc (b - w) (b + w)) ∪
        {x | x ∈ D ∧ ∃ y ∈ piece x, |y - x| ≤ w ∧ a < |f y - f x|} := by
  rintro x ⟨hx, y, hy, hyx, hmove⟩
  by_cases hyp : y ∈ piece x
  · exact Or.inr ⟨hx, y, hyp, hyx, hmove⟩
  · left
    obtain ⟨b, hb, hbxy⟩ := hcut x hx y hy hyp
    simp only [mem_iUnion, mem_Icc]
    refine ⟨b, hb, ?_⟩
    have hbx : |b - x| ≤ |y - x| := by
      rcases le_total x y with hxy | hxy
      · rw [uIcc_of_le hxy] at hbxy
        rw [abs_of_nonneg (by linarith [hbxy.1]), abs_of_nonneg (by linarith)]
        linarith [hbxy.2]
      · rw [uIcc_of_ge hxy] at hbxy
        rw [abs_of_nonpos (by linarith [hbxy.2]), abs_of_nonpos (by linarith)]
        linarith [hbxy.1]
    have := abs_le.mp (hbx.trans hyx)
    constructor <;> linarith [this.1, this.2]

end

end Submission.Lib.K4ProjectedGroups

namespace Submission.Lib.K4ProjectedGroups

open Set MeasureTheory

/-- The cut neighbourhoods have measure at most `2 w` per cut. -/
theorem volume_cut_nbhd_le (bs : Finset ℝ) (w : ℝ) :
    volume (⋃ b ∈ bs, Icc (b - w) (b + w)) ≤ ENNReal.ofReal (bs.card * (2 * w)) := by
  calc volume (⋃ b ∈ bs, Icc (b - w) (b + w))
      ≤ ∑ b ∈ bs, volume (Icc (b - w) (b + w)) := measure_biUnion_finset_le _ _
    _ = ∑ _b ∈ bs, ENNReal.ofReal (2 * w) := by
        apply Finset.sum_congr rfl; intro b _
        rw [Real.volume_Icc]; congr 1; ring
    _ = ENNReal.ofReal (bs.card * (2 * w)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]

end Submission.Lib.K4ProjectedGroups
