import Mathlib
import ChallengeDeps
import Submission.Obl.P5s__shift_constant.Core
set_option linter.unusedVariables false

/-!
# `Submission.P5s.shift_constant`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.P5s__shift_constant`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/P5s__shift_constant/`
belong to this obligation.

## Proof

Extend `f : PositiveReal → PositiveReal` to `extendF f : ℝ → ℝ` (value `0` on `x ≤ 0`).
Squaring both (positive) sides of the two admissibility inequalities gives, for all `x, y > 0`,
`0 < extendF f x` and `4 x (extendF f y) ≤ (extendF f x + y)^2 ≤ 2 x^2 + 2 (extendF f y)^2`,
i.e. `Core.AdmF (extendF f)` (`isAdmF_of_IsAdmissible`).

The classification `Core.hclassify` (proved in `Submission/Obl/P5s__shift_constant/Core.lean`)
then gives `∃ c ≥ 0, ∀ x > 0, extendF f x = x + c`. Its ingredients: at the pair `(F y, y)` the
two squared bounds coincide, so `F (F y) = 2 F y - y`; with the shift `d x = F x - x` this makes
the forward orbits `F^[k] y = y + k d y`, which stay positive, hence `d y ≥ 0`; the average of the
two bounds on `(F x + y)^2` is `(x + F y)^2`, and factoring the difference of squares gives the key
bound `|d x - d y| ≤ (x - F y)^2 / (x + y + F x + F y)`; that bound forces all positive `d`-values
to be a single common `b* > 0`; and a fixed point `b` and a `b*`-point cannot coexist (separation
puts `b` below every `b*`-point, and the upper bound at `(x, y) = (b + b*, b)` would give
`4 (b + b*)^2 ≤ 2 (b + b*)^2 + 2 b^2`), so `F x = x + c` on all `x > 0`.

For `x : PositiveReal`, `extendF f (x : ℝ) = (f x : ℝ)` (`extendF_eq`, with `x = ⟨x.1, x.2⟩`), so
`(f x : ℝ) = x.1 + c`. The extra hypotheses (functional equation, shift nonnegativity, shift bound)
are consequences of `IsAdmissible` and are not used. ∎
-/

namespace Submission.Obl.P5s__shift_constant

open IMO2026P5

/-- Extend `f : PositiveReal → PositiveReal` to all of `ℝ` (value `0` on `x ≤ 0`). -/
noncomputable def extendF (f : PositiveReal → PositiveReal) : ℝ → ℝ :=
  fun x => if hx : 0 < x then (f ⟨x, hx⟩ : ℝ) else 0

theorem extendF_eq (f : PositiveReal → PositiveReal) (x : ℝ) (hpos : 0 < x) :
    extendF f x = (f ⟨x, hpos⟩ : ℝ) := by
  dsimp [extendF]
  simp [hpos]

/-- The extension of an admissible `f` satisfies the squared condition `Core.AdmF`. -/
theorem isAdmF_of_IsAdmissible (f : PositiveReal → PositiveReal) (hf : IsAdmissible f) :
    Submission.Obl.P5s__shift_constant.Core.AdmF (extendF f) := by
  constructor
  · intro x hx
    rw [extendF_eq f x hx]
    exact (f ⟨x, hx⟩).2
  · intro x y hx hy
    -- (U): (F x + y) / 2 ≤ sqrt ((x² + F y²) / 2), in extendF form.
    have h1 : (extendF f x + y) / 2 ≤ Real.sqrt ((x ^ 2 + (extendF f y) ^ 2) / 2) := by
      simpa [extendF_eq f x hx, extendF_eq f y hy] using (hf ⟨x, hx⟩ ⟨y, hy⟩).1
    -- (L): sqrt (x F y) ≤ (F x + y) / 2, in extendF form.
    have h2 : Real.sqrt (x * (extendF f y)) ≤ (extendF f x + y) / 2 := by
      simpa [extendF_eq f x hx, extendF_eq f y hy] using (hf ⟨x, hx⟩ ⟨y, hy⟩).2
    have hxv : 0 < extendF f x := by
      rw [extendF_eq f x hx]
      exact (f ⟨x, hx⟩).2
    have hhalf : 0 < (extendF f x + y) / 2 := by
      apply div_pos
      · linarith [hxv, hy]
      · norm_num
    -- (L): 4 x (F y) ≤ (F x + y)².
    have hL : 4 * x * (extendF f y) ≤ (extendF f x + y) ^ 2 := by
      have hsqr : x * (extendF f y) ≤ ((extendF f x + y) / 2) ^ 2 :=
        (Real.sqrt_le_iff).1 h2 |>.2
      calc 4 * x * (extendF f y) = 4 * (x * (extendF f y)) := by ring
        _ ≤ 4 * (((extendF f x + y) / 2) ^ 2) := mul_le_mul_of_nonneg_left hsqr (by norm_num)
        _ = (extendF f x + y) ^ 2 := by ring
    -- (U): (F x + y)² ≤ 2 x² + 2 (F y)².
    have hU : (extendF f x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * (extendF f y) ^ 2 := by
      have hsqr : ((extendF f x + y) / 2) ^ 2 ≤ (x ^ 2 + (extendF f y) ^ 2) / 2 := by
        rw [← Real.le_sqrt' hhalf]
        exact h1
      calc (extendF f x + y) ^ 2 = 4 * (((extendF f x + y) / 2) ^ 2) := by ring
        _ ≤ 4 * ((x ^ 2 + (extendF f y) ^ 2) / 2) := mul_le_mul_of_nonneg_left hsqr (by norm_num)
        _ = 2 * x ^ 2 + 2 * (extendF f y) ^ 2 := by ring
    exact ⟨hL, hU⟩

end Submission.Obl.P5s__shift_constant

theorem Submission.P5s.shift_constant : ∀ (f : IMO2026P5.PositiveReal → IMO2026P5.PositiveReal), IMO2026P5.IsAdmissible f → (∀ (x : IMO2026P5.PositiveReal), (f (f x)).1 = 2 * (f x).1 - x.1) → (∀ (x : IMO2026P5.PositiveReal), 0 ≤ (f x).1 - x.1) → (∀ (x y : IMO2026P5.PositiveReal), abs ((f x).1 - x.1 - ((f y).1 - y.1)) ≤ (x.1 - (f y).1) ^ 2 / (x.1 + y.1 + (f x).1 + (f y).1)) → ∃ (c : ℝ), 0 ≤ c ∧ ∀ (x : IMO2026P5.PositiveReal), (f x).1 = x.1 + c := by
  intro f hf _ _ _
  obtain ⟨c, hc, hFc⟩ :=
    Submission.Obl.P5s__shift_constant.Core.hclassify
      (Submission.Obl.P5s__shift_constant.isAdmF_of_IsAdmissible f hf)
  exact ⟨c, hc, fun x => by
    have hpos : 0 < (x : ℝ) := x.2
    have hsub : x = ⟨(x : ℝ), hpos⟩ := by
      apply Subtype.ext
      rfl
    have hfe : f x = f ⟨x, hpos⟩ := congrArg f hsub
    have h1 : (f x : ℝ) = (f ⟨x, hpos⟩ : ℝ) := by
      rw [hfe]
    calc (f x : ℝ) = (f ⟨x, hpos⟩ : ℝ) := h1
      _ = Submission.Obl.P5s__shift_constant.extendF f (x : ℝ) :=
        (Submission.Obl.P5s__shift_constant.extendF_eq f (x : ℝ) hpos).symm
      _ = (x : ℝ) + c := hFc (x : ℝ) hpos
  ⟩
