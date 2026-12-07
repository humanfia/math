import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.P5s.shift_bound`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.P5s__shift_bound`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/P5s__shift_bound/`
belong to this obligation.

Proof: for `x, y > 0`, write `X = x.1`, `Y = y.1`, `FX = (f x).1`, `FY = (f y).1` (all positive).
The two admissibility inequalities are, after squaring (both sides are nonnegative and the
squeezed terms are positive):
- (U) `(FX + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * FY ^ 2`  (from `(FX + Y) / 2 ≤ sqrt ((X ^ 2 + FY ^ 2) / 2)`),
- (L) `4 * X * FY ≤ (FX + Y) ^ 2`              (from `sqrt (X * FY) ≤ (FX + Y) / 2`).
The average of the two bounds is `(X + FY) ^ 2`, hence
`| (FX + Y) ^ 2 - (X + FY) ^ 2 | ≤ (2 * X ^ 2 + 2 * FY ^ 2 - 4 * X * FY) / 2 = (X - FY) ^ 2`.
The left side factors as a difference of squares:
`(FX + Y) ^ 2 - (X + FY) ^ 2 = ((FX - X) - (FY - Y)) * (X + Y + FX + FY)`,
so `| (FX - X) - (FY - Y) | * (X + Y + FX + FY) ≤ (X - FY) ^ 2`, and the denominator is
positive (sum of four positive reals), giving the bound. ∎
-/

theorem Submission.P5s.shift_bound : ∀ (f : IMO2026P5.PositiveReal → IMO2026P5.PositiveReal), IMO2026P5.IsAdmissible f → ∀ (x y : IMO2026P5.PositiveReal), abs ((f x).1 - x.1 - ((f y).1 - y.1)) ≤ (x.1 - (f y).1) ^ 2 / (x.1 + y.1 + (f x).1 + (f y).1) := by
  intro f hadm x y
  set X := (x : ℝ) with hX
  set Y := (y : ℝ) with hY
  set FX := (f x : ℝ) with hFX
  set FY := (f y : ℝ) with hFY
  have hXpos : 0 < X := by simpa [hX] using x.2
  have hYpos : 0 < Y := by simpa [hY] using y.2
  have hFXpos : 0 < FX := by simpa [hFX] using (f x).2
  have hFYpos : 0 < FY := by simpa [hFY] using (f y).2
  have hSpos : 0 < X + Y + FX + FY := by positivity
  -- (U): from (FX + Y) / 2 ≤ sqrt ((X ^ 2 + FY ^ 2) / 2).
  have hU : (FX + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * FY ^ 2 := by
    have h1 : (FX + Y) / 2 ≤ Real.sqrt ((X ^ 2 + FY ^ 2) / 2) := by
      simpa [hX, hY, hFX, hFY] using (hadm x y).1
    have h1pos : 0 < (FX + Y) / 2 := by positivity
    have h2 : ((FX + Y) / 2) ^ 2 ≤ (X ^ 2 + FY ^ 2) / 2 := by
      rw [← Real.le_sqrt' h1pos]
      exact h1
    calc (FX + Y) ^ 2 = 4 * (((FX + Y) / 2) ^ 2) := by ring
      _ ≤ 4 * ((X ^ 2 + FY ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 * X ^ 2 + 2 * FY ^ 2 := by ring
  -- (L): from sqrt (X * FY) ≤ (FX + Y) / 2.
  have hL : 4 * X * FY ≤ (FX + Y) ^ 2 := by
    have h1 : Real.sqrt (X * FY) ≤ (FX + Y) / 2 := by
      simpa [hX, hY, hFX, hFY] using (hadm x y).2
    have h2 : X * FY ≤ ((FX + Y) / 2) ^ 2 := (Real.sqrt_le_iff).1 h1 |>.2
    calc 4 * X * FY = 4 * (X * FY) := by ring
      _ ≤ 4 * (((FX + Y) / 2) ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (FX + Y) ^ 2 := by ring
  -- (FX + Y) ^ 2 is squeezed between 4 * X * FY and 2 * X ^ 2 + 2 * FY ^ 2, whose
  -- average is (X + FY) ^ 2; hence | (FX + Y) ^ 2 - (X + FY) ^ 2 | ≤ (X - FY) ^ 2.
  have hmid1 : (FX + Y) ^ 2 - (X + FY) ^ 2 ≤ (X - FY) ^ 2 := by
    calc (FX + Y) ^ 2 - (X + FY) ^ 2
        ≤ (2 * X ^ 2 + 2 * FY ^ 2) - (X + FY) ^ 2 := sub_le_sub_right hU _
      _ = (X - FY) ^ 2 := by ring
  have hmid2 : -(X - FY) ^ 2 ≤ (FX + Y) ^ 2 - (X + FY) ^ 2 := by
    rw [show (X - FY) ^ 2 = (X + FY) ^ 2 - 4 * X * FY by ring, neg_sub]
    rwa [sub_le_sub_iff_right ((X + FY) ^ 2)]
  have habs : abs ((FX + Y) ^ 2 - (X + FY) ^ 2) ≤ (X - FY) ^ 2 :=
    abs_le.mpr ⟨hmid2, hmid1⟩
  -- Factor the difference of squares:
  -- (FX + Y) ^ 2 - (X + FY) ^ 2 = ((FX - X) - (FY - Y)) * (X + Y + FX + FY).
  have hfac : (FX + Y) ^ 2 - (X + FY) ^ 2 = ((FX - X) - (FY - Y)) * (X + Y + FX + FY) := by ring
  have hprod : abs (((FX - X) - (FY - Y)) * (X + Y + FX + FY)) =
      abs ((FX - X) - (FY - Y)) * (X + Y + FX + FY) := by
    rw [abs_mul, abs_of_pos hSpos]
  have hfinal : abs ((FX - X) - (FY - Y)) * (X + Y + FX + FY) ≤ (X - FY) ^ 2 := by
    rw [← hprod, ← hfac]
    exact habs
  -- Divide by the positive denominator X + Y + FX + FY.
  rw [le_div_iff₀ hSpos]
  exact hfinal
