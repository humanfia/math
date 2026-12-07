import Mathlib
import Submission.Lib.K4ProjectedGroups.SheetElimination

/-!
# The two root branches of a hidden quadratic along a line

For `F = A + B W + C W²` with `C ≠ 0`, the roots are `W± = (-B ± √Δ)/(2C)`, `Δ = B² - 4 C A`,
on `Δ ≥ 0`. They are continuous functions of the line parameter, the hidden derivative is
`B + 2 C W± = ±√Δ`, and a root with positive (negative) hidden derivative is `W+` (`W-`).
A second sheet polynomial `G = α + β W + γ W²` evaluated on a branch is `U ± V √Δ` with
`U = α - β B/(2C) + γ (B² + Δ)/(4C²)` and `V = β/(2C) - γ B/(2C²)`. This is how the native
signal on a hidden sheet becomes `M ± N √Δ` (paper Section 8.2 support count).

Adapted from: here:o200 (session x0701, Submission/Obl/k4_finite_projected_horizontal_candidates/SheetBranches.lean).
-/

namespace Submission.Lib.K4ProjectedGroups

open Polynomial

noncomputable section

namespace SheetPoly

/-- The discriminant `B² - 4 C A` along the line. -/
def disc (F : SheetPoly) : Polynomial ℝ := F.B ^ 2 - Polynomial.C (4 * F.C) * F.A

/-- The root branch with positive hidden derivative. -/
def Wp (F : SheetPoly) (l : ℝ) : ℝ := (-F.B.eval l + Real.sqrt ((disc F).eval l)) / (2 * F.C)

/-- The root branch with negative hidden derivative. -/
def Wm (F : SheetPoly) (l : ℝ) : ℝ := (-F.B.eval l - Real.sqrt ((disc F).eval l)) / (2 * F.C)

theorem disc_eval (F : SheetPoly) (l : ℝ) :
    (disc F).eval l = F.B.eval l ^ 2 - 4 * F.C * F.A.eval l := by
  simp [disc, eval_sub, eval_pow, eval_mul, eval_C]

theorem continuous_Wp (F : SheetPoly) : Continuous (Wp F) := by
  unfold Wp
  have h1 : Continuous fun l => F.B.eval l := F.B.continuous
  have h2 : Continuous fun l => (disc F).eval l := (disc F).continuous
  fun_prop

theorem continuous_Wm (F : SheetPoly) : Continuous (Wm F) := by
  unfold Wm
  have h1 : Continuous fun l => F.B.eval l := F.B.continuous
  have h2 : Continuous fun l => (disc F).eval l := (disc F).continuous
  fun_prop

theorem deriv_Wp (F : SheetPoly) (hC : F.C ≠ 0) (l : ℝ) :
    F.B.eval l + 2 * F.C * Wp F l = Real.sqrt ((disc F).eval l) := by
  unfold Wp; field_simp; ring

theorem deriv_Wm (F : SheetPoly) (hC : F.C ≠ 0) (l : ℝ) :
    F.B.eval l + 2 * F.C * Wm F l = -Real.sqrt ((disc F).eval l) := by
  unfold Wm; field_simp; ring

/-- The value of `F` at `W` in terms of its hidden derivative: `4 C F = (B + 2CW)² - Δ`. -/
theorem four_C_val (F : SheetPoly) (l W : ℝ) :
    4 * F.C * F.val l W = (F.B.eval l + 2 * F.C * W) ^ 2 - (disc F).eval l := by
  rw [disc_eval]; unfold val; ring

theorem val_Wp (F : SheetPoly) (hC : F.C ≠ 0) {l : ℝ} (hΔ : 0 ≤ (disc F).eval l) :
    F.val l (Wp F l) = 0 := by
  have h := four_C_val F l (Wp F l)
  rw [deriv_Wp F hC, Real.sq_sqrt hΔ, sub_self] at h
  have h4 : 4 * F.C ≠ 0 := mul_ne_zero four_ne_zero hC
  exact (mul_eq_zero.mp h).resolve_left h4

theorem val_Wm (F : SheetPoly) (hC : F.C ≠ 0) {l : ℝ} (hΔ : 0 ≤ (disc F).eval l) :
    F.val l (Wm F l) = 0 := by
  have h := four_C_val F l (Wm F l)
  rw [deriv_Wm F hC, neg_sq, Real.sq_sqrt hΔ, sub_self] at h
  have h4 : 4 * F.C ≠ 0 := mul_ne_zero four_ne_zero hC
  exact (mul_eq_zero.mp h).resolve_left h4

/-- A root with positive hidden derivative is the branch `Wp`. -/
theorem eq_Wp_of_root (F : SheetPoly) (hC : F.C ≠ 0) {l W : ℝ} (hW : F.val l W = 0)
    (hpos : 0 < F.B.eval l + 2 * F.C * W) : W = Wp F l ∧ 0 < (disc F).eval l := by
  have h := four_C_val F l W
  rw [hW, mul_zero] at h
  have hΔ : (disc F).eval l = (F.B.eval l + 2 * F.C * W) ^ 2 := by linarith
  have hΔpos : 0 < (disc F).eval l := by rw [hΔ]; exact pow_pos hpos 2
  refine ⟨?_, hΔpos⟩
  have hs : Real.sqrt ((disc F).eval l) = F.B.eval l + 2 * F.C * W := by
    rw [hΔ, Real.sqrt_sq hpos.le]
  have := deriv_Wp F hC l
  rw [hs] at this
  have h2C : 2 * F.C ≠ 0 := mul_ne_zero two_ne_zero hC
  have : 2 * F.C * W = 2 * F.C * Wp F l := by linarith
  exact mul_left_cancel₀ h2C this

/-- A root with negative hidden derivative is the branch `Wm`. -/
theorem eq_Wm_of_root (F : SheetPoly) (hC : F.C ≠ 0) {l W : ℝ} (hW : F.val l W = 0)
    (hneg : F.B.eval l + 2 * F.C * W < 0) : W = Wm F l ∧ 0 < (disc F).eval l := by
  have h := four_C_val F l W
  rw [hW, mul_zero] at h
  have hΔ : (disc F).eval l = (F.B.eval l + 2 * F.C * W) ^ 2 := by linarith
  have hΔpos : 0 < (disc F).eval l := by rw [hΔ]; nlinarith [hneg]
  refine ⟨?_, hΔpos⟩
  have hs : Real.sqrt ((disc F).eval l) = -(F.B.eval l + 2 * F.C * W) := by
    rw [hΔ, ← neg_sq, Real.sqrt_sq (by linarith)]
  have := deriv_Wm F hC l
  rw [hs] at this
  have h2C : 2 * F.C ≠ 0 := mul_ne_zero two_ne_zero hC
  have : 2 * F.C * W = 2 * F.C * Wm F l := by linarith
  exact mul_left_cancel₀ h2C this

/-- The `√Δ`-free part of a second sheet polynomial on the branches of `F`. -/
def branchU (F G : SheetPoly) (l : ℝ) : ℝ :=
  G.A.eval l - G.B.eval l * F.B.eval l / (2 * F.C) +
    G.C * (F.B.eval l ^ 2 + (disc F).eval l) / (4 * F.C ^ 2)

/-- The `√Δ`-coefficient of a second sheet polynomial on the branches of `F`. -/
def branchV (F G : SheetPoly) (l : ℝ) : ℝ :=
  G.B.eval l / (2 * F.C) - G.C * F.B.eval l / (2 * F.C ^ 2)

theorem val_on_Wp (F G : SheetPoly) (hC : F.C ≠ 0) {l : ℝ} (hΔ : 0 ≤ (disc F).eval l) :
    G.val l (Wp F l) = branchU F G l + branchV F G l * Real.sqrt ((disc F).eval l) := by
  have hs := Real.sq_sqrt hΔ
  unfold val Wp branchU branchV
  field_simp
  linear_combination (4 * G.C) * hs

theorem val_on_Wm (F G : SheetPoly) (hC : F.C ≠ 0) {l : ℝ} (hΔ : 0 ≤ (disc F).eval l) :
    G.val l (Wm F l) = branchU F G l - branchV F G l * Real.sqrt ((disc F).eval l) := by
  have hs := Real.sq_sqrt hΔ
  unfold val Wm branchU branchV
  field_simp
  linear_combination (4 * G.C) * hs

end SheetPoly

end

end Submission.Lib.K4ProjectedGroups
