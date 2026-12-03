import Mathlib
import Submission.Lib.K4FinitePlankAtlases.PlankFrame
import Submission.Lib.K4FinitePlankAtlases.ContinuousCover

/-! Projection of a plank after padding scalar traces by a static coordinate. -/

namespace Submission.Obl.k4_scalar_initial_true_horizon

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def paddedPoint (b s : ℝ) : Plane := WithLp.toLp 2 ![b, s]

/-- The scalar projected half-width, expressed using the vertical coordinates
of the two axes. This formula also works for vertical or horizontal axes. -/
def projectedWidth (e₁ e₂ : Plane) (a b : ℝ) : ℝ :=
  a * |e₂ 1| + b * |e₁ 1|

private theorem inner_coordinates (x z : Plane) :
    inner ℝ x z = x 0 * z 0 + x 1 * z 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem axes_det_abs (e₁ e₂ : Plane) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : inner ℝ e₁ e₂ = 0) : |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| = 1 := by
  simpa [Submission.Lib.K4FinitePlankAtlases.plankFrame, Matrix.det_fin_two, mul_comm] using
    Submission.Lib.K4FinitePlankAtlases.plankFrame_abs_det
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) h₁ h₂ ho

theorem axes_vertical_sum_ge_one (e₁ e₂ : Plane) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : inner ℝ e₁ e₂ = 0) : 1 ≤ |e₂ 1| + |e₁ 1| := by
  have hx₁ : |e₁ 0| ≤ 1 := by simpa [h₁] using PiLp.norm_apply_le e₁ 0
  have hx₂ : |e₂ 0| ≤ 1 := by simpa [h₂] using PiLp.norm_apply_le e₂ 0
  calc
    1 = |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| := (axes_det_abs e₁ e₂ h₁ h₂ ho).symm
    _ ≤ |e₁ 0| * |e₂ 1| + |e₁ 1| * |e₂ 0| := by
      simpa only [abs_mul] using abs_sub (e₁ 0 * e₂ 1) (e₁ 1 * e₂ 0)
    _ ≤ 1 * |e₂ 1| + |e₁ 1| * 1 := by gcongr
    _ = _ := by ring

theorem projectedWidth_bounds (e₁ e₂ : Plane) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (ho : inner ℝ e₁ e₂ = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ projectedWidth e₁ e₂ a b ∧ projectedWidth e₁ e₂ a b ≤ a + b := by
  have hb : 0 ≤ b := ha.trans hab
  have hx₁ : |e₁ 1| ≤ 1 := by simpa [h₁] using PiLp.norm_apply_le e₁ 1
  have hx₂ : |e₂ 1| ≤ 1 := by simpa [h₂] using PiLp.norm_apply_le e₂ 1
  constructor
  · calc
      a = a * 1 := (mul_one _).symm
      _ ≤ a * (|e₂ 1| + |e₁ 1|) :=
        mul_le_mul_of_nonneg_left (axes_vertical_sum_ge_one e₁ e₂ h₁ h₂ ho) ha
      _ ≤ projectedWidth e₁ e₂ a b := by dsimp [projectedWidth]; nlinarith [abs_nonneg (e₁ 1)]
  · dsimp [projectedWidth]
    calc
      _ ≤ a * 1 + b * 1 := by gcongr
      _ = a + b := by ring

theorem scalar_projection_of_plank (e₁ e₂ z : Plane)
    (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (ho : inner ℝ e₁ e₂ = 0)
    {a b : ℝ} (hza : |inner ℝ z e₁| ≤ a) (hzb : |inner ℝ z e₂| ≤ b) :
    |z 0| ≤ projectedWidth e₁ e₂ a b := by
  have hid : z 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) =
      inner ℝ z e₁ * e₂ 1 - inner ℝ z e₂ * e₁ 1 := by
    simp only [inner_coordinates]
    ring
  calc
    |z 0| = |z 0 * (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0)| := by
      rw [abs_mul, axes_det_abs e₁ e₂ h₁ h₂ ho, mul_one]
    _ ≤ |inner ℝ z e₁| * |e₂ 1| + |inner ℝ z e₂| * |e₁ 1| := by
      rw [hid]
      simpa only [abs_mul] using abs_sub (inner ℝ z e₁ * e₂ 1) (inner ℝ z e₂ * e₁ 1)
    _ ≤ projectedWidth e₁ e₂ a b := by dsimp [projectedWidth]; gcongr

/-- One of the two strip inequalities supplies a vertical chord whose length
multiplied by the scalar projected width is at most four times the plank area. -/
theorem vertical_chord_alternative {a b A B : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : 1 ≤ A + B) :
    (0 < B ∧ (2 * a / B) * (a * A + b * B) ≤ 4 * a * b) ∨
      (0 < A ∧ (2 * b / A) * (a * A + b * B) ≤ 4 * a * b) := by
  have hb : 0 < b := ha.trans_le hab
  by_cases hh : a * A ≤ b * B
  · have hBp : 0 < B := by
      by_contra h
      have hz : B = 0 := le_antisymm (le_of_not_gt h) hB
      rw [hz, mul_zero] at hh
      have : A ≤ 0 := by nlinarith
      linarith
    left
    refine ⟨hBp, ?_⟩
    calc
      _ ≤ (2 * a / B) * (2 * b * B) := by gcongr; linarith
      _ = 4 * a * b := by field_simp; ring
  · have hAp : 0 < A := by
      by_contra h
      have hz : A = 0 := le_antisymm (le_of_not_gt h) hA
      have : b * B < a * A := lt_of_not_ge hh
      rw [hz, mul_zero] at this
      exact (not_lt_of_ge (mul_nonneg hb.le hB)) this
    right
    refine ⟨hAp, ?_⟩
    calc
      _ ≤ (2 * b / A) * (2 * a * A) := by gcongr; linarith
      _ = 4 * a * b := by field_simp; ring

/-- A vertical strip cut has its expected length for either sign of the
vertical axis coefficient. -/
theorem volume_vertical_strip (x c : ℝ) (e : Plane) {r : ℝ} (hr : 0 ≤ r)
    (he : e 1 ≠ 0) :
    volume {s : ℝ | |x * e 0 + (s - c) * e 1| ≤ r} ≤
      ENNReal.ofReal (2 * r / |e 1|) := by
  let z : ℝ := c - x * e 0 / e 1
  have hid (s : ℝ) : x * e 0 + (s - c) * e 1 = (s - z) * e 1 := by
    dsimp [z]
    field_simp
    ring
  have hsub : {s : ℝ | |x * e 0 + (s - c) * e 1| ≤ r} ⊆
      Icc (z - r / |e 1|) (z + r / |e 1|) := by
    intro s hs
    change |x * e 0 + (s - c) * e 1| ≤ r at hs
    rw [hid, abs_mul] at hs
    have hs' : |s - z| ≤ r / |e 1| :=
      (le_div_iff₀ (abs_pos.mpr he)).mpr hs
    exact ⟨by linarith [(abs_le.mp hs').1], by linarith [(abs_le.mp hs').2]⟩
  calc
    _ ≤ volume (Icc (z - r / |e 1|) (z + r / |e 1|)) := measure_mono hsub
    _ = ENNReal.ofReal (2 * r / |e 1|) := by rw [Real.volume_Icc]; congr 1; ring

end Submission.Obl.k4_scalar_initial_true_horizon
