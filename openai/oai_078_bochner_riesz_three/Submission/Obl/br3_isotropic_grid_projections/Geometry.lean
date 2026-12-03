import Submission.Obl.br3_isotropic_grid_projections.Counting

set_option linter.unusedVariables false

noncomputable section

namespace Submission.Obl.br3_isotropic_grid_projections

open Finset Matrix

/-- The determinant of the three direction vectors. -/
def directionDet (v : Fin 3 → Fin 2 → ℝ) : ℝ :=
    (v 1 0 * v 2 1 - v 2 0 * v 1 1) +
    (v 2 0 * v 0 1 - v 0 0 * v 2 1) +
    (v 0 0 * v 1 1 - v 1 0 * v 0 1)

def coA (v : Fin 3 → Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![v 1 1 - v 2 1, v 2 1 - v 0 1, v 0 1 - v 1 1]

def coB (v : Fin 3 → Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![v 2 0 - v 1 0, v 0 0 - v 2 0, v 1 0 - v 0 0]

def coT (v : Fin 3 → Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![v 1 0 * v 2 1 - v 2 0 * v 1 1,
    v 2 0 * v 0 1 - v 0 0 * v 2 1,
    v 0 0 * v 1 1 - v 1 0 * v 0 1]

/-- Adjugate coordinates, without dividing by the determinant. -/
def adjCoord (v : Fin 3 → Fin 2 → ℝ) (x : Fin 3 → ℤ) (l : Fin 3) : ℝ :=
  coT v l * (x 0 : ℝ) + coA v l * (x 1 : ℝ) + coB v l * (x 2 : ℝ)

def adjGrid (v : Fin 3 → Fin 2 → ℝ) (x : Fin 3 → ℤ) (l : Fin 3) : ℤ :=
  ⌊adjCoord v x l⌋

/-- The exact intercept and its integer cell label. -/
def intercept (v : Fin 3 → Fin 2 → ℝ) (j : Fin 3) (x : Fin 3 → ℤ)
    (k : Fin 2) : ℝ := (x k.succ : ℝ) - v j k * (x 0 : ℝ)

def interceptGrid (v : Fin 3 → Fin 2 → ℝ) (j : Fin 3) (x : Fin 3 → ℤ)
    (k : Fin 2) : ℤ := ⌊intercept v j x k⌋

theorem directionDet_eq (v : Fin 3 → Fin 2 → ℝ) :
    directionDet v = Matrix.det
      (fun i j : Fin 3 => Fin.cases (1 : ℝ) (fun k => v j k) i) := by
  change directionDet v = Matrix.det !![1, 1, 1;
    v 0 0, v 1 0, v 2 0; v 0 1, v 1 1, v 2 1]
  rw [Matrix.det_fin_three]
  change directionDet v = 1 * v 1 0 * v 2 1 - 1 * v 2 0 * v 1 1 -
    1 * v 0 0 * v 2 1 + 1 * v 2 0 * v 0 1 +
    1 * v 0 0 * v 1 1 - 1 * v 1 0 * v 0 1
  unfold directionDet
  ring

theorem coA_bound (v : Fin 3 → Fin 2 → ℝ) (hv : ∀ j k, |v j k| ≤ 2)
    (l : Fin 3) : |coA v l| ≤ 4 := by
  fin_cases l <;> simp [coA] <;>
    exact (abs_sub _ _).trans (by linarith [hv 0 1, hv 1 1, hv 2 1])

theorem coB_bound (v : Fin 3 → Fin 2 → ℝ) (hv : ∀ j k, |v j k| ≤ 2)
    (l : Fin 3) : |coB v l| ≤ 4 := by
  fin_cases l <;> simp [coB] <;>
    exact (abs_sub _ _).trans (by linarith [hv 0 0, hv 1 0, hv 2 0])

theorem directionDet_bound (v : Fin 3 → Fin 2 → ℝ) (hv : ∀ j k, |v j k| ≤ 2) :
    |directionDet v| ≤ 24 := by
  have hm (j l : Fin 3) (k m : Fin 2) : |v j k * v l m| ≤ 4 := by
    rw [abs_mul]
    nlinarith [hv j k, hv l m, abs_nonneg (v j k), abs_nonneg (v l m)]
  unfold directionDet
  calc
    _ ≤ |v 1 0 * v 2 1 - v 2 0 * v 1 1| +
        |v 2 0 * v 0 1 - v 0 0 * v 2 1| +
        |v 0 0 * v 1 1 - v 1 0 * v 0 1| := abs_add_three _ _ _
    _ ≤ 24 := by
      have h0 := abs_sub (v 1 0 * v 2 1) (v 2 0 * v 1 1)
      have h1 := abs_sub (v 2 0 * v 0 1) (v 0 0 * v 2 1)
      have h2 := abs_sub (v 0 0 * v 1 1) (v 1 0 * v 0 1)
      linarith [hm 1 2 0 1, hm 2 1 0 1, hm 2 0 0 1,
        hm 0 2 0 1, hm 0 1 0 1, hm 1 0 0 1]

/-- Multiplication by the original matrix reconstructs det(U) times the point. -/
theorem reconstruct (v : Fin 3 → Fin 2 → ℝ) (x : Fin 3 → ℤ) (i : Fin 3) :
    directionDet v * (x i : ℝ) =
      ∑ l : Fin 3, (![1, v l 0, v l 1] i) * adjCoord v x l := by
  fin_cases i <;>
    simp [Fin.sum_univ_succ, directionDet, adjCoord, coA, coB, coT] <;> ring

/-- An adjugate coordinate other than j depends only on the jth intercept. -/
theorem adjCoord_intercept (v : Fin 3 → Fin 2 → ℝ) (j l : Fin 3) (hjl : j ≠ l)
    (x : Fin 3 → ℤ) :
    adjCoord v x l = coA v l * intercept v j x 0 + coB v l * intercept v j x 1 := by
  fin_cases j <;> fin_cases l <;>
    simp_all [adjCoord, coA, coB, coT, intercept] <;> ring


theorem direction_entry_bound (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) (i l : Fin 3) :
    |(![1, v l 0, v l 1] i)| ≤ 2 := by
  fin_cases i
  · norm_num
  · simpa using hv l 0
  · simpa using hv l 1

/-- One transformed cell has diameter at most 6/D in every original coordinate. -/
theorem adjGrid_fiber_diameter (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) {D : ℝ} (hD : 0 < D)
    (hdet : D ≤ |directionDet v|) {x y : Fin 3 → ℤ}
    (hxy : adjGrid v x = adjGrid v y) (i : Fin 3) :
    |(x i : ℝ) - (y i : ℝ)| ≤ 6 / D := by
  have hc (l : Fin 3) : |adjCoord v x l - adjCoord v y l| ≤ 1 :=
    (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hxy l)).le
  have hid : directionDet v * ((x i : ℝ) - (y i : ℝ)) =
      ∑ l : Fin 3, (![1, v l 0, v l 1] i) *
        (adjCoord v x l - adjCoord v y l) := by
    rw [mul_sub, reconstruct, reconstruct, ← sum_sub_distrib]
    apply sum_congr rfl
    intro l hl
    ring
  apply (le_div_iff₀ hD).mpr
  calc
    |(x i : ℝ) - (y i : ℝ)| * D ≤
        |(x i : ℝ) - (y i : ℝ)| * |directionDet v| :=
      mul_le_mul_of_nonneg_left hdet (abs_nonneg _)
    _ = |∑ l : Fin 3, (![1, v l 0, v l 1] i) *
        (adjCoord v x l - adjCoord v y l)| := by
      rw [← hid, abs_mul]
      ring
    _ ≤ ∑ l : Fin 3, |(![1, v l 0, v l 1] i) *
        (adjCoord v x l - adjCoord v y l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin 3, (2 : ℝ) := by
      apply sum_le_sum
      intro l hl
      rw [abs_mul]
      have hh := mul_le_mul (direction_entry_bound v hv i l) (hc l)
        (abs_nonneg _) (show (0 : ℝ) ≤ 2 by norm_num)
      simpa using hh
    _ = 6 := by norm_num

/-- On a fixed j-intercept cell, all the other adjugate coordinates vary by at most 8. -/
theorem adjCoord_intercept_diameter (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) (j l : Fin 3) (hjl : j ≠ l)
    {x y : Fin 3 → ℤ} (hxy : interceptGrid v j x = interceptGrid v j y) :
    |adjCoord v x l - adjCoord v y l| ≤ 8 := by
  have hc (k : Fin 2) : |intercept v j x k - intercept v j y k| ≤ 1 :=
    (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hxy k)).le
  have hid : adjCoord v x l - adjCoord v y l =
      coA v l * (intercept v j x 0 - intercept v j y 0) +
      coB v l * (intercept v j x 1 - intercept v j y 1) := by
    rw [adjCoord_intercept v j l hjl x, adjCoord_intercept v j l hjl y]
    ring
  rw [hid]
  calc
    _ ≤ |coA v l * (intercept v j x 0 - intercept v j y 0)| +
      |coB v l * (intercept v j x 1 - intercept v j y 1)| := abs_add_le _ _
    _ ≤ 4 * 1 + 4 * 1 := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (coA_bound v hv l) (hc 0) (abs_nonneg _) (by norm_num))
        (mul_le_mul (coB_bound v hv l) (hc 1) (abs_nonneg _) (by norm_num))
    _ = 8 := by norm_num

/-- Delete a coordinate of the transformed integer grid. -/
def deletedGrid (v : Fin 3 → Fin 2 → ℝ) (j : Fin 3) (x : Fin 3 → ℤ) : Fin 2 → ℤ :=
  fun k => adjGrid v x (j.succAbove k)

theorem deletedGrid_intercept_diameter (v : Fin 3 → Fin 2 → ℝ)
    (hv : ∀ j k, |v j k| ≤ 2) (j : Fin 3) {x y : Fin 3 → ℤ}
    (hxy : interceptGrid v j x = interceptGrid v j y) (k : Fin 2) :
    |(deletedGrid v j x k : ℝ) - (deletedGrid v j y k : ℝ)| ≤ 9 := by
  simpa only [deletedGrid, adjGrid, show (8 : ℝ) + 1 = 9 by norm_num] using
    floor_sub_abs_le (adjCoord_intercept_diameter v hv j (j.succAbove k)
      (j.succAbove_ne k).symm hxy)

end Submission.Obl.br3_isotropic_grid_projections
