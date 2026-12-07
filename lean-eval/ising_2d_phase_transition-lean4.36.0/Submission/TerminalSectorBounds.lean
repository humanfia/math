import Submission.TerminalMatrix

open scoped BigOperators

namespace Submission.TerminalSectorBounds

open Submission.TerminalMatrix

def sectorCharacter (i : Fin 4) (a b : Fin 2) : ℝ :=
  (if twistHorizontal i = true ∧ a = 1 then -1 else 1) *
    (if twistVertical i = true ∧ b = 1 then -1 else 1)

@[simp]
theorem sectorCharacter_abs (i : Fin 4) (a b : Fin 2) :
    |sectorCharacter i a b| = 1 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [sectorCharacter, twistHorizontal, twistVertical]

noncomputable def sectorTransform
    (y : Fin 2 → Fin 2 → ℝ) (i : Fin 4) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, sectorCharacter i a b * y a b

theorem sectorTransform_inverse
    (y : Fin 2 → Fin 2 → ℝ) (a b : Fin 2) :
    y a b =
      (∑ i : Fin 4, sectorCharacter i a b * sectorTransform y i) / 4 := by
  fin_cases a <;> fin_cases b <;>
    simp [sectorTransform, sectorCharacter, twistHorizontal,
      twistVertical, Fin.sum_univ_succ] <;> ring

noncomputable def maxTransformAbs
    (y : Fin 2 → Fin 2 → ℝ) : ℝ :=
  max |sectorTransform y 0|
    (max |sectorTransform y 1|
      (max |sectorTransform y 2| |sectorTransform y 3|))

theorem abs_sectorTransform_le_max
    (y : Fin 2 → Fin 2 → ℝ) (i : Fin 4) :
    |sectorTransform y i| ≤ maxTransformAbs y := by
  fin_cases i <;> simp [maxTransformAbs]

theorem maxTransformAbs_nonneg
    (y : Fin 2 → Fin 2 → ℝ) :
    0 ≤ maxTransformAbs y := by
  exact le_trans (abs_nonneg (sectorTransform y 0))
    (by simp [maxTransformAbs])

theorem abs_sector_le_maxTransformAbs
    (y : Fin 2 → Fin 2 → ℝ) (a b : Fin 2) :
    |y a b| ≤ maxTransformAbs y := by
  rw [sectorTransform_inverse y a b, abs_div]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  have hsum :
      |∑ i : Fin 4, sectorCharacter i a b * sectorTransform y i| ≤
        ∑ i : Fin 4,
          |sectorCharacter i a b * sectorTransform y i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm (i : Fin 4) :
      |sectorCharacter i a b * sectorTransform y i| ≤
        maxTransformAbs y := by
    rw [abs_mul, sectorCharacter_abs, one_mul]
    exact abs_sectorTransform_le_max y i
  have hfour :
      (∑ i : Fin 4,
          |sectorCharacter i a b * sectorTransform y i|) ≤
        4 * maxTransformAbs y := by
    calc
      _ ≤ ∑ _i : Fin 4, maxTransformAbs y :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = 4 * maxTransformAbs y := by simp
  have : |∑ i : Fin 4,
      sectorCharacter i a b * sectorTransform y i| ≤
        4 * maxTransformAbs y :=
    hsum.trans hfour
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  simpa [mul_comm] using this

theorem sum_abs_sector_le_four_mul_max
    (y : Fin 2 → Fin 2 → ℝ) :
    (∑ a : Fin 2, ∑ b : Fin 2, |y a b|) ≤
      4 * maxTransformAbs y := by
  calc
    _ ≤ ∑ _a : Fin 2, ∑ _b : Fin 2, maxTransformAbs y :=
      Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => abs_sector_le_maxTransformAbs y a b
    _ = 4 * maxTransformAbs y := by
      simp
      ring

theorem abs_sectorTransform_le_sum_abs
    (y : Fin 2 → Fin 2 → ℝ) (i : Fin 4) :
    |sectorTransform y i| ≤
      ∑ a : Fin 2, ∑ b : Fin 2, |y a b| := by
  rw [sectorTransform]
  calc
    |∑ a : Fin 2, ∑ b : Fin 2, sectorCharacter i a b * y a b| ≤
        ∑ a : Fin 2, |∑ b : Fin 2, sectorCharacter i a b * y a b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 2, ∑ b : Fin 2,
        |sectorCharacter i a b * y a b| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : Fin 2, ∑ b : Fin 2, |y a b| := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [abs_mul, sectorCharacter_abs, one_mul]

theorem maxTransformAbs_le_sum_abs
    (y : Fin 2 → Fin 2 → ℝ) :
    maxTransformAbs y ≤
      ∑ a : Fin 2, ∑ b : Fin 2, |y a b| := by
  rw [maxTransformAbs, max_le_iff, max_le_iff, max_le_iff]
  exact ⟨abs_sectorTransform_le_sum_abs y 0,
    abs_sectorTransform_le_sum_abs y 1,
    abs_sectorTransform_le_sum_abs y 2,
    abs_sectorTransform_le_sum_abs y 3⟩

end Submission.TerminalSectorBounds
