import Submission.H4Models

noncomputable section

namespace Submission.H4Arithmetic

open LeanEval.Geometry.SchlafliClassification
open Submission.H3Models
open Submission.H4Models

def gadd (x y : GoldenCode) : GoldenCode :=
  (x.1 + y.1, x.2 + y.2)

def gneg (x : GoldenCode) : GoldenCode :=
  (-x.1, -x.2)

def gsub (x y : GoldenCode) : GoldenCode :=
  gadd x (gneg y)

def gmul (x y : GoldenCode) : GoldenCode :=
  (x.1 * y.1 + x.2 * y.2,
    x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def gscale (a : ℤ) (x : GoldenCode) : GoldenCode :=
  (a * x.1, a * x.2)

def ghalf (x : GoldenCode) : GoldenCode :=
  (x.1 / 2, x.2 / 2)

def gdot4
    (x y : Fin 4 → GoldenCode) : GoldenCode :=
  gadd (gmul (x 0) (y 0))
    (gadd (gmul (x 1) (y 1))
      (gadd (gmul (x 2) (y 2)) (gmul (x 3) (y 3))))

@[simp]
theorem evalGolden_gadd (x y : GoldenCode) :
    evalGolden (gadd x y) = evalGolden x + evalGolden y := by
  simp [gadd, evalGolden]
  ring

@[simp]
theorem evalGolden_add (x y : GoldenCode) :
    evalGolden (x + y) = evalGolden x + evalGolden y := by
  simp [evalGolden]
  ring

@[simp]
theorem evalGolden_zero :
    evalGolden (0 : GoldenCode) = 0 := by
  simp [evalGolden]

@[simp]
theorem evalGolden_finset_sum {ι : Type*}
    (s : Finset ι) (f : ι → GoldenCode) :
    evalGolden (∑ x ∈ s, f x) =
      ∑ x ∈ s, evalGolden (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      simp [ha, ih]

@[simp]
theorem evalGolden_gneg (x : GoldenCode) :
    evalGolden (gneg x) = -evalGolden x := by
  simp [gneg, evalGolden]
  ring

@[simp]
theorem evalGolden_gsub (x y : GoldenCode) :
    evalGolden (gsub x y) = evalGolden x - evalGolden y := by
  simp [gsub, sub_eq_add_neg]

@[simp]
theorem evalGolden_gmul (x y : GoldenCode) :
    evalGolden (gmul x y) = evalGolden x * evalGolden y := by
  simp [gmul, evalGolden]
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  ring

@[simp]
theorem evalGolden_gscale (a : ℤ) (x : GoldenCode) :
    evalGolden (gscale a x) = (a : ℝ) * evalGolden x := by
  simp [gscale, evalGolden]
  ring

theorem inner_evalGoldenVector4
    (x y : Fin 4 → GoldenCode) :
    inner ℝ (evalGoldenVector4 x) (evalGoldenVector4 y) =
      evalGolden (gdot4 x y) := by
  simp [gdot4, PiLp.inner_apply]
  rw [Fin.sum_univ_four]
  ring

/-- An integer-only sign certificate for an element of `ℤ[φ]`.
The two mixed-sign cases use its algebraic norm. -/
def GoldenNonpositive (z : GoldenCode) : Prop :=
  if 0 ≤ z.2 then
    if 0 ≤ z.1 then z.1 = 0 ∧ z.2 = 0
    else 0 ≤ z.1 * z.1 + z.1 * z.2 - z.2 * z.2
  else if z.1 ≤ 0 then True
  else z.1 * z.1 + z.1 * z.2 - z.2 * z.2 ≤ 0

theorem evalGolden_nonpositive {z : GoldenCode}
    (hz : GoldenNonpositive z) :
    evalGolden z ≤ 0 := by
  rcases z with ⟨a, b⟩
  simp only [GoldenNonpositive] at hz
  split_ifs at hz with hb ha
  · rcases hz with ⟨rfl, rfl⟩
    simp [evalGolden]
  · have haNeg : a < 0 := lt_of_not_ge ha
    by_cases hbZero : b = 0
    · subst b
      simp [evalGolden]
      exact_mod_cast haNeg.le
    · have hbPos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbZero)
      have haNegR : (a : ℝ) < 0 := by exact_mod_cast haNeg
      have hbPosR : (0 : ℝ) < b := by exact_mod_cast hbPos
      have hconj :
          (a : ℝ) + (b : ℝ) * (1 - Real.goldenRatio) < 0 := by
        have hone :
            (1 : ℝ) - Real.goldenRatio < 0 := by
          linarith [Real.one_lt_goldenRatio]
        have hmul :
            (b : ℝ) * (1 - Real.goldenRatio) < 0 :=
          mul_neg_of_pos_of_neg hbPosR hone
        linarith
      have hnorm :
          (0 : ℝ) ≤
            (a : ℝ) * a + (a : ℝ) * b - (b : ℝ) * b := by
        exact_mod_cast hz
      have hfactor :
          ((a : ℝ) + b * Real.goldenRatio) *
              ((a : ℝ) + b * (1 - Real.goldenRatio)) =
            (a : ℝ) * a + a * b - b * b := by
        nlinarith [Real.goldenRatio_sq]
      change (a : ℝ) + b * Real.goldenRatio ≤ 0
      by_contra h
      have hpos :
          0 < (a : ℝ) + b * Real.goldenRatio :=
        lt_of_not_ge h
      have hproduct :=
        mul_neg_of_pos_of_neg hpos hconj
      rw [hfactor] at hproduct
      linarith
  · rename_i ha
    have hbNeg : b < 0 := lt_of_not_ge hb
    have hbNegR : (b : ℝ) < 0 := by exact_mod_cast hbNeg
    have haNonposR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
    have hmul :
        (b : ℝ) * Real.goldenRatio < 0 :=
      mul_neg_of_neg_of_pos hbNegR Real.goldenRatio_pos
    change (a : ℝ) + b * Real.goldenRatio ≤ 0
    linarith
  · rename_i ha
    have hbNeg : b < 0 := lt_of_not_ge hb
    have haPos : 0 < a := lt_of_not_ge ha
    have hbNegR : (b : ℝ) < 0 := by exact_mod_cast hbNeg
    have haPosR : (0 : ℝ) < a := by exact_mod_cast haPos
    have hconj :
        0 < (a : ℝ) + (b : ℝ) * (1 - Real.goldenRatio) := by
      have hone :
          (1 : ℝ) - Real.goldenRatio < 0 := by
        linarith [Real.one_lt_goldenRatio]
      have hmul :
          0 < (b : ℝ) * (1 - Real.goldenRatio) :=
        mul_pos_of_neg_of_neg hbNegR hone
      linarith
    have hnorm :
        (a : ℝ) * a + (a : ℝ) * b - (b : ℝ) * b ≤ 0 := by
      exact_mod_cast hz
    have hfactor :
        ((a : ℝ) + b * Real.goldenRatio) *
            ((a : ℝ) + b * (1 - Real.goldenRatio)) =
          (a : ℝ) * a + a * b - b * b := by
      nlinarith [Real.goldenRatio_sq]
    change (a : ℝ) + b * Real.goldenRatio ≤ 0
    by_contra h
    have hpos :
        0 < (a : ℝ) + b * Real.goldenRatio :=
      lt_of_not_ge h
    have hproduct :=
      mul_pos hpos hconj
    rw [hfactor] at hproduct
    linarith

end Submission.H4Arithmetic
