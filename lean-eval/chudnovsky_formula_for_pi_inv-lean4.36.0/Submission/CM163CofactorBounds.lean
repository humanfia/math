import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Submission.CM163CofactorCheck

set_option warningAsError false

namespace CM163EliminationCertificate

open CM163EliminationSparseData CM163SparsePolynomial

def sparseRadiusBound (r : ℝ) (p : SparseIntPolynomial) : ℝ :=
  (p.map fun t => |(t.2 : ℝ)| * r ^ t.1).sum

theorem abs_sparseEval_le_radius {x r : ℝ} (p : SparseIntPolynomial)
    (hx : |x| ≤ r) :
    |sparseEval x p| ≤ sparseRadiusBound r p := by
  induction p with
  | nil => simp [sparseEval, sparseRadiusBound]
  | cons t p ih =>
      rcases t with ⟨n, c⟩
      have hp : |x| ^ n ≤ r ^ n :=
        pow_le_pow_left₀ (abs_nonneg x) hx n
      have hm : |(c : ℝ)| * |x| ^ n ≤ |(c : ℝ)| * r ^ n :=
        mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      calc
        |sparseEval x ((n, c) :: p)| =
            |(c : ℝ) * x ^ n + sparseEval x p| := rfl
        _ ≤ |(c : ℝ) * x ^ n| + |sparseEval x p| := abs_add_le _ _
        _ ≤ |(c : ℝ)| * r ^ n + sparseRadiusBound r p := by
          rw [abs_mul, abs_pow]
          exact add_le_add hm ih
        _ = sparseRadiusBound r ((n, c) :: p) := by
          simp [sparseRadiusBound]

theorem sparseEval_cons_ne_zero_of_radius {x r : ℝ} {c : Int}
    {p : SparseIntPolynomial} (hx : |x| ≤ r)
    (hdom : sparseRadiusBound r p < |(c : ℝ)|) :
    sparseEval x ((0, c) :: p) ≠ 0 := by
  intro hzero
  have heq : sparseEval x p = -(c : ℝ) := by
    norm_num [sparseEval] at hzero
    linarith
  have hle := abs_sparseEval_le_radius p hx
  rw [heq, abs_neg] at hle
  linarith

theorem factor0_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor0 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000)
    hx
  norm_num [cofactorFactor0, sparseRadiusBound]

theorem factor1_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor1 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor1, sparseRadiusBound]

theorem factor3_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor3 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor3, sparseRadiusBound]

theorem factor4_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor4 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor4, sparseRadiusBound]

theorem factor6_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor6 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor6, sparseRadiusBound]

theorem factor7_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor7 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor7, sparseRadiusBound]

theorem factor8_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor8 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor8, sparseRadiusBound]

theorem factor9_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor9 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor9, sparseRadiusBound]

theorem factor10_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor10 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor10, sparseRadiusBound]

theorem factor11_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor11 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor11, sparseRadiusBound]

theorem factor12_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor12 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor12, sparseRadiusBound]

theorem factor13_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor13 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor13, sparseRadiusBound]

theorem factor14_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor14 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor14, sparseRadiusBound]

theorem factor15_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor15 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor15, sparseRadiusBound]

theorem factor16_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor16 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor16, sparseRadiusBound]

theorem factor17_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor17 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor17, sparseRadiusBound]

theorem factor18_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor18 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor18, sparseRadiusBound]

theorem factor19_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor19 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor19, sparseRadiusBound]

theorem factor20_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor20 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor20, sparseRadiusBound]

theorem factor21_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor21 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor21, sparseRadiusBound]

theorem factor22_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor22 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor22, sparseRadiusBound]

theorem factor23_ne_zero {x : ℝ} (hx : |x| ≤ (71 : ℝ) / 1000) :
    sparseEval x cofactorFactor23 ≠ 0 := by
  apply sparseEval_cons_ne_zero_of_radius (r := (71 : ℝ) / 1000) hx
  norm_num [cofactorFactor23, sparseRadiusBound]

end CM163EliminationCertificate
