import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Tangency
import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Bounds

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
open Matrix MvPolynomial
noncomputable section

/-- A quadratic's secant uses the AVERAGE of its actual endpoint
hidden derivatives; no root choice or inverse-function oracle appears. -/
theorem quadratic_secant (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x y : Fin 4 → ℝ) :
    eval y P-eval x P =
      ∑ i, (tangentCoefficient P y i+tangentCoefficient P x i)*(y i-x i) := by
  let A := homogeneousMatrix P
  have hsym := (Matrix.isSymm_toBilin'_iff_isSymm.mpr (homogeneousMatrix_symm P)).eq
  have hvec : homogeneousDirection (fun i => y i-x i) = affinePoint y-affinePoint x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · change (0:ℝ) = 1-1
      ring
    · simp [homogeneousDirection]
  calc
    _ = A.toBilin' (affinePoint y) (affinePoint y)-
        A.toBilin' (affinePoint x) (affinePoint x) := by
      rw [homogeneousMatrix_eval P hP,homogeneousMatrix_eval P hP]
    _ = A.toBilin' (affinePoint y) (affinePoint y-affinePoint x)+
        A.toBilin' (affinePoint x) (affinePoint y-affinePoint x) := by
      simp only [map_sub]
      rw [hsym (affinePoint x) (affinePoint y)]
      ring
    _ = _ := by
      rw [← hvec,tangent_evaluation P hP,tangent_evaluation P hP,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- Points in the same derivative-sign branch and scalar group are close
in the hidden coordinate whenever their actual visible base points are
close. Every error is charged in the ORIGINAL polynomial coordinates. -/
theorem same_branch_hidden_close (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (x y : Fin 4 → ℝ) {b G E δ : ℝ} (hb : 0 < b) (hG : 0 ≤ G)
    (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hbase : ∀ i : Fin 3, |y i.castSucc-x i.castSucc| ≤ δ)
    (hgx : ∀ i : Fin 3, |tangentCoefficient P x i.castSucc| ≤ G)
    (hgy : ∀ i : Fin 3, |tangentCoefficient P y i.castSucc| ≤ G)
    (hsign : (b ≤ tangentCoefficient P x 3 ∧ b ≤ tangentCoefficient P y 3) ∨
      (tangentCoefficient P x 3 ≤ -b ∧ tangentCoefficient P y 3 ≤ -b))
    (hval : |eval y P-eval x P| ≤ E) :
    |y 3-x 3| ≤ (E+6*G*δ)/(2*b) := by
  have hs : 2*b ≤ |tangentCoefficient P y 3+tangentCoefficient P x 3| := by
    rcases hsign with hs | hs
    · exact (by linarith : 2*b ≤ tangentCoefficient P y 3+tangentCoefficient P x 3).trans (le_abs_self _)
    · exact (by linarith : 2*b ≤ -(tangentCoefficient P y 3+tangentCoefficient P x 3)).trans (neg_le_abs _)
  have hbaseSum : |∑ i : Fin 3,
      (tangentCoefficient P y i.castSucc+tangentCoefficient P x i.castSucc)*
        (y i.castSucc-x i.castSucc)| ≤ 6*G*δ := by
    calc
      _ ≤ ∑ i : Fin 3, |(tangentCoefficient P y i.castSucc+tangentCoefficient P x i.castSucc)*
          (y i.castSucc-x i.castSucc)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, (2*G)*δ := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hgx i,hgy i]))
          (hbase i) (abs_nonneg _) (by positivity)
      _ = _ := by simp; ring
  have hsec := quadratic_secant P hP x y
  rw [Fin.sum_univ_castSucc,show (Fin.last 3 : Fin 4) = 3 by decide] at hsec
  have hh : |(tangentCoefficient P y 3+tangentCoefficient P x 3)*(y 3-x 3)| ≤ E+6*G*δ := by
    calc
      _ = |(eval y P-eval x P)-(∑ i : Fin 3,
          (tangentCoefficient P y i.castSucc+tangentCoefficient P x i.castSucc)*
            (y i.castSucc-x i.castSucc))| := by rw [hsec]; congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans (add_le_add hval hbaseSum)
  apply (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
  calc
    |y 3-x 3| * (2*b) ≤ |y 3-x 3| * |tangentCoefficient P y 3+tangentCoefficient P x 3| :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ ≤ _ := by simpa only [abs_mul,mul_comm] using hh

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
