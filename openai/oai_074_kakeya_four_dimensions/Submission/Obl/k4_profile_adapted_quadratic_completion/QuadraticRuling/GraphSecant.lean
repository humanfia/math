import Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling.Secant

/-!
# Whole-branch windows relative to a common graph

The secant tilt is the ORIGINAL polynomial's endpoint-average differential after subtracting
one common graph. Its bound is kept explicit: a class touching a packet alone does not bound
this tilt on that packet's other original reference points.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open MvPolynomial

noncomputable section

def graphResidual (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 3 - φ (fun i : Fin 3 => x i.castSucc)

def graphSecantTilt (P : MvPolynomial (Fin 4) ℝ) (φ : (Fin 3 → ℝ) → ℝ)
    (x y : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 3, (tangentCoefficient P y i.castSucc + tangentCoefficient P x i.castSucc) *
    (y i.castSucc - x i.castSucc)) +
  (tangentCoefficient P y 3 + tangentCoefficient P x 3) *
    (φ (fun i : Fin 3 => y i.castSucc) - φ (fun i : Fin 3 => x i.castSucc))

/-- Exact relative-graph secant identity, without a root or tangent approximation. -/
theorem graphResidual_secant (P : MvPolynomial (Fin 4) ℝ) (hP : P.totalDegree ≤ 2)
    (φ : (Fin 3 → ℝ) → ℝ) (x y : Fin 4 → ℝ) :
    (tangentCoefficient P y 3 + tangentCoefficient P x 3) *
      (graphResidual φ y - graphResidual φ x) =
        eval y P - eval x P - graphSecantTilt P φ x y := by
  have h := quadratic_secant P hP x y
  rw [Fin.sum_univ_castSucc, show (Fin.last 3 : Fin 4) = 3 by decide] at h
  rw [h]
  simp only [graphResidual, graphSecantTilt]
  ring

/-- The SAME-branch original derivative floor and a genuine relative-tilt bound control
hidden displacement from the common class graph. -/
theorem same_branch_graphResidual_close (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (φ : (Fin 3 → ℝ) → ℝ) (x y : Fin 4 → ℝ)
    {b E T : ℝ} (hb : 0 < b)
    (hsign : (b ≤ tangentCoefficient P x 3 ∧ b ≤ tangentCoefficient P y 3) ∨
      (tangentCoefficient P x 3 ≤ -b ∧ tangentCoefficient P y 3 ≤ -b))
    (hval : |eval y P - eval x P| ≤ E) (htilt : |graphSecantTilt P φ x y| ≤ T) :
    |graphResidual φ y - graphResidual φ x| ≤ (E + T) / (2 * b) := by
  have hs : 2 * b ≤ |tangentCoefficient P y 3 + tangentCoefficient P x 3| := by
    rcases hsign with hs | hs
    · exact (by linarith : 2 * b ≤ tangentCoefficient P y 3 + tangentCoefficient P x 3).trans
        (le_abs_self _)
    · exact (by linarith : 2 * b ≤ -(tangentCoefficient P y 3 + tangentCoefficient P x 3)).trans
        (neg_le_abs _)
  have hh : |(tangentCoefficient P y 3 + tangentCoefficient P x 3) *
      (graphResidual φ y - graphResidual φ x)| ≤ E + T := by
    rw [graphResidual_secant P hP φ x y]
    exact (abs_sub _ _).trans (add_le_add hval htilt)
  apply (le_div_iff₀ (by positivity : 0 < 2 * b)).mpr
  calc
    _ ≤ |graphResidual φ y - graphResidual φ x| *
        |tangentCoefficient P y 3 + tangentCoefficient P x 3| :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ ≤ _ := by simpa only [abs_mul, mul_comm] using hh

/-- One actual class anchor controls the whole original reference branch when its relative
tilt is bounded. All three error terms remain explicit in the original hidden coordinate. -/
theorem same_branch_graph_window (P : MvPolynomial (Fin 4) ℝ)
    (hP : P.totalDegree ≤ 2) (φ : (Fin 3 → ℝ) → ℝ) (x y : Fin 4 → ℝ)
    {b E T η : ℝ} (hb : 0 < b)
    (hsign : (b ≤ tangentCoefficient P x 3 ∧ b ≤ tangentCoefficient P y 3) ∨
      (tangentCoefficient P x 3 ≤ -b ∧ tangentCoefficient P y 3 ≤ -b))
    (hval : |eval y P - eval x P| ≤ E) (htilt : |graphSecantTilt P φ x y| ≤ T)
    (hanchor : |graphResidual φ x| ≤ η) :
    |graphResidual φ y| ≤ η + (E + T) / (2 * b) := by
  have h := same_branch_graphResidual_close P hP φ x y hb hsign hval htilt
  calc
    _ = |(graphResidual φ y - graphResidual φ x) + graphResidual φ x| := by congr 1; ring
    _ ≤ |graphResidual φ y - graphResidual φ x| + |graphResidual φ x| := abs_add_le _ _
    _ ≤ _ := by linarith

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
