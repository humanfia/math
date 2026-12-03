/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/TrajectoryPlaneTemplates.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.NormalizedPotentialTests
import Submission.Lib.K4PotentialPlaneMenus.PlaneCoefficientTests
import Submission.Lib.K4PotentialPlaneMenus.PlaneTailTransport
import Submission.Lib.K4ChartLifting.NormDensity

namespace Submission.Lib.K4PotentialPlaneMenus.TrajectoryPlaneTemplates

open MvPolynomial Set MeasureTheory
open Submission.Lib.K4ChartLifting Submission.Lib.K4XInterface

noncomputable section

def originPolynomials (F : Frame) (τ : ℝ) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  ![C τ, F.normCoeffPoly 0 + C τ * F.normCoeffPoly 3,
    F.normCoeffPoly 1 + C τ * F.normCoeffPoly 4]

def directionPolynomials (F : Frame) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  ![1, F.normCoeffPoly 3, F.normCoeffPoly 4]

def transversePolynomials (e : Fin 2 → ℝ) : Fin 3 → MvPolynomial (Fin 6) ℝ :=
  ![0, C (e 0), C (e 1)]

theorem originPolynomials_degree (F : Frame) (τ : ℝ) (i : Fin 3) :
    (originPolynomials F τ i).totalDegree ≤ 1 := by
  fin_cases i
  · simp [originPolynomials]
  · exact deg1_add (F.totalDegree_normCoeffPoly_le 0)
      (deg1_C_mul _ (F.totalDegree_normCoeffPoly_le 3))
  · exact deg1_add (F.totalDegree_normCoeffPoly_le 1)
      (deg1_C_mul _ (F.totalDegree_normCoeffPoly_le 4))

theorem directionPolynomials_degree (F : Frame) (i : Fin 3) :
    (directionPolynomials F i).totalDegree ≤ 1 := by
  fin_cases i
  · simp [directionPolynomials]
  · exact F.totalDegree_normCoeffPoly_le 3
  · exact F.totalDegree_normCoeffPoly_le 4

theorem transversePolynomials_degree (e : Fin 2 → ℝ) (i : Fin 3) :
    (transversePolynomials e i).totalDegree ≤ 1 := by
  fin_cases i <;> simp [transversePolynomials]

def nativeBase (F : Frame) (l : Line) (τ : ℝ) : Fin 3 → ℝ :=
  fun i => point (F.normTraj l) τ i.castSucc

def nativeDirection (F : Frame) (l : Line) : Fin 3 → ℝ :=
  fun i => PolynomialOwnRows.lineDirection (F.normTraj l) i.castSucc

theorem eval_originPolynomials (F : Frame) (τ : ℝ) (copy : ℕ) (z : Fin 6 → ℝ) :
    (fun i => eval z (originPolynomials F τ i)) = nativeBase F (copy, z) τ := by
  have hf (i : Fin 6) : eval z (F.normCoeffPoly i) = F.normCoeff z i :=
    congrFun (F.eval_normCoeffPoly z) i
  funext i
  fin_cases i <;> simp [originPolynomials, nativeBase, point, Frame.normTraj, hf]

theorem eval_directionPolynomials (F : Frame) (copy : ℕ) (z : Fin 6 → ℝ) :
    (fun i => eval z (directionPolynomials F i)) = nativeDirection F (copy, z) := by
  have hf (i : Fin 6) : eval z (F.normCoeffPoly i) = F.normCoeff z i :=
    congrFun (F.eval_normCoeffPoly z) i
  funext i
  fin_cases i <;> simp [directionPolynomials, nativeDirection,
    PolynomialOwnRows.lineDirection, Frame.normTraj, hf]

theorem eval_transversePolynomials (e : Fin 2 → ℝ) (z : Fin 6 → ℝ) :
    (fun i => eval z (transversePolynomials e i)) = ![0, e 0, e 1] := by
  funext i
  fin_cases i <;> simp [transversePolynomials]

/-- The plane certificate belongs to the WHOLE original trajectory. Its
origin is its actual native midpoint and one direction is its actual row. -/
def midpointPlaneGood (F : Frame) (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (e : Fin 2 → ℝ) (ε : ℝ) : Set Line :=
  {l | l.2 ∈ PlaneCoefficientTests.planeTailSmall P q
    (originPolynomials F (1 / 2)) (directionPolynomials F) (transversePolynomials e) ε}

theorem midpointPlaneGood_format (F : Frame) (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : P.totalDegree ≤ q) (e : Fin 2 → ℝ) (ε : ℝ) (copy : ℕ) :
    gfmt 6 (2 * ((q : ℝ) + 1) ^ 2) q {z | (copy, z) ∈ midpointPlaneGood F P q e ε} :=
  PlaneCoefficientTests.planeTailSmall_format P q hP _ _ _
    (originPolynomials_degree F _) (directionPolynomials_degree F) (transversePolynomials_degree e) ε

theorem measurableSet_midpointPlaneGood (F : Frame) (P : MvPolynomial (Fin 3) ℝ) (q : ℕ)
    (hP : P.totalDegree ≤ q) (e : Fin 2 → ℝ) (ε : ℝ) :
    MeasurableSet (midpointPlaneGood F P q e ε) :=
  (measurableSet_of_gfmt (PlaneCoefficientTests.planeTailSmall_format P q hP _ _ _
    (originPolynomials_degree F _) (directionPolynomials_degree F)
    (transversePolynomials_degree e) ε)).preimage measurable_snd

theorem nativeBase_row (F : Frame) (l : Line) (τ σ : ℝ) :
    nativeBase F l τ = fun i => nativeBase F l σ i + (τ - σ) * nativeDirection F l i := by
  funext i
  fin_cases i <;> simp [nativeBase, nativeDirection, PolynomialOwnRows.lineDirection, point] <;> ring

/-- The actual native base is determined by ANY original observation. In
particular the terminal observation needs no additional hidden precision. -/
theorem nativeBase_observed (F : Frame) (hq : F.q ≠ 0) (B a : ℝ) (p : Event) :
    WithLp.toLp 2 (nativeBase F p.1 ((p.2 - F.t₀) / F.q)) = F.obsBase (observe B a p).1 := by
  ext i
  fin_cases i <;> simp [nativeBase, Frame.obsBase, Frame.normTraj, Frame.normCoeff,
    point, observe] <;> field_simp <;> ring

/-- A plane fitted at one actual row point certifies the trajectory's
midpoint, with a degree-only factor. This is the entry point for actual
nearby velocity pencils at arbitrary counted times. -/
theorem midpointPlaneGood_of_current_tail (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (e : Fin 2 → ℝ) (ε : ℝ), 0 ≤ ε → ∀ (l : Line) (τ : ℝ),
      τ ∈ Icc (0 : ℝ) 1 →
      (∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree →
        |(affinePlaneRestriction P (nativeBase F l τ) (nativeDirection F l) ![0, e 0, e 1]).coeff m| ≤ ε) →
      l ∈ midpointPlaneGood F P q e (C * ε) := by
  obtain ⟨C0, hC0, hshift⟩ := PlaneTailTransport.higher_coefficients_after_row_shift q hq
  refine ⟨C0 * (2 : ℝ) ^ q, by positivity, ?_⟩
  intro F P hP e ε hε l τ hτ htail
  change l.2 ∈ PlaneCoefficientTests.planeTailSmall P q _ _ _ _
  intro i j hij
  have hh := hshift (affinePlaneRestriction P (nativeBase F l τ) (nativeDirection F l)
    ![0, e 0, e 1]) ((affinePlaneRestriction_degree P _ _ _).trans hP)
    2 ε (1 / 2 - τ) (by norm_num) hε ?_ htail
    (PlaneCoefficientTests.planeExponent i j) ?_
  · rw [eval_originPolynomials F (1 / 2) l.1 l.2,
      eval_directionPolynomials F l.1 l.2, eval_transversePolynomials e l.2]
    rw [nativeBase_row F l (1 / 2) τ, PlaneTailTransport.affinePlaneRestriction_row_shift]
    exact hh
  · have hab : |1 / 2 - τ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    linarith
  · simpa [PlaneCoefficientTests.planeExponent, Finsupp.degree_eq_sum, Fin.sum_univ_two] using hij

/-- A formatted midpoint plane certificate remains a plane certificate at
EVERY original unit-clock time. This is an exact time-consistency result
with a degree-only error factor, independent of all frame heights. -/
theorem midpointPlaneGood_row_tail (q : ℕ) (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Frame) (P : MvPolynomial (Fin 3) ℝ), P.totalDegree ≤ q →
      ∀ (e : Fin 2 → ℝ) (ε : ℝ), 0 ≤ ε → ∀ l ∈ midpointPlaneGood F P q e ε,
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ m : Fin 2 →₀ ℕ, 3 ≤ m.degree →
        |(affinePlaneRestriction P (nativeBase F l τ) (nativeDirection F l) ![0, e 0, e 1]).coeff m| ≤
          C * ε := by
  obtain ⟨C0, hC0, hshift⟩ := PlaneTailTransport.higher_coefficients_after_row_shift q hq
  refine ⟨C0 * (2 : ℝ) ^ q, by positivity, ?_⟩
  intro F P hP e ε hε l hl τ hτ m hm
  have hmid (d : Fin 2 →₀ ℕ) (hd : 3 ≤ d.degree) :
      |(affinePlaneRestriction P (nativeBase F l (1 / 2))
        (nativeDirection F l) ![0, e 0, e 1]).coeff d| ≤ ε := by
    have hh := PlaneCoefficientTests.planeTailSmall_all_coefficients P q hP _ _ _ ε hε l.2 hl d hd
    rw [eval_originPolynomials F (1 / 2) l.1 l.2,
      eval_directionPolynomials F l.1 l.2, eval_transversePolynomials e l.2] at hh
    exact hh
  have hparam : 1 + |τ - 1 / 2| ≤ (2 : ℝ) := by
    have hab : |τ - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    linarith
  rw [nativeBase_row F l τ (1 / 2), PlaneTailTransport.affinePlaneRestriction_row_shift]
  exact hshift _ ((affinePlaneRestriction_degree P _ _ _).trans hP) 2 ε (τ - 1 / 2)
    (by norm_num) hε hparam hmid m hm

end

end Submission.Lib.K4PotentialPlaneMenus.TrajectoryPlaneTemplates
