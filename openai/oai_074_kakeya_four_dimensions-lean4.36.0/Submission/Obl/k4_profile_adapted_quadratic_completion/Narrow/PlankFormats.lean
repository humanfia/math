import Submission.Obl.k4_horizon_chart_assembly.NativeGeometry
import Submission.Obl.k4_fixed_budget_quadratic_recovery.ScalarFormat
import Submission.Lib.K4ScalarCoreTools.Finalization.Format
import Submission.Lib.K4ChartLifting.Lift
import Submission.Lib.K4XInterface.Formats

/-!
# Polynomial formats of the actual geometric plank priorities

Only the two affine trace endpoints enter each plank test.  The arbitrary measurable marks
used to locate the plank are absent from its final priority assignment.  All format costs
below are explicit and independent of the polynomial coefficients.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4XInterface Submission.Lib.K4ChartLifting
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_horizon_chart_assembly (polynomialPlane fullTracePlank_signRep)
open scoped ENNReal BigOperators

noncomputable section

theorem plank_fit_format {n d D : ℕ} (p : PhysicalPlank D)
    (b u : Fin 2 → MvPolynomial (Fin n) ℝ)
    (hb : ∀ i, (b i).totalDegree ≤ d) (hu : ∀ i, (u i).totalDegree ≤ d) :
    gfmt n 16 d (p.fitSet (polynomialPlane b) (polynomialPlane u)) := by
  have h : gfmt n (2 * 8) d (p.fitSet (polynomialPlane b) (polynomialPlane u)) :=
    Submission.Obl.k4_fixed_budget_quadratic_recovery.fmt_of_signRep
    (fullTracePlank_signRep b u hb hu p.center p.speed p.axis₁ p.axis₂ p.narrow p.wide)
  norm_num only at h
  exact h

/-- Finite geometric priority has a linear atom budget; the internal mark table adds none. -/
theorem plank_priority_format {n d D C : ℕ} (p : Fin C → PhysicalPlank D)
    (b u : Fin 2 → MvPolynomial (Fin n) ℝ)
    (hb : ∀ i, (b i).totalDegree ≤ d) (hu : ∀ i, (u i).totalDegree ≤ d) (j : Fin C) :
    gfmt n (16 * (C : ℝ)) d
      (firstAssignment (fun i => (p i).fitSet (polynomialPlane b) (polynomialPlane u)) j) := by
  have h := Submission.Lib.K4ScalarCoreTools.Finalization.fmt_rule_uniform
    (fun i => (p i).fitSet (polynomialPlane b) (polynomialPlane u)) 16
    (fun i => plank_fit_format (p i) b u hb hu)
    (fun s => s j ∧ ∀ i, i < j → ¬ s i)
  change Fmt (16 * (C : ℝ)) d _
  simpa only [firstAssignment, Fintype.card_fin, mul_comm] using h

/-- The native origin and velocity are actual degree-one coefficient polynomials. -/
def nativeOriginPolys (F : Frame) : Fin 2 → MvPolynomial (Fin 6) ℝ :=
  ![F.normCoeffPoly 0, F.normCoeffPoly 1]

def nativeVelocityPolys (F : Frame) : Fin 2 → MvPolynomial (Fin 6) ℝ :=
  ![F.normCoeffPoly 3, F.normCoeffPoly 4]

theorem nativeOriginPolys_degree (F : Frame) (i : Fin 2) :
    (nativeOriginPolys F i).totalDegree ≤ 1 := by
  fin_cases i
  · exact F.totalDegree_normCoeffPoly_le 0
  · exact F.totalDegree_normCoeffPoly_le 1

theorem nativeVelocityPolys_degree (F : Frame) (i : Fin 2) :
    (nativeVelocityPolys F i).totalDegree ≤ 1 := by
  fin_cases i
  · exact F.totalDegree_normCoeffPoly_le 3
  · exact F.totalDegree_normCoeffPoly_le 4

theorem eval_nativeOriginPolys (F : Frame) (copy : ℕ) (x : Fin 6 → ℝ) :
    polynomialPlane (nativeOriginPolys F) x = gy (F.normTraj (copy, x)) 0 := by
  ext i
  fin_cases i
  · change eval x (F.normCoeffPoly 0) = F.normCoeff x 0 + 0 * F.normCoeff x 3
    simpa only [zero_mul, add_zero] using congrFun (F.eval_normCoeffPoly x) 0
  · change eval x (F.normCoeffPoly 1) = F.normCoeff x 1 + 0 * F.normCoeff x 4
    simpa only [zero_mul, add_zero] using congrFun (F.eval_normCoeffPoly x) 1

theorem eval_nativeVelocityPolys (F : Frame) (copy : ℕ) (x : Fin 6 → ℝ) :
    polynomialPlane (nativeVelocityPolys F) x = gv (F.normTraj (copy, x)) := by
  ext i
  fin_cases i
  · exact congrFun (F.eval_normCoeffPoly x) 3
  · exact congrFun (F.eval_normCoeffPoly x) 4

/-- The priority returned by the continuous plank theorem, read on the ORIGINAL trajectory
coefficients, has a fixed degree and no measurable-source complexity. -/
theorem native_plank_priority_format {D C : ℕ} (F : Frame) (p : Fin C → PhysicalPlank D)
    (j : Fin C) (copy : ℕ) :
    gfmt 6 (16 * (C : ℝ)) 1
      {x | (copy, x) ∈ firstAssignment
        (fun i => (p i).fitSet (fun l => gy (F.normTraj l) 0) (fun l => gv (F.normTraj l))) j} := by
  have h := plank_priority_format p (nativeOriginPolys F) (nativeVelocityPolys F)
    (nativeOriginPolys_degree F) (nativeVelocityPolys_degree F) j
  convert h using 1
  ext x
  simp only [firstAssignment, PhysicalPlank.fitSet, mem_ofPred_eq,
    ← eval_nativeOriginPolys F copy x, ← eval_nativeVelocityPolys F copy x]

/-- A formatted trajectory-only condition lifts to incidence coefficients without any atom
or degree cost. This applies to each geometric plank priority and each intercept group. -/
theorem incidence_format_of_trajectory_format {H : ℝ} {D : ℕ}
    (S : Set (ℕ × (Fin 6 → ℝ))) (copy : ℕ)
    (h : gfmt 6 H D {x | (copy, x) ∈ S}) :
    gfmt 7 H D {x : Fin 7 → ℝ | (copy, fun i : Fin 6 => x i.castSucc) ∈ S} := by
  change Fmt H D _
  simpa only [eval_X, mem_ofPred_eq] using
    Fmt.preimage h (fun i : Fin 6 => X i.castSucc) (fun _ => by simp)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
