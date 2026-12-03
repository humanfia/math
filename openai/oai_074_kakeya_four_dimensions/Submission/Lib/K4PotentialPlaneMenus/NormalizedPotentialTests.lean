/- Adapted from: here:o267
   Session x0945, commit 0ec669f1, Submission/Obl/k4_original_potential_reference_completion/NormalizedPotentialTests.lean.
   General library export; earlier provenance comments are retained below. -/
import Submission.Lib.K4PotentialPlaneMenus.Basic
import Submission.Lib.K4PotentialPlaneMenus.PotentialThirdJets
import Submission.Lib.K4ChartLifting.Normalized
import Submission.Lib.K4ChartLifting.Lift

namespace Submission.Lib.K4PotentialPlaneMenus.NormalizedPotentialTests

open MvPolynomial Set
open Submission.Lib.K4ChartLifting

noncomputable section

/-- The actual old frame's inverse base map. It retains time drift and the
full spatial matrix; it is valid for an anisotropic frame. -/
def baseUnsubst (F : Frame) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C F.t₀ + C F.q * X 0,
    C (F.c 0) + (C F.t₀ + C F.q * X 0) * C (F.u 0) + C (F.D 0 0) * X 1 + C (F.D 0 1) * X 2,
    C (F.c 1) + (C F.t₀ + C F.q * X 0) * C (F.u 1) + C (F.D 1 0) * X 1 + C (F.D 1 1) * X 2]

theorem baseUnsubst_degree (F : Frame) (i : Fin 3) : (baseUnsubst F i).totalDegree ≤ 1 := by
  have ht : (C F.t₀ + C F.q * X 0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
    deg1_add (deg1_C _) (deg1_C_mul _ (deg1_X _))
  fin_cases i
  · exact ht
  · exact deg1_add (deg1_add (deg1_add (deg1_C _) (deg1_mul_C _ ht))
      (deg1_C_mul _ (deg1_X _))) (deg1_C_mul _ (deg1_X _))
  · exact deg1_add (deg1_add (deg1_add (deg1_C _) (deg1_mul_C _ ht))
      (deg1_C_mul _ (deg1_X _))) (deg1_C_mul _ (deg1_X _))

def normPotential (F : Frame) (P : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  bind₁ (baseUnsubst F) P

theorem normPotential_degree (F : Frame) (P : MvPolynomial (Fin 3) ℝ) :
    (normPotential F P).totalDegree ≤ P.totalDegree :=
  Submission.Lib.K4ChartLifting.totalDegree_bind₁_le_of_le_one _ (baseUnsubst_degree F) P

/-- The normalized potential evaluates on the SAME original trajectory and
ordinary time. No value, gradient, or coefficient-height estimate is used. -/
theorem eval_normPotential (F : Frame) (hq : F.q ≠ 0) (hD : IsUnit F.D.det)
    (P : MvPolynomial (Fin 3) ℝ) (l : Line) (τ : ℝ) :
    eval (fun i : Fin 3 => point (F.normTraj l) τ i.castSucc) (normPotential F P) =
      eval (fun i : Fin 3 => point l (F.t₀ + F.q * τ) i.castSucc) P := by
  rw [normPotential, eval_bind₁']
  apply congrArg (fun z : Fin 3 → ℝ => eval z P)
  funext i
  have hU := F.eval_unsubst hq (F.normTraj l) τ
  rw [F.denormTraj_normTraj hq hD l] at hU
  have hh := congrFun hU i.castSucc
  fin_cases i <;> simpa [baseUnsubst, Frame.unsubst, graphPoint, point] using hh

end

end Submission.Lib.K4PotentialPlaneMenus.NormalizedPotentialTests
