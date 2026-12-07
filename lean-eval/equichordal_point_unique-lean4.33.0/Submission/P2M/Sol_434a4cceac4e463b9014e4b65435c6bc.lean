import Submission.P2M.Context_57f7e13945224245a76db0f11178fa41
import Submission.Definitions.Def_Geometry_Equichordal_SignedCone
import Mathlib.Tactic
                                                      
                     

open Geometry.Equichordal

theorem _root_.P2M_Sol_434a4cceac4e463b9014e4b65435c6bc.solution (b : ℂ) (p : SignedHomogeneousTuple)
    (hc : signedConeEquation b p) :
    CartesianHomogeneousEquationsOn b p.toHomogeneousTriple.toVector
      (signedConeOutput b p).toVector := by
  constructor
  · simp [cartesianCircleForm, HomogeneousTriple.toVector,
      signedConeOutput, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    change p.radial ^ 2 = (p.x - b * p.z)^2 + p.y^2 at hc
    calc
      _ = p.z^4 * ((p.x - b * p.z)^2 + p.y^2 - p.radial^2) := by ring
      _ = 0 := by rw [← hc]; ring
  · simp [cartesianCrossForm, HomogeneousTriple.toVector,
      signedConeOutput, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    ring


