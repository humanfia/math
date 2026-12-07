/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/PolynomialGraphMesh.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Submission.Lib.K4ScalarCoreAssembly.CartesianMeshTransfer
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MvPolynomial

/-- A bounded polynomial graph and a nearby normalized mesh center
meet only a controlled neighborhood of physical scalar cells. The
constant depends on degree before the mesh or tolerance is chosen. -/
theorem exists_polynomial_graph_mesh_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : MvPolynomial (Fin 2) ℝ), P.totalDegree ≤ D →
      ∀ (B H L ε : ℝ), 1 ≤ B → 0 ≤ H → 0 ≤ L → 0 < ε →
      (∀ z ∈ Icc (fun _ : Fin 2 => -B) (fun _ => B), |eval z P| ≤ H) →
      ∀ (a : Fin 2 → ℝ) (M : Fin 2 → Fin 2 → ℝ),
      (∀ i, |M i 0|+|M i 1| ≤ L) →
      ∀ x ∈ Icc (fun _ : Fin 2 => -B) (fun _ => B),
      ∀ y ∈ Icc (fun _ : Fin 2 => -B) (fun _ => B),
      |x 0-y 0|+|x 1-y 1| ≤ ε →
      ∀ X : ℝ, |X-eval x P| ≤ H*ε →
      ∀ i : Fin 3,
        |(![a 0+M 0 0*x 0+M 0 1*x 1,a 1+M 1 0*x 0+M 1 1*x 1,X] : Fin 3 → ℝ) i-
          (![a 0+M 0 0*y 0+M 0 1*y 1,a 1+M 1 0*y 0+M 1 1*y 1,eval y P] : Fin 3 → ℝ) i| ≤
          (L+H+C*H)*ε := by
  obtain ⟨C,hC,hvar⟩ := exists_box_square_variation_constant D
  refine ⟨C,hC,?_⟩
  intro P hP B H L ε hB hH hL hε hnorm a M hM x hx y hy hdist X hfit
  have hlinear (i : Fin 2) :
      |(a i+M i 0*x 0+M i 1*x 1)-(a i+M i 0*y 0+M i 1*y 1)| ≤ L*ε := by
    have hM0 : |M i 0| ≤ L := (le_add_of_nonneg_right (abs_nonneg _)).trans (hM i)
    have hM1 : |M i 1| ≤ L := (le_add_of_nonneg_left (abs_nonneg _)).trans (hM i)
    rw [show (a i+M i 0*x 0+M i 1*x 1)-(a i+M i 0*y 0+M i 1*y 1)=
      M i 0*(x 0-y 0)+M i 1*(x 1-y 1) by ring]
    calc
      _ ≤ |M i 0*(x 0-y 0)|+|M i 1*(x 1-y 1)| := abs_add_le _ _
      _ ≤ L*|x 0-y 0|+L*|x 1-y 1| := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hM0 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hM1 (abs_nonneg _))
      _ = L*(|x 0-y 0|+|x 1-y 1|) := by ring
      _ ≤ L*ε := mul_le_mul_of_nonneg_left hdist hL
  have hhidden : |X-eval y P| ≤ (H+C*H)*ε := by
    have hv := hvar P hP B H hB hH hnorm y hy x hx
    have hv' := hv.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hC.le hH))
    exact (abs_sub_le X (eval x P) (eval y P)).trans (add_le_add hfit hv')
      |>.trans_eq (by ring)
  have hlinearBudget : L*ε ≤ (L+H+C*H)*ε := by
    gcongr
    nlinarith [mul_nonneg hC.le hH]
  have hhiddenBudget : (H+C*H)*ε ≤ (L+H+C*H)*ε := by
    gcongr
    linarith
  intro i
  fin_cases i
  · exact (hlinear 0).trans hlinearBudget
  · exact (hlinear 1).trans hlinearBudget
  · exact hhidden.trans hhiddenBudget

end Submission.Lib.K4ScalarCoreAssembly
