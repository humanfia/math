import Submission.Obl.Root.WeakRemainderData

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses (MatrixLp)
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses
  (smooth_scalarK smooth_scalarB smooth_scalarL smooth_scalarF smooth_scalarP
   smooth_scalarH smooth_scalarCost smooth_scalarInvSqrt)

variable {m : ℕ} {A : E m → Mat m} {K Db Df g : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

theorem Regularity.cfc_top (hr : Regularity A K Db Df) {f : ℝ → ℝ}
    (hf : Continuous f) : MatrixLp γ ⊤ (fun x => cfc f (A x)) := by
  obtain ⟨R, hR⟩ := hr.bounded
  exact MeasurableMatrixCalculus.memLp_top_cfc hr.hermitian hr.measurable hR hf

theorem Regularity.A_memLp (hr : Regularity A K Db Df) : MatrixLp γ 2 A := by
  obtain ⟨R, hR⟩ := hr.bounded
  exact fun i j => (MeasurableMatrixCalculus.memLp_top_entries hr.measurable hR i j).mono_exponent le_top

theorem Regularity.Y_memLp (hr : Regularity A K Db Df) :
    MatrixLp γ 2 (nonlinearPart A) := nonlinearPart_memLp hr.A_memLp

theorem Regularity.D_memLp (hr : Regularity A K Db Df) (r : Fin m) :
    MatrixLp γ 2 (derivativeResidual A K r) :=
  (show MatrixLp γ 2 (K r) from hr.K_memLp r).sub
    (((hr.cfc_top smooth_scalarB.continuous).const_mul _).of_le le_top)

theorem Regularity.L_memLp (hr : Regularity A K Db Df) (r : Fin m) :
    MatrixLp γ 2 (secondResidual A Db r) :=
  (show MatrixLp γ 2 (Db r) from hr.Db_memLp r).sub
    (((hr.cfc_top smooth_scalarL.continuous).const_mul _).of_le le_top)

theorem Regularity.M_memLp (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (r : Fin m) :
    MatrixLp γ 2 (mixedResidual A K Db Df g r) := by
  have hb := hr.cfc_top smooth_scalarB.continuous
  have hl := hr.cfc_top smooth_scalarL.continuous
  have hf := hr.cfc_top (contDiff_infty_iff_deriv.mp smooth_scalarF).2.continuous
  exact ((((show MatrixLp γ 2 (Df r) from hr.Df_memLp r).sub
    ((hf.const_mul _).of_le le_top)).sub (((hr.D_memLp r).mul hb).nsmul 2)).sub
    (((hr.L_memLp r).mul hl).smul (80/3))).add
    (((show MatrixLp γ 2 (g r) from hg r).mul hb).smul (3/2))

theorem Regularity.V_memLp (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (r : Fin m) : MatrixLp γ 2 (witnessV A K g r) :=
  (hr.D_memLp r).sub ((show MatrixLp γ 2 (g r) from hg r).smul (7/25))

theorem Regularity.W_memLp (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (r : Fin m) : MatrixLp γ 2 (witnessW A K g r) :=
  (hr.D_memLp r).sub ((show MatrixLp γ 2 (g r) from hg r).smul (3/4))

theorem Regularity.F_memLp (hr : Regularity A K Db Df) : MatrixLp γ 2 (witnessF A Db) :=
  (hr.Y_memLp.mul ((hr.cfc_top smooth_scalarB.continuous).sub (MatrixLp.const _))).add
    (MatrixLp.sum fun r => (hr.L_memLp r).const_mul _)

theorem Regularity.U_memLp (hr : Regularity A K Db Df) : MatrixLp γ 2 (witnessU A Db) :=
  hr.F_memLp.add (((hr.cfc_top smooth_scalarL.continuous).const_mul _).of_le le_top)

theorem Regularity.weightedM_memLp (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (hp : ∀ a, 0 < scalarP a) (r : Fin m) :
    MatrixLp γ 2 (weightedM A K Db Df g r) :=
  (hr.M_memLp hg r).mul (hr.cfc_top (smooth_scalarInvSqrt hp).continuous)

theorem Regularity.covarianceRemainder_memLp (hr : Regularity A K Db Df) :
    MatrixLp γ 1 (covarianceRemainder A K) := by
  have ht : Continuous tailPotential := Submission.Lib.GaussianTransport.contDiff_exponentialTransport.continuous
  have hk := hr.cfc_top smooth_scalarK.continuous
  exact (((hr.cfc_top ht).nsmul 2).sub (hk.mul (t := ⊤) hk) |>.of_le le_top).sub
    (MatrixLp.sum fun r => (show MatrixLp γ 2 (K r) from hr.K_memLp r).mul
      (show MatrixLp γ 2 (K r) from hr.K_memLp r))

/-- The budget is an ordinary integrable function, and its integral is exactly
the finite sum of the squared L2 norms in the remainder interface. -/
theorem Regularity.budget_integral (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (hp : ∀ a, 0 < scalarP a) :
    Integrable (budget A K Db Df g) γ ∧
      (∫ x, budget A K Db Df g x ∂γ) = residualBudget A K Db Df g := by
  refine ⟨?_, ?_⟩
  · exact integrable_finsetSum _ fun r _ =>
      (((((hr.V_memLp hg r).integrable_squares.const_mul (40/37)).add
        ((hr.W_memLp hg r).integrable_squares.const_mul (42/37))).add
        ((show MatrixLp γ 2 (g r) from hg r).integrable_squares.const_mul (27/592))).add
        ((hr.L_memLp r).integrable_squares.const_mul (40/3))).add
        ((hr.weightedM_memLp hg hp r).integrable_squares.const_mul (5/17))
  · exact (Submission.Lib.PairEstimate.integral_budget _ _ _ _ _
      (hr.V_memLp hg) (hr.W_memLp hg) hg hr.L_memLp (hr.weightedM_memLp hg hp)).symm

theorem Regularity.right_integral (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (hp : ∀ a, 0 < scalarP a) :
    Integrable (rightSide A K Db Df g) γ ∧
      (∫ x, rightSide A K Db Df g x ∂γ) =
        -(∫ x, Matrix.trace (dualH (firstGram A) * dualRho (firstGram A) * cfc scalarP (A x)) ∂γ) +
        (∫ x, Matrix.trace (nonlinearPart A x * nonlinearPart A x * cfc absorptionWeight (A x)) ∂γ) +
        residualBudget A K Db Df g := by
  have hreserve := (((hr.cfc_top smooth_scalarP.continuous).const_mul
    (dualH (firstGram A) * dualRho (firstGram A))).of_le (show (1 : ENNReal) ≤ ⊤ from le_top)).integrable_trace
  have hcost := ((hr.Y_memLp.mul (t := 1) hr.Y_memLp).mul
    (hr.cfc_top (smooth_scalarCost hp).continuous)).integrable_trace
  obtain ⟨hbudget, hbudgetEq⟩ := hr.budget_integral hg hp
  refine ⟨(hreserve.neg.add hcost).add hbudget, ?_⟩
  change (∫ x, -Matrix.trace _ + Matrix.trace _ + budget A K Db Df g x ∂γ) = _
  erw [integral_add (hreserve.neg.add hcost) hbudget, integral_add hreserve.neg hcost,
    integral_neg, hbudgetEq]
  rfl

end Submission.Obl.Root.WeakRemainder
