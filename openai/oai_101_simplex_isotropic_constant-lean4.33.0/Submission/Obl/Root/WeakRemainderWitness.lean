import Submission.Obl.Root.WeakRemainderLp
import Submission.Obl.Root.GaussianWeakAdjoint

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses
  (MatrixLp smooth_scalarB)

variable {m : ℕ} {A : E m → Mat m} {K Db Df g : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

/-- The witness source is the Gaussian adjoint of a bounded multiplier plus
the nonlinear first-chaos remainder. This identity is purely algebraic. -/
theorem witness_source (hA : ∀ x, (A x).IsHermitian) (x : E m) :
    witnessU A Db x - (jacobianField A x - multiplierField A x) =
      -(∑ r, (x r • (firstCoeff A r * cfc scalarB (A x)) - firstCoeff A r * Db r x)) -
        (7/25 : ℝ) • nonlinearPart A x := by
  have hh : jacobianField A x - multiplierField A x =
      A x * cfc scalarB (A x) - cfc scalarL (A x) :=
    Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.cfc_hazard_identity (hA x)
  rw [hh]
  unfold witnessU witnessF secondResidual firstGram nonlinearPart linearPart
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Finset.sum_sub_distrib,
    Matrix.mul_assoc]
  module

/-- Weak remainder witnesses use only the Gaussian weak derivative of b(A). -/
theorem weak_witnesses (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) (hdiv : WeakDivergence (nonlinearPart A) g) :
    WeakDivergence (fun x => witnessU A Db x - (jacobianField A x - multiplierField A x))
      (fun r x => witnessV A K g r x - K r x) := by
  let V : Fin m → E m → Mat m := fun r x => firstCoeff A r * cfc scalarB (A x)
  let F : E m → Mat m := fun x => ∑ r, (x r • V r x - firstCoeff A r * Db r x)
  have hb := hr.cfc_top smooth_scalarB.continuous
  obtain ⟨hFL, hFD⟩ := GaussianH1Duality.adjoint_const_matrix (firstCoeff A)
    hb hr.Db_memLp hr.Db_weak
  have hVL (r : Fin m) : SquareIntegrable (V r) := (hb.const_mul _).of_le le_top
  have hh := hFD.neg.sub_smul hdiv
    (show SquareIntegrable (fun x => -F x) from (show MatrixLp γ 2 F from hFL).neg)
    hr.Y_memLp (fun r => (show MatrixLp γ 2 (V r) from hVL r).neg) hg (7/25)
  have hs : (fun x => -F x - (7/25 : ℝ) • nonlinearPart A x) =
      (fun x => witnessU A Db x - (jacobianField A x - multiplierField A x)) := by
    funext x
    exact (witness_source hr.hermitian x).symm
  have hv : (fun r x => -V r x - (7/25 : ℝ) • g r x) =
      (fun r x => witnessV A K g r x - K r x) := by
    funext r x
    dsimp only [V, witnessV, derivativeResidual]
    module
  change WeakDivergence (fun x => -F x - (7/25 : ℝ) • nonlinearPart A x)
    (fun r x => -V r x - (7/25 : ℝ) • g r x) at hh
  rw [hs, hv] at hh
  exact hh

end Submission.Obl.Root.WeakRemainder
