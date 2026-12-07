import Submission.Obl.Root.WeakRemainderBudgets
import Submission.Obl.Root.WeakRemainderLp
import Submission.Obl.Root.MeasurableSeparation
import Submission.Obl.Entropy__integrated_two_eigenvalue.Interfaces
import Submission.Obl.Entropy__two_eigenvalue_compact_certificate
import Submission.Obl.Entropy__two_eigenvalue_negative_certificate
import Submission.Obl.Entropy__two_eigenvalue_positive_certificate
import Submission.Obl.Entropy__two_eigenvalue_secant_deduction
import Submission.Lib.PairEstimate.Integration

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Lib.EntropyTools (chaosQuadratic)
open Submission.Obl.Entropy__two_eigenvalue_matrix_bridge
  (rotate rotate_sub rotate_add rotate_smul rotate_nsmul rotate_right_cfc
    deltaK deltaB psi dividedDiff_eq_dslope matrixBudget matrixBudget_le)

variable {m : ℕ} {A : E m → Mat m} {Z K Db Df g : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

/-- The accepted scalar certificates give the pair estimate used by the weak
matrix argument, with no regularity assumptions on a matrix field. -/
theorem scalar_pair_estimate : (∀ a, 0 < scalarP a) ∧
    Submission.Obl.Entropy__integrated_two_eigenvalue.pairEstimate multiplier hazard := by
  open Submission.Obl.Entropy__integrated_two_eigenvalue in
  have hcompact : (∀ a : ℝ, -6 ≤ a → a ≤ 10 → scalarCertificate k q a) ∧
      logarithmicGaps q := Submission.Entropy.two_eigenvalue_compact_certificate
  open Submission.Obl.Entropy__integrated_two_eigenvalue in
  have hcert : ∀ a : ℝ, scalarCertificate k q a := by
    intro a
    by_cases hlo : a ≤ -6
    · exact Submission.Entropy.two_eigenvalue_negative_certificate a hlo
    by_cases hhi : 10 ≤ a
    · exact Submission.Entropy.two_eigenvalue_positive_certificate a hhi
    exact hcompact.1 a (le_of_not_ge hlo) (le_of_not_ge hhi)
  have hs := Submission.Entropy.two_eigenvalue_secant_deduction hcert hcompact.2
  exact ⟨fun a => (hcert a).1, hs.2.2.2⟩

/-- Apply the matrix pair inequality to weak derivative values at one point. -/
theorem pair_bound_at (hA : ∀ x, (A x).IsHermitian)
    (hZ : ∀ r x, (Z r x).IsHermitian) (hg : ∀ r x, (g r x).IsHermitian)
    (r : Fin m) (x : E m)
    (hK : HasSpectralDerivative (hA x) multiplier (Z r x) (K r x))
    (hDb : HasSpectralDerivative (hA x) scalarB (Z r x) (Db r x))
    (hDf : HasSpectralDerivative (hA x) scalarF (Z r x) (Df r x)) :
    matrixBudget scalarP (A x) (derivativeResidual A K r x)
        (secondResidual A Db r x) (mixedResidual A K Db Df g r x) (g r x) ≤
      (∑ i, ∑ j, chaosQuadratic ((Z r x - firstCoeff A r) i j)
        (g r x i j - (Z r x - firstCoeff A r) i j / 2)) +
      ∑ i, ∑ j, separationWeight ((hA x).eigenvalues i) ((hA x).eigenvalues j) *
        (rotate (hA x).eigenvectorUnitary (Z r x)) i j ^ 2 := by
  dsimp only [HasSpectralDerivative] at hK hDb hDf
  have hD (i j : Fin m) :
      rotate (hA x).eigenvectorUnitary (derivativeResidual A K r x) i j =
        rotate (hA x).eigenvectorUnitary (Z r x - firstCoeff A r) i j *
          scalarB ((hA x).eigenvalues j) +
        rotate (hA x).eigenvectorUnitary (Z r x) i j *
          deltaK multiplier ((hA x).eigenvalues i) ((hA x).eigenvalues j) := by
    simp only [derivativeResidual, rotate_sub, Matrix.sub_apply, rotate_right_cfc,
      hK, deltaK, dividedDiff_eq_dslope, scalarB]
    ring
  have hL (i j : Fin m) :
      rotate (hA x).eigenvectorUnitary (secondResidual A Db r x) i j =
        rotate (hA x).eigenvectorUnitary (Z r x - firstCoeff A r) i j *
          scalarL ((hA x).eigenvalues j) +
        rotate (hA x).eigenvectorUnitary (Z r x) i j *
          deltaB multiplier ((hA x).eigenvalues i) ((hA x).eigenvalues j) := by
    simp only [secondResidual, rotate_sub, Matrix.sub_apply, rotate_right_cfc,
      hDb, deltaB, dividedDiff_eq_dslope, scalarL, scalarB]
    ring
  apply matrixBudget_le scalarB scalarL scalarP
    (Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.scalarE multiplier)
    (deltaK multiplier) (deltaB multiplier) (psi multiplier) separationWeight
    scalar_pair_estimate.1 scalar_pair_estimate.2 (hA x) _ _ _ _ _ _
    ((hZ r x).sub (firstCoeff_isHermitian hA r)) (hg r x) (hZ r x) hD hL
  intro i j
  simp only [mixedResidual, rotate_sub, rotate_add, rotate_smul, rotate_nsmul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    rotate_right_cfc, hDf, hD, hL,
    Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.scalarE,
    psi, deltaK, deltaB, dividedDiff_eq_dslope]
  simp only [nsmul_eq_mul, Nat.cast_ofNat,
    show Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.scalarF multiplier = scalarF from rfl]
  dsimp only [scalarB, scalarL, scalarF,
    Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.scalarF]
  ring

/-- The two-eigenvalue residual bound needs only the weak spectral chain rules
and L2 derivatives. In particular, the parameter may be merely measurable. -/
theorem integrated_pair (hr : Regularity A K Db Df)
    (hZ : ∀ r, SquareIntegrable (Z r)) (hZs : ∀ r x, (Z r x).IsHermitian)
    (hchain : SpectralChain A hr.hermitian Z K Db Df)
    (hgs : ∀ r x, (g r x).IsHermitian) (hg : ∀ r, SquareIntegrable (g r)) :
    (∀ a, 0 < scalarP a) ∧
      residualBudget A K Db Df g ≤ chaosBudget A Z g + separationSurplus A hr.hermitian Z := by
  have hp := scalar_pair_estimate.1
  refine ⟨hp, ?_⟩
  have hG (r i j) : MemLp (fun x => (Z r x - firstCoeff A r) i j) 2 γ :=
    (hZ r i j).sub (memLp_const _)
  have hQ := Submission.Lib.PairEstimate.integrable_chaosSum hG hg
  obtain ⟨R, hR⟩ := hr.bounded
  have hlog : Continuous (fun a => Real.log (hazard a)) :=
    Submission.Lib.GaussianTransport.contDiff_gaussianHazard.continuous.log
      (fun a => (Submission.Lib.GaussianTransport.gaussianHazard_pos a).ne')
  have hsep (r : Fin m) := MeasurableSeparation.integrable_separation
    (μ := γ) (A := A) (Z := Z r) (v := fun a => Real.log (hazard a))
    hr.hermitian hr.measurable hR (hZ r) hlog
  have hS : Integrable (fun x => ∑ r, ∑ i, ∑ j,
      separationWeight ((hr.hermitian x).eigenvalues i) ((hr.hermitian x).eigenvalues j) *
        (rotate (hr.hermitian x).eigenvectorUnitary (Z r x)) i j ^ 2) γ :=
    integrable_finsetSum Finset.univ fun r _ => hsep r
  obtain ⟨hB, heq⟩ := hr.budget_integral hg hp
  have hbound : ∀ᵐ x ∂γ, budget A K Db Df g x ≤
      (∑ r, ∑ i, ∑ j, chaosQuadratic ((Z r x - firstCoeff A r) i j)
        (g r x i j - (Z r x - firstCoeff A r) i j / 2)) +
      ∑ r, ∑ i, ∑ j,
        separationWeight ((hr.hermitian x).eigenvalues i) ((hr.hermitian x).eigenvalues j) *
          (rotate (hr.hermitian x).eigenvectorUnitary (Z r x)) i j ^ 2 := by
    filter_upwards [hchain] with x hx
    rw [← Finset.sum_add_distrib]
    change (∑ r, matrixBudget scalarP (A x) (derivativeResidual A K r x)
      (secondResidual A Db r x) (mixedResidual A K Db Df g r x) (g r x)) ≤ _
    exact Finset.sum_le_sum fun r _ =>
      pair_bound_at hr.hermitian hZs hgs r x (hx r).1 (hx r).2.1 (hx r).2.2
  have hi := integral_mono_ae hB (hQ.add hS) hbound
  simp only [Pi.add_apply] at hi
  rw [integral_add hQ hS, heq] at hi
  exact hi

end Submission.Obl.Root.WeakRemainder
