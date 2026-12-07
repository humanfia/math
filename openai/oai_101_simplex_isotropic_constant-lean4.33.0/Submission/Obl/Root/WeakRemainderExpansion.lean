import Submission.Obl.Root.WeakRemainderWitness
import Submission.Obl.Root.GaussianWeakTrace
import Submission.Obl.Root.WeakChaosScalar
import Submission.Obl.Entropy__gaussian_exact_remainder_expansion.GaussianFirst

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Obl.Entropy__gaussian_weak_remainder_witnesses (MatrixLp smooth_scalarK smooth_scalarF)

variable {m : ℕ} {A : E m → Mat m} {K Db Df g : Fin m → E m → Mat m}
local notation "γ" => stdGaussian (E m)

noncomputable def firstDefect (A : E m → Mat m) (Df : Fin m → E m → Mat m)
    (x : E m) : ℝ :=
  Matrix.trace (dualT (firstGram A) * ((A x - nonlinearPart A x) * cfc scalarF (A x) -
    ∑ r, firstCoeff A r * Df r x))

noncomputable def secondDefect (A : E m → Mat m) (K g : Fin m → E m → Mat m)
    (x : E m) : ℝ :=
  Matrix.trace (dualT (firstGram A) * nonlinearPart A x * cfc multiplier (A x)) -
    Matrix.trace (dualT (firstGram A) * ∑ r, K r x * g r x)

/-- The accepted noncommutative algebra applies to arbitrary derivative
matrices. No differentiability enters the pointwise expansion. -/
theorem expansion_with_defects (hA : ∀ x, (A x).IsHermitian)
    (hK : ∀ r x, (K r x).IsHermitian) (hg : ∀ r x, (g r x).IsHermitian) (x : E m) :
    Matrix.trace (dualT (firstGram A) * covarianceRemainder A K x) +
      Matrix.trace ((witnessU A Db x).transpose * dualS (firstGram A) * witnessU A Db x) +
      (∑ r, Matrix.trace ((witnessV A K g r x).transpose * dualS (firstGram A) * witnessV A K g r x)) =
    Matrix.trace (dualT (firstGram A)) + (core A K Db Df g x + commutator A K g x) +
      firstDefect A Df x + (3/2 : ℝ) * secondDefect A K g x := by
  obtain ⟨hS, hT, hSM, hMSM⟩ :=
    Submission.Obl.Entropy__gaussian_exact_remainder_expansion.resolvent_relations hA
  obtain ⟨he, hp, hh⟩ :=
    Submission.Obl.Entropy__gaussian_exact_remainder_expansion.cfc_scalar_identities (A x) (hA x)
  have ht := Submission.Obl.Entropy__gaussian_exact_remainder_expansion.pointwise_expansion
    (A x) (nonlinearPart A x) (cfc tailPotential (A x)) (cfc multiplier (A x))
    (cfc scalarB (A x)) (cfc scalarL (A x)) (cfc scalarF (A x))
    (cfc (deriv scalarF) (A x)) (cfc scalarP (A x)) (cfc scalarH (A x))
    (firstGram A) (dualS (firstGram A)) (dualT (firstGram A)) (dualH (firstGram A))
    (witnessF A Db x) (fun r => K r x) (firstCoeff A)
    (fun r => derivativeResidual A K r x) (fun r => secondResidual A Db r x)
    (fun r => Df r x) (fun r => mixedResidual A K Db Df g r x) (fun r => g r x)
    (fun r => witnessV A K g r x) (fun r => witnessW A K g r x)
    hT hS (firstGram_posSemidef hA).isHermitian (cfc_predicate scalarB (A x))
    (cfc_predicate scalarL (A x)) (fun r => hK r x) (firstCoeff_isHermitian hA)
    (fun r => hg r x) (fun r => by simp only [derivativeResidual, add_sub_cancel]) rfl
    (by simp only [dualH, Matrix.neg_mul]) hSM
    (by
      change (firstGram A - 1) * dualS (firstGram A) * (firstGram A - 1) =
        (40/3 : ℝ) • (-(dualT (firstGram A)) * (firstGram A - 1)) at hMSM
      rw [hMSM]
      simp only [dualH, Matrix.neg_mul]) he hp hh rfl
    (fun r => rfl) (fun r => rfl)
  simpa only [covarianceRemainder, witnessU, core, commutator, firstDefect, secondDefect,
    two_smul] using ht

theorem Regularity.firstDefect_integrable (hr : Regularity A K Db Df) :
    Integrable (firstDefect A Df) γ := by
  have hp := (hr.A_memLp.sub hr.Y_memLp).mul (t := 1)
    ((hr.cfc_top smooth_scalarF.continuous).of_le (show (2 : ENNReal) ≤ ⊤ from le_top))
  have hd := (MatrixLp.sum fun r => (show MatrixLp γ 2 (Df r) from hr.Df_memLp r).const_mul
    (firstCoeff A r)).of_le (show (1 : ENNReal) ≤ 2 by norm_num)
  exact ((hp.sub hd).const_mul (dualT (firstGram A))).integrable_trace

theorem Regularity.secondDefect_integrable (hr : Regularity A K Db Df)
    (hg : ∀ r, SquareIntegrable (g r)) : Integrable (secondDefect A K g) γ :=
  (((hr.Y_memLp.const_mul (dualT (firstGram A))).mul
    ((hr.cfc_top smooth_scalarK.continuous).of_le (show (2 : ENNReal) ≤ ⊤ from le_top))).integrable_trace).sub
    ((MatrixLp.sum fun r => (show MatrixLp γ 2 (K r) from hr.K_memLp r).mul
      (show MatrixLp γ 2 (g r) from hg r)).const_mul (dualT (firstGram A))).integrable_trace

/-- The linear first-chaos defect vanishes by the weak Gaussian derivative
mean identity, applied to the bounded matrix multiplier f₀(A). -/
theorem firstDefect_zero (hr : Regularity A K Db Df) :
    (∫ x, firstDefect A Df x ∂γ) = 0 := by
  let C := fun x => cfc scalarF (A x)
  let Q := fun r x => x r • C x - Df r x
  have hC : MatrixLp γ ⊤ C := hr.cfc_top smooth_scalarF.continuous
  have hQ (r) : MatrixLp γ 1 (Q r) := by
    intro i j
    exact ((GaussianH1Duality.coordinate_mul_memLp (hC i j) r).sub (hr.Df_memLp r i j)).mono_exponent
      (by norm_num)
  have hz (r i j : Fin m) : (∫ x, Q r x i j ∂γ) = 0 := by
    have hcL := (hC i j).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)
    have hcoef := GaussianH1Duality.gradient_coefficients hcL (fun s => hr.Df_memLp s i j)
      (GaussianH1Duality.coordinate_mul_memLp (hC i j)) (hr.Df_weak i j)
    have hmean := WeakChaosScalar.derivative_mean hcL (fun s => hr.Df_memLp s i j) hcoef r
    change (∫ x, Df r x i j ∂γ) = ∫ x, x r * C x i j ∂γ at hmean
    change (∫ x, x r * C x i j - Df r x i j ∂γ) = 0
    erw [integral_sub ((GaussianH1Duality.coordinate_mul_memLp (hC i j) r).integrable
      (by norm_num)) ((hr.Df_memLp r i j).integrable (by norm_num)), hmean, sub_self]
  have he (x : E m) : firstDefect A Df x =
      ∑ r, Matrix.trace (dualT (firstGram A) * firstCoeff A r * Q r x) := by
    have hfield : (A x - nonlinearPart A x) * C x - (∑ r, firstCoeff A r * Df r x) =
        ∑ r, firstCoeff A r * Q r x := by
      simp only [nonlinearPart, linearPart, sub_sub_cancel, Matrix.sum_mul,
        Matrix.smul_mul, Q, Matrix.mul_sub, Matrix.mul_smul, Finset.sum_sub_distrib]
    unfold firstDefect
    change Matrix.trace (dualT (firstGram A) * ((A x - nonlinearPart A x) * C x - _)) = _
    rw [hfield]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_assoc]
  rw [funext he]
  rw [integral_finsetSum _ (fun r _ => ((hQ r).const_mul
    (dualT (firstGram A) * firstCoeff A r)).integrable_trace)]
  apply Finset.sum_eq_zero
  intro r _
  exact Submission.Obl.Entropy__gaussian_exact_remainder_expansion.integral_trace_left_zero
    (hQ r) (hz r) _

/-- The second defect vanishes by full weak H1 trace testing. -/
theorem secondDefect_zero (hr : Regularity A K Db Df)
    (hgs : ∀ r x, (g r x).IsHermitian) (hg : ∀ r, SquareIntegrable (g r))
    (hdiv : WeakDivergence (nonlinearPart A) g) :
    (∫ x, secondDefect A K g x ∂γ) = 0 := by
  let T := dualT (firstGram A)
  have hT : T.IsHermitian := (dualS_posDef (firstGram_posSemidef hr.hermitian)).isHermitian.sub
    Matrix.isHermitian_one
  have hk := hr.cfc_top smooth_scalarK.continuous
  have htest := GaussianH1Duality.weighted_trace_testing hr.Y_memLp hg hk hr.K_memLp
    hdiv hr.K_weak T
  have hleft : Integrable (fun x => Matrix.trace (T * nonlinearPart A x * cfc multiplier (A x))) γ :=
    ((hr.Y_memLp.const_mul T).mul (hk.of_le (show (2 : ENNReal) ≤ ⊤ from le_top))).integrable_trace
  have hright : Integrable (fun x => Matrix.trace (T * ∑ r, K r x * g r x)) γ :=
    ((MatrixLp.sum fun r => (show MatrixLp γ 2 (K r) from hr.K_memLp r).mul
      (show MatrixLp γ 2 (g r) from hg r)).const_mul T).integrable_trace
  have hreorder : (∫ x, Matrix.trace (T * ∑ r, K r x * g r x) ∂γ) =
      ∑ r, ∫ x, Matrix.trace (T * g r x * K r x) ∂γ := by
    simp only [Matrix.mul_sum, Matrix.trace_sum, ← Matrix.mul_assoc]
    rw [integral_finsetSum _ (fun r _ =>
      (((show MatrixLp γ 2 (K r) from hr.K_memLp r).const_mul T).mul
        (show MatrixLp γ 2 (g r) from hg r)).integrable_trace)]
    apply Finset.sum_congr rfl
    intro r _
    apply integral_congr_ae
    filter_upwards [] with x
    have hKt : (K r x).transpose = K r x := by simpa using (hr.K_hermitian r x).eq
    have hgt : (g r x).transpose = g r x := by simpa using (hgs r x).eq
    simpa only [hKt, hgt] using Submission.Lib.MatrixEntropy.trace_cross_transpose hT (K r x) (g r x)
  change (∫ x, Matrix.trace (T * nonlinearPart A x * cfc multiplier (A x)) -
    Matrix.trace (T * ∑ r, K r x * g r x) ∂γ) = 0
  rw [integral_sub hleft hright, hreorder]
  exact sub_eq_zero.mpr htest

/-- Exact Gaussian remainder expansion under weak H1 regularity. -/
theorem exact_expansion (hr : Regularity A K Db Df)
    (hgs : ∀ r x, (g r x).IsHermitian) (hg : ∀ r, SquareIntegrable (g r))
    (hdiv : WeakDivergence (nonlinearPart A) g) :
    Integrable (fun x => core A K Db Df g x + commutator A K g x) γ ∧
      expectation (fun x => Matrix.trace (dualT (firstGram A) * covarianceRemainder A K x)) +
        weightedEnergy (dualS (firstGram A)) (witnessU A Db) +
        (∑ r, weightedEnergy (dualS (firstGram A)) (witnessV A K g r)) =
      Matrix.trace (dualT (firstGram A)) +
        expectation (fun x => core A K Db Df g x + commutator A K g x) := by
  have he := (hr.covarianceRemainder_memLp.const_mul (dualT (firstGram A))).integrable_trace
  have hu := ((hr.U_memLp.transpose.mul_const (dualS (firstGram A))).mul hr.U_memLp).integrable_trace
  have hv (r) := (((hr.V_memLp hg r).transpose.mul_const (dualS (firstGram A))).mul
    (hr.V_memLp hg r)).integrable_trace
  have h₁ := hr.firstDefect_integrable
  have h₂ := hr.secondDefect_integrable hg
  have hpoint := expansion_with_defects (Db := Db) (Df := Df) hr.hermitian hr.K_hermitian hgs
  refine ⟨?_, ?_⟩
  · have hvsum := integrable_finsetSum Finset.univ (fun (r : Fin m) _ => hv r)
    have hh := ((((he.add hu).add hvsum).sub
      (integrable_const (Matrix.trace (dualT (firstGram A))))).sub h₁).sub (h₂.const_mul (3/2))
    convert hh using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith only [hpoint x]
  · exact Submission.Obl.Entropy__gaussian_exact_remainder_expansion.integrate_expansion
      (Matrix.trace (dualT (firstGram A))) he hu hv h₁ h₂ (firstDefect_zero hr)
      (secondDefect_zero hr hgs hg hdiv) hpoint

end Submission.Obl.Root.WeakRemainder
