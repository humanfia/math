import Submission.Obl.Entropy__hessian_spectral_surplus.Pointwise
import Submission.Obl.Entropy__hessian_spectral_surplus.Integration
import Submission.Obl.Entropy__hazard_secant_surplus
import Submission.Lib.EntropyRemainder.Interfaces
import Submission.Obl.Root.WeakSpectralChain

open MeasureTheory
open scoped BigOperators

namespace Submission.Obl.Root.WeakSpectralSurplus
open Submission.Obl.Entropy__hessian_spectral_surplus Submission.Lib.PairEstimate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The third tensor index may be rotated after an entrywise spectral chain rule. -/
lemma rotate_chain (U : Matrix n n ℝ) (H Z : n → Matrix n n ℝ) (d : n → n → ℝ)
    (h : ∀ r i j, (U.transpose*H r*U) i j=d i j*(U.transpose*Z r*U) i j) :
    ∀ r i j, rotateTensor U H r i j=d i j*rotateTensor U Z r i j := by
  intro r i j
  simp only [rotateTensor_entry,Finset.mul_sum,h]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The pointwise spectral surplus is an algebraic inequality for symmetric
third tensors and spectral chain rules. Classical derivatives are unnecessary. -/
theorem pointwise (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (H Z K : n → Matrix n n ℝ) (q k : ℝ → ℝ)
    (coeff surplus : ℝ → ℝ → ℝ)
    (hqpos : ∀ a, 0 < q a) (hqmono : Monotone q)
    (hBs : ∀ a b, coeff a b=coeff b a) (hBm : ∀ b, Monotone (fun a => coeff a b))
    (hc : ∀ a b, (q a*k a^2+q b*k b^2)*(dslope q a b)^2+
      2*q a*q b*(k a+k b)*dslope k a b*dslope q a b=
      (q a+q b)*coeff a b*(dslope q a b)^2)
    (hs : ∀ a b, 1-(dslope k a b)^2+surplus a b ≤
      (dslope q a b)^2*coeff a b/(q a*q b))
    (hH12 : ∀ r i j, H r i j=H i r j) (hH23 : ∀ r i j, H r i j=H r j i)
    (hchainH : ∀ r i j,
      ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*H r*hA.eigenvectorUnitary) i j=
        dslope q (hA.eigenvalues i) (hA.eigenvalues j)*
          ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*Z r*hA.eigenvectorUnitary) i j)
    (hchainK : ∀ r i j,
      ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*K r*hA.eigenvectorUnitary) i j=
        dslope k (hA.eigenvalues i) (hA.eigenvalues j)*
          ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*Z r*hA.eigenvectorUnitary) i j) :
    (∑ r, ∑ i, ∑ j, Z r i j^2)-(∑ r, ∑ i, ∑ j, K r i j^2)+
      (∑ r, ∑ i, ∑ j, surplus (hA.eigenvalues i) (hA.eigenvalues j)*
        ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*Z r*hA.eigenvectorUnitary) i j^2) ≤
      (∑ i, ∑ j, (cfc k A*cfc k A) i j*((cfc q A)⁻¹*H i*(cfc q A)⁻¹*H j).trace)+
        ∑ r, ∑ s, (cfc q A)⁻¹ r s*((K s*cfc k A+cfc k A*K s)*H r).trace := by
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  have hU : U*U.transpose=1 := eigenbasis_mul_transpose_self hA
  have hQ : U.transpose*cfc k A*U=Matrix.diagonal (fun i => k (hA.eigenvalues i)) :=
    cfc_in_eigenbasis hA k
  have hM : U.transpose*(cfc q A)⁻¹*U=Matrix.diagonal (fun i => (q (hA.eigenvalues i))⁻¹) :=
    cfc_inverse_in_eigenbasis hA q (fun a => (hqpos a).ne')
  have hQQ : U.transpose*(cfc k A*cfc k A)*U=Matrix.diagonal (fun i => k (hA.eigenvalues i)^2) := by
    rw [conjugate_mul _ _ _ hU,hQ,Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have ht := diagonal_multiplier_estimate hA.eigenvalues q k coeff surplus hqpos hqmono
    hBs hBm hc hs (rotateTensor U H) (rotateTensor U Z) (rotateTensor U K)
    (rotateTensor_symm_first U H hH12) (rotateTensor_symm_last U H hH23)
    (rotate_chain U H Z _ hchainH) (rotate_chain U K Z _ hchainK)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at ht
  rw [rotateTensor_energy U hU Z,rotateTensor_energy U hU K,
    rotateTensor_weighted_energy U hU Z] at ht
  rw [first_multiplier_rotation U _ _ H hU _ _ hQQ hM hH23,
    second_multiplier_rotation U _ _ H K hU _ _ hM hQ hH23]
  exact ht

open Submission.Lib.GaussianTransport Submission.Lib.EntropyRemainder in
/-- The accepted scalar secant theorem supplies the actual Gaussian surplus. -/
theorem gaussian_pointwise (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (H Z K : n → Matrix n n ℝ)
    (hH12 : ∀ r i j, H r i j=H i r j) (hH23 : ∀ r i j, H r i j=H r j i)
    (hchainH : ChainAt hA gaussianHazard Z H) (hchainK : ChainAt hA transportRatio Z K) :
    (∑ r, ∑ i, ∑ j, Z r i j^2)-(∑ r, ∑ i, ∑ j, K r i j^2)+
      (∑ r, ∑ i, ∑ j, separationWeight (hA.eigenvalues i) (hA.eigenvalues j)*
        ((hA.eigenvectorUnitary : Matrix n n ℝ).transpose*Z r*hA.eigenvectorUnitary) i j^2) ≤
      (∑ i, ∑ j, (cfc transportRatio A*cfc transportRatio A) i j*
        ((cfc gaussianHazard A)⁻¹*H i*(cfc gaussianHazard A)⁻¹*H j).trace)+
        ∑ r, ∑ s, (cfc gaussianHazard A)⁻¹ r s*
          ((K s*cfc transportRatio A+cfc transportRatio A*K s)*H r).trace := by
  apply pointwise A hA H Z K gaussianHazard transportRatio
    (secantMultiplier gaussianHazard transportRatio) separationWeight
    gaussianHazard_pos strictMono_gaussianHazard.monotone
    (fun a b => (Submission.Entropy.hazard_secant_surplus a b).1)
    (fun c a b hab => (Submission.Entropy.hazard_secant_surplus a b).2.1 hab c)
    (secantMultiplier_coefficient_identity strictMono_gaussianHazard.injective
      (fun a => (hasDerivAt_gaussianHazard a).deriv) (fun a => (gaussianGap_pos a).ne'))
    _ hH12 hH23 hchainH hchainK
  intro a b
  rw [dslope_eq_dividedDifference,dslope_eq_dividedDifference]
  exact (Submission.Entropy.hazard_secant_surplus a b).2.2

/-- Integration of the spectral inequality only requires an almost-everywhere
pointwise bound. -/
theorem integrate_ae {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {Z K : n → X → Matrix n n ℝ} {S R : X → ℝ}
    (hZ : ∀ r i j, MeasureTheory.MemLp (fun x => Z r x i j) 2 μ)
    (hK : ∀ r i j, MeasureTheory.MemLp (fun x => K r x i j) 2 μ)
    (hS : MeasureTheory.Integrable S μ) (hR : MeasureTheory.Integrable R μ)
    (hpoint : ∀ᵐ x ∂μ, (∑ r, ∑ i, ∑ j, Z r x i j^2)-
      (∑ r, ∑ i, ∑ j, K r x i j^2)+S x ≤ R x) :
    (∑ r, ∫ x, ∑ i, ∑ j, Z r x i j^2 ∂μ)-
      (∑ r, ∫ x, ∑ i, ∑ j, K r x i j^2 ∂μ)+(∫ x, S x ∂μ) ≤ ∫ x, R x ∂μ := by
  have hZi (r : n) := Submission.Lib.PairEstimate.integrable_squareSum (hZ r)
  have hKi (r : n) := Submission.Lib.PairEstimate.integrable_squareSum (hK r)
  have hZsum := MeasureTheory.integrable_finsetSum Finset.univ (fun r _ => hZi r)
  have hKsum := MeasureTheory.integrable_finsetSum Finset.univ (fun r _ => hKi r)
  have hh := MeasureTheory.integral_mono_ae ((hZsum.sub hKsum).add hS) hR hpoint
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  erw [MeasureTheory.integral_add (hZsum.sub hKsum) hS,
    MeasureTheory.integral_sub hZsum hKsum,
    MeasureTheory.integral_finsetSum _ (fun r _ => hZi r),
    MeasureTheory.integral_finsetSum _ (fun r _ => hKi r)] at hh
  exact hh

end Submission.Obl.Root.WeakSpectralSurplus
