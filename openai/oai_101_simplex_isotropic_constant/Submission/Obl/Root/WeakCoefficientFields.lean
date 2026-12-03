import Submission.Obl.Root.GaussianParameterWeakChain
import Submission.Obl.Root.WeakRemainderBudgets

open MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.WeakRemainder

open Submission.Lib.EntropyRemainder
open Submission.Lib.GaussianTransport
open GaussianMatrixSmooth WeakL2Derivative
open Submission.Obl.Entropy__c1_bounded_matrix_calculus

variable {m : ℕ}
local notation "Sym" => selfAdjoint (Mat m)
local notation "γ" => stdGaussian (E m)

/-- Directional compact-C1 differentiation gives the compact-smooth Gaussian
weak gradient used in the remainder interface. -/
theorem weakGradient_of_directional {f : E m → ℝ} {D : Fin m → E m → ℝ}
    (h : ∀ r, HasWeakDeriv f (D r) (PiLp.single 2 r (1 : ℝ))) :
    GaussianH1Duality.HasWeakGradient f D := by
  intro r z hz hzc
  simpa [EuclideanSpace.inner_single_right] using
    h r z (hz.of_le (by simp)) hzc

noncomputable def cfcDerivative (A : E m → Sym) (Z : Fin m → E m → Sym)
    (f : ℝ → ℝ) (r : Fin m) (x : E m) : Mat m :=
  spectralDerivative (A x).property f (Z r x : Mat m)

lemma cfcDerivative_spectral (A : E m → Sym) (Z : Fin m → E m → Sym)
    (f : ℝ → ℝ) (r : Fin m) (x : E m) :
    HasSpectralDerivative (A x).property f (Z r x : Mat m) (cfcDerivative A Z f r x) := by
  intro i j
  simpa only [cfcDerivative, Submission.Obl.Entropy__two_eigenvalue_matrix_bridge.rotate,
    Unitary.conjStarAlgAut_symm_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    spectralDerivative_eigenbasis (A x).property f (Z r x : Mat m) i j

lemma cfcDerivative_hermitian (A : E m → Sym) (Z : Fin m → E m → Sym)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hF : ContDiff ℝ ∞ (selfAdjointCFC (ι := Fin m) f)) (r : Fin m) (x : E m) :
    (cfcDerivative A Z f r x).IsHermitian := by
  rw [cfcDerivative, ← fderiv_selfAdjointCFC_coe hf (hF.of_le (by simp))]
  exact (fderiv ℝ (selfAdjointCFC f) (A x) (Z r x)).property

lemma smooth_multiplier_matrix : ContDiff ℝ ∞ (selfAdjointCFC (ι := Fin m) multiplier) :=
  contDiff_selfAdjoint_transportRatio

lemma smooth_b_matrix : ContDiff ℝ ∞ (selfAdjointCFC (ι := Fin m) scalarB) := by
  have he : scalarB = transportSlope := Submission.Obl.Entropy__gaussian_exact_remainder_expansion.b_eq
  rw [he]
  exact contDiff_selfAdjoint_transportSlope

lemma smooth_f_matrix : ContDiff ℝ ∞ (selfAdjointCFC (ι := Fin m) scalarF) :=
  contDiff_selfAdjoint_entropyF

/-- Intrinsic weak chain calculus supplies all derivative fields required by
both the noncommuting assembly and the two-eigenvalue estimate. -/
theorem fields_of_smooth_chain (A : E m → Sym) (Z : Fin m → E m → Sym)
    {S : Set Sym}
    (hchain : ∀ r, HasSmoothWeakChain A (Z r) S (PiLp.single 2 r (1 : ℝ)))
    (hAm : ∀ i j, Measurable (fun x => (A x : Mat m) i j))
    (hAb : ∃ R : ℝ, ∀ᵐ x ∂γ, ∀ i j, |(A x : Mat m) i j| ≤ R) :
    Regularity (fun x => (A x : Mat m)) (cfcDerivative A Z multiplier)
      (cfcDerivative A Z scalarB) (cfcDerivative A Z scalarF) ∧
    (∀ r, SquareIntegrable (fun x => (Z r x : Mat m))) ∧
    (∀ i j, GaussianH1Duality.HasWeakGradient (fun x => (A x : Mat m) i j)
      (fun r x => (Z r x : Mat m) i j)) ∧
    SpectralChain (fun x => (A x : Mat m)) (fun x => (A x).property)
      (fun r x => (Z r x : Mat m)) (cfcDerivative A Z multiplier)
      (cfcDerivative A Z scalarB) (cfcDerivative A Z scalarF) := by
  have hk : Differentiable ℝ multiplier :=
    Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.smooth_scalarK.differentiable (by simp)
  have hb : Differentiable ℝ scalarB :=
    Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.smooth_scalarB.differentiable (by simp)
  have hf : Differentiable ℝ scalarF :=
    Submission.Obl.Entropy__gaussian_weak_remainder_witnesses.smooth_scalarF.differentiable (by simp)
  have hK (r i j) := (hchain r).cfc_entry hk smooth_multiplier_matrix i j
  have hDb (r i j) := (hchain r).cfc_entry hb smooth_b_matrix i j
  have hDf (r i j) := (hchain r).cfc_entry hf smooth_f_matrix i j
  refine ⟨{
    hermitian := fun x => (A x).property
    measurable := hAm
    bounded := hAb
    K_memLp := fun r i j => (hK r i j).1
    Db_memLp := fun r i j => (hDb r i j).1
    Df_memLp := fun r i j => (hDf r i j).1
    K_hermitian := cfcDerivative_hermitian A Z hk smooth_multiplier_matrix
    K_weak := fun i j => weakGradient_of_directional (fun r => (hK r i j).2)
    Db_weak := fun i j => weakGradient_of_directional (fun r => (hDb r i j).2)
    Df_weak := fun i j => weakGradient_of_directional (fun r => (hDf r i j).2) }, ?_, ?_, ?_⟩
  · intro r i j
    exact ((hchain r).linear (symEntry i j)).1
  · intro i j
    exact weakGradient_of_directional (fun r => ((hchain r).linear (symEntry i j)).2)
  · filter_upwards [] with x
    intro r
    exact ⟨cfcDerivative_spectral A Z multiplier r x,
      cfcDerivative_spectral A Z scalarB r x, cfcDerivative_spectral A Z scalarF r x⟩

/-- Transfer the intrinsic chain to any everywhere Hermitian representative
of the same measurable parameter, preserving the chosen derivative Z. -/
theorem fields_of_ae_smooth_chain {A : E m → Mat m}
    (hA : ∀ x, (A x).IsHermitian) (A₀ : E m → Sym) (Z : Fin m → E m → Sym)
    {S : Set Sym}
    (hchain : ∀ r, HasSmoothWeakChain A₀ (Z r) S (PiLp.single 2 r (1 : ℝ)))
    (heq : ∀ᵐ x ∂γ, (A₀ x : Mat m) = A x)
    (hAm : ∀ i j, Measurable (fun x => A x i j))
    (hAb : ∃ R : ℝ, ∀ᵐ x ∂γ, ∀ i j, |A x i j| ≤ R) :
    ∃ K Db Df : Fin m → E m → Mat m,
      Regularity A K Db Df ∧
      (∀ r, SquareIntegrable (fun x => (Z r x : Mat m))) ∧
      (∀ i j, GaussianH1Duality.HasWeakGradient (fun x => A x i j)
        (fun r x => (Z r x : Mat m) i j)) ∧
      SpectralChain A hA (fun r x => (Z r x : Mat m)) K Db Df := by
  let A₁ : E m → Sym := fun x => ⟨A x, hA x⟩
  have he : A₀ =ᵐ[γ] A₁ := heq.mono fun x hx => Subtype.ext hx
  have hc (r) : HasSmoothWeakChain A₁ (Z r) S (PiLp.single 2 r (1 : ℝ)) := by
    intro Φ hΦ
    obtain ⟨hL, hw⟩ := hchain r Φ hΦ
    have hd : (fun x => fderiv ℝ Φ (A₀ x) (Z r x)) =ᵐ[γ]
        (fun x => fderiv ℝ Φ (A₁ x) (Z r x)) := he.mono fun x hx => congrArg (fun M => fderiv ℝ Φ M (Z r x)) hx
    exact ⟨hL.ae_eq hd, hw.congr_ae (he.mono fun x hx => congrArg Φ hx) hd⟩
  exact ⟨cfcDerivative A₁ Z multiplier, cfcDerivative A₁ Z scalarB,
    cfcDerivative A₁ Z scalarF, fields_of_smooth_chain A₁ Z hc hAm hAb⟩

end Submission.Obl.Root.WeakRemainder
