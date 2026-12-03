import Submission.Obl.Root.TransportWeakEquation
import Submission.Obl.Root.RegularScore
import Submission.Obl.Root.GaussianWeakMapNormalization
import Submission.Obl.Root.MeasuredSpectralBounds
import Submission.Obl.Root.NormalizationBounds

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root
open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ} [Nonempty (Fin m)]
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ
local notation "e" => fun r : Fin m => (PiLp.single 2 r (1 : ℝ) : E)

lemma jacobian_inverse_memLp_top {J : E → Mat} (hJm : AEStronglyMeasurable J γ)
    {c L : ℝ} (hc : 0<c)
    (hJ : ∀ᵐ x ∂γ, (J x).PosDef ∧ c • (1 : Mat)≤J x ∧ ‖J x‖≤L) :
    (∀ i j, MemLp (fun x => J x i j) ⊤ γ) ∧
      (∀ i j, MemLp (fun x => (J x)⁻¹ i j) ⊤ γ) := by
  have hspec : ∀ᵐ x ∂γ, (J x).PosDef ∧ spectrum ℝ (J x) ⊆ Icc c L := by
    filter_upwards [hJ] with x hx
    refine ⟨hx.1,fun a ha => ⟨?_,?_⟩⟩
    · apply (algebraMap_le_iff_le_spectrum hx.1.isHermitian.isSelfAdjoint).mp
        (by simpa only [Algebra.algebraMap_eq_smul_one] using hx.2.1) a ha
    · exact (Real.le_norm_self a).trans ((spectrum.norm_le_norm_of_mem ha).trans hx.2.2)
  constructor
  · intro i j
    apply MemLp.of_bound
      ((continuous_apply j).comp_aestronglyMeasurable ((continuous_apply i).comp_aestronglyMeasurable hJm)) L
    filter_upwards [hJ] with x hx
    exact (matrix_entry_le_opNorm (J x) i j).trans hx.2.2
  · intro i j
    apply MemLp.of_bound (MeasuredSpectralBounds.memLp_inverse_entry hc hJm hspec i j).aestronglyMeasurable c⁻¹
    filter_upwards [hJ] with x hx
    exact (matrix_entry_le_opNorm (J x)⁻¹ i j).trans
      (NormalizationBounds.norm_inv_le_of_scalar_le hx.1 hc hx.2.1)

set_option synthInstance.maxHeartbeats 200000 in
lemma gaussian_logdet_of_regular_map
    {φ V : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : ConvexOn ℝ univ φ)
    (hV : Measurable V) {F : E → E} (hF : F=gradient φ) {J : E → Mat}
    (hJF : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    (hpos : ∀ᵐ x ∂γ, (J x).PosDef)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    (fun x => Real.log (J x).det) =ᵐ[γ]
      (fun x => V (F x)-‖x‖^2/2-(m:ℝ)*Real.log (2*Real.pi)/2) := by
  have hJeq : J =ᵐ[γ] coordinateJacobian (gradient φ) := by
    filter_upwards [hJF] with x hx
    ext i j
    rw [← hF,coordinateJacobian,hx.fderiv]
    exact (matrix_clm_basis_entry (J x) j i).symm
  have hpos' : ∀ᵐ x ∂γ, (coordinateJacobian (gradient φ) x).PosDef := by
    filter_upwards [hJeq,hpos] with x hx hp
    rwa [← hx]
  have he := GaussianWeakMapNormalization.ae_logdet_of_map hφ hcφ hV hpos' (by rwa [← hF])
  filter_upwards [he,hJeq] with x hx hj
  rw [hj,hx,← hF,Submission.Obl.Entropy__transport_covariance_completion.log_gaussianDensity]
  ring

/-- Every compatible weak Jacobian calculus for a regular Gaussian transport
satisfies the full twice differentiated equation. -/
theorem regular_weak_jacobian_equation
    {φ V : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : ConvexOn ℝ univ φ) (hV : Regular V)
    {F : E → E} {K : NNReal} (hF : LipschitzWith K F) (hFφ : F=gradient φ)
    {J : E → Mat} (C : WeakJacobianCalculus J)
    (hJm : AEStronglyMeasurable J γ)
    (hJF : ∀ᵐ x ∂γ, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J x)) x)
    {c L : ℝ} (hc : 0<c)
    (hJ : ∀ᵐ x ∂γ, (J x).PosDef ∧ c • (1 : Mat)≤J x ∧ ‖J x‖≤L)
    (hlaw : Measure.map F γ=volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))))
    (i j : Fin m) {z : E → ℝ} (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
    (∫ x, z x*(-(if i=j then 1 else 0)+
      (J x*Matrix.of (fun u v => fderiv ℝ (fderiv ℝ V) (F x) (e u) (e v))*J x) i j+
      ((J x)⁻¹*C.derivative i x*(J x)⁻¹*C.derivative j x).trace) ∂γ) =
      -(∑ r, ∑ s, ∫ x, fderiv ℝ z x (e s)*(J x)⁻¹ s r*C.derivative r x i j ∂γ) := by
  obtain ⟨_,B,hDV⟩ := regular_convex_lipschitz_differential hV
  obtain ⟨hJtop,hMtop⟩ := jacobian_inverse_memLp_top hJm hc hJ
  have hV2 : ContDiff ℝ 2 V := hV.1.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  exact transport_weak_jacobian_equation hF hV2 hDV C hJF (hJ.mono fun _ hx => hx.1)
    hJtop hMtop (gaussian_logdet_of_regular_map hφ hcφ hV.1.1.continuous.measurable hFφ hJF
      (hJ.mono fun _ hx => hx.1) hlaw) i j hz hzc

end Submission.Obl.Root
