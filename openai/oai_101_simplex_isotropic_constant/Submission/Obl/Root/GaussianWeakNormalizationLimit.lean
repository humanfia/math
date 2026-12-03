import Submission.Obl.Root.GaussianWeakJacobianLimit
import Submission.Obl.Root.MeasuredLogDetConvergence
import Submission.Obl.Root.MeasuredSpectralBounds

/-! Continuity of transport normalization with only Lipschitz maps and measurable
almost-everywhere Jacobians. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianWeakNormalizationLimit

variable {m : ℕ} {α : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- Pointwise map convergence and integrated Monge-Ampere convergence force
strong L2 convergence of uniformly elliptic a.e. Jacobians. -/
theorem jacobian_LTwo_tendsto {l : Filter α} [l.IsCountablyGenerated]
    {F : α → E → E} {G : E → E} {K : NNReal}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x)))
    {J : α → E → Mat} {A : E → Mat}
    (hJF : ∀ n, ∀ᵐ x ∂γ, ∀ i j, J n x i j=(fderiv ℝ (F n) x (PiLp.single 2 j (1:ℝ))) i)
    (hAG : ∀ᵐ x ∂γ, ∀ i j, A x i j=(fderiv ℝ G x (PiLp.single 2 j (1:ℝ))) i)
    {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (J n x).PosDef ∧ spectrum ℝ (J n x) ⊆ Set.Icc a b)
    (hA : ∀ᵐ x ∂γ, (A x).PosDef ∧ spectrum ℝ (A x) ⊆ Set.Icc a b)
    (hlog : Tendsto (fun n => ∫ x, Real.log (J n x).det ∂γ) l
      (𝓝 (∫ x, Real.log (A x).det ∂γ))) :
    Tendsto (fun n => ∫ x, frobSq (J n x-A x) ∂γ) l (𝓝 0) := by
  have hJl (n i j) := GaussianWeakJacobianLimit.memLp_jacobian_entry (hF n) (hJF n) i j
  have hAl (i j) := GaussianWeakJacobianLimit.memLp_jacobian_entry hG hAG i j
  have hJm (n) : AEStronglyMeasurable (J n) γ := by
    have hh : MemLp (fun x => matrixVector (J n x)) 2 γ :=
      MemLp.of_eval_piLp fun p => hJl n p.1 p.2
    exact continuous_matrixOfVector.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hAm : AEStronglyMeasurable A γ := by
    have hh : MemLp (fun x => matrixVector (A x)) 2 γ :=
      MemLp.of_eval_piLp fun p => hAl p.1 p.2
    exact continuous_matrixOfVector.comp_aestronglyMeasurable hh.aestronglyMeasurable
  have hInv (i j) := MeasuredSpectralBounds.memLp_inverse_entry ha hAm hA i j
  have hi {B : E → Mat} (hB : ∀ i j, MemLp (fun x => B x i j) 2 γ) :
      Integrable (fun x => ((A x)⁻¹*B x).trace) γ := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => (hInv i j).integrable_mul (hB j i)))
  have htrace : ∀ᵐ x ∂γ, (A x).trace ≤ b*(m:ℝ) := by
    filter_upwards [hA] with x hx
    simpa only [Fintype.card_fin] using
      (trace_bounds_of_spectral_interval hx.1 ha hb
        (matrix_order_bounds_of_spectrum hx.1.isHermitian hx.2).1
        (matrix_order_bounds_of_spectrum hx.1.isHermitian hx.2).2
        (matrix_order_bounds_of_spectrum hx.1.isHermitian hx.2).2).1
  have hrel (n) : ∀ᵐ x ∂γ, ((A x)⁻¹*J n x).trace ≤ (b/a)*(m:ℝ) := by
    filter_upwards [hA,hJ n] with x hx hy
    simpa only [Fintype.card_fin] using
      (trace_bounds_of_spectral_interval hx.1 ha hb
        (matrix_order_bounds_of_spectrum hx.1.isHermitian hx.2).1
        (matrix_order_bounds_of_spectrum hx.1.isHermitian hx.2).2
        (matrix_order_bounds_of_spectrum hy.1.isHermitian hy.2).2).2
  have hweak : Tendsto (fun n => ∫ x, ((A x)⁻¹*(J n x-A x)).trace ∂γ) l (𝓝 0) := by
    have hh := GaussianWeakJacobianLimit.trace_tendsto hF hG hlim hJF hAG hInv
    have he (n) : (∫ x, ((A x)⁻¹*(J n x-A x)).trace ∂γ)=
        (∫ x, ((A x)⁻¹*J n x).trace ∂γ)-(∫ x, ((A x)⁻¹*A x).trace ∂γ) := by
      simp only [Matrix.mul_sub,Matrix.trace_sub]
      exact integral_sub (hi (hJl n)) (hi hAl)
    simp_rw [he]
    simpa only [sub_self] using hh.sub_const (∫ x, ((A x)⁻¹*A x).trace ∂γ)
  exact (MeasuredLogDetConvergence.integral_frobSq_tendsto_zero_of_weak_logdet
    (hA.mono fun x hx => hx.1) (fun n => (hJ n).mono fun x hx => hx.1) hAm hJm htrace hrel
    (fun n => hi (fun i j => (hJl n i j).sub (hAl i j)))
    (MeasuredSpectralBounds.integrable_log_det ha hb hAm hA)
    (fun n => MeasuredSpectralBounds.integrable_log_det ha hb (hJm n) (hJ n)) hweak hlog).2

/-- The inverse-hazard normalization expectation is continuous for uniformly
elliptic Lipschitz transports. No continuous second derivative is assumed. -/
theorem normalization_tendsto {l : Filter α} [l.IsCountablyGenerated]
    {F : α → E → E} {G : E → E} {K : NNReal}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x)))
    {J : α → E → Mat} {A : E → Mat}
    (hJF : ∀ n, ∀ᵐ x ∂γ, ∀ i j, J n x i j=(fderiv ℝ (F n) x (PiLp.single 2 j (1:ℝ))) i)
    (hAG : ∀ᵐ x ∂γ, ∀ i j, A x i j=(fderiv ℝ G x (PiLp.single 2 j (1:ℝ))) i)
    {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (J n x).PosDef ∧ spectrum ℝ (J n x) ⊆ Set.Icc a b)
    (hA : ∀ᵐ x ∂γ, (A x).PosDef ∧ spectrum ℝ (A x) ⊆ Set.Icc a b)
    (hlog : Tendsto (fun n => ∫ x, Real.log (J n x).det ∂γ) l
      (𝓝 (∫ x, Real.log (A x).det ∂γ))) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (J n x) ∂γ) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (A x) ∂γ)) := by
  apply MeasuredSpectralExpectation.cfc_tendsto
    (Submission.Lib.GaussianTransport.continuousOn_inverseGaussianHazard.mono
      (fun t ht => ha.trans_le ht.1))
    (fun n i j => GaussianWeakJacobianLimit.memLp_jacobian_entry (hF n) (hJF n) i j)
    (fun i j => GaussianWeakJacobianLimit.memLp_jacobian_entry hG hAG i j)
    (fun n => (hJ n).mono fun x hx => ⟨hx.1.isHermitian,hx.2⟩)
    (hA.mono fun x hx => ⟨hx.1.isHermitian,hx.2⟩)
  exact jacobian_LTwo_tendsto hF hG hlim hJF hAG ha hb hJ hA hlog

end Submission.Obl.Root.GaussianWeakNormalizationLimit
