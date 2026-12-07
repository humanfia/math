import Submission.Obl.Root.GaussianWeakNormalizationLimit
import Submission.Obl.Root.LocallyUniformComposition

/-! The a.e. transport equation supplies the log-determinant limit needed for
normalization continuity; local uniform convergence of potentials suffices. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianNormalizationEquation

variable {m : ℕ} {α : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

lemma logdet_integral_tendsto_of_ae_eq {l : Filter α} [l.IsCountablyGenerated]
    {J : α → E → Mat} {A : E → Mat} {W : α → E → ℝ} {w : E → ℝ}
    {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (J n x).PosDef ∧ spectrum ℝ (J n x) ⊆ Set.Icc a b)
    (hWm : ∀ n, AEStronglyMeasurable (W n) γ)
    (hWeq : ∀ n, ∀ᵐ x ∂γ, Real.log (J n x).det=W n x)
    (hweq : ∀ᵐ x ∂γ, Real.log (A x).det=w x)
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun n => W n x) l (𝓝 (w x))) :
    Tendsto (fun n => ∫ x, Real.log (J n x).det ∂γ) l
      (𝓝 (∫ x, Real.log (A x).det ∂γ)) := by
  have hbound (n) : ∀ᵐ x ∂γ, ‖W n x‖ ≤ (b+a⁻¹)*(m:ℝ) := by
    filter_upwards [hJ n,hWeq n] with x hx he
    rw [← he,Real.norm_eq_abs]
    simpa only [Fintype.card_fin] using MeasuredSpectralBounds.abs_log_det_le hx.1 ha hb hx.2
  have hh := tendsto_integral_filter_of_dominated_convergence
    (fun _ : E => (b+a⁻¹)*(m:ℝ)) (Eventually.of_forall hWm)
    (Eventually.of_forall hbound) (integrable_const _) hlim
  have he (n) := integral_congr_ae (hWeq n)
  have heA := integral_congr_ae hweq
  simpa only [he,heA] using hh

/-- Uniformly elliptic Lipschitz transports have continuous inverse-hazard mean
when their maps converge pointwise and target potentials converge locally uniformly. -/
theorem normalization_tendsto_of_transport_equation
    {l : Filter α} [l.IsCountablyGenerated]
    {F : α → E → E} {G : E → E} {K : NNReal}
    (hF : ∀ n, LipschitzWith K (F n)) (hG : LipschitzWith K G)
    (hlim : ∀ x, Tendsto (fun n => F n x) l (𝓝 (G x)))
    {J : α → E → Mat} {A : E → Mat}
    (hJF : ∀ n, ∀ᵐ x ∂γ, ∀ i j, J n x i j=(fderiv ℝ (F n) x (PiLp.single 2 j (1:ℝ))) i)
    (hAG : ∀ᵐ x ∂γ, ∀ i j, A x i j=(fderiv ℝ G x (PiLp.single 2 j (1:ℝ))) i)
    {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (J n x).PosDef ∧ spectrum ℝ (J n x) ⊆ Set.Icc a b)
    (hA : ∀ᵐ x ∂γ, (A x).PosDef ∧ spectrum ℝ (A x) ⊆ Set.Icc a b)
    {U V : E → ℝ} {Vn : α → E → ℝ}
    (hU : Measurable U) (hVn : ∀ n, Measurable (Vn n)) (hV : Continuous V)
    (hVlim : TendstoLocallyUniformly Vn V l)
    (hMA : ∀ n, ∀ᵐ x ∂γ, Real.log (J n x).det=Vn n (F n x)-U x)
    (hMAlim : ∀ᵐ x ∂γ, Real.log (A x).det=V (G x)-U x) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (J n x) ∂γ) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (A x) ∂γ)) := by
  apply GaussianWeakNormalizationLimit.normalization_tendsto hF hG hlim hJF hAG ha hb hJ hA
  apply logdet_integral_tendsto_of_ae_eq ha hb hJ
    (fun n => ((hVn n).comp (hF n).continuous.measurable |>.sub hU).aestronglyMeasurable) hMA hMAlim
  exact Eventually.of_forall fun x =>
    (((locallyUniform_iff_joint hV).1 hVlim (G x)).comp
      (tendsto_id.prodMk (hlim x))).sub_const (U x)

end Submission.Obl.Root.GaussianNormalizationEquation
