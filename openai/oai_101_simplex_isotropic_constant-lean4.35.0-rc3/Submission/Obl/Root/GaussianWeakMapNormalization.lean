import Submission.Obl.Root.GaussianNormalizationEquation
import Submission.Obl.Root.ConvexHessianEquation
import Submission.Obl.Root.WeakJacobianLimit
import Submission.Obl.Entropy__transport_covariance_completion.ChangeVariables
import Submission.Obl.Entropy__transport_covariance_completion.Injective

/-! Normalization continuity from exact convex-gradient transport laws, with
C1 potentials and a.e. uniformly elliptic Hessians. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.GaussianWeakMapNormalization

open Submission.Obl.Entropy__transport_covariance_completion

variable {m : ℕ} {α : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- The weak Hessian equation is the usual a.e. Jacobian equation once the
convex potential is differentiable everywhere. -/
theorem ae_logdet_of_map {φ V : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : ConvexOn ℝ univ φ) (hV : Measurable V)
    (hpos : ∀ᵐ x ∂γ, (coordinateJacobian (gradient φ) x).PosDef)
    (hlaw : Measure.map (gradient φ) γ=
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∀ᵐ x ∂γ, Real.log (coordinateJacobian (gradient φ) x).det=
      V (gradient φ x)+Real.log (gaussianDensity x) := by
  let U : E → ℝ := fun x => -Real.log (gaussianDensity x)
  have hU : Measurable U := (Real.measurable_log.comp (continuous_gaussianDensity m).measurable).neg
  have hsrc : volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))=γ := by
    rw [stdGaussian_eq_withDensity]
    congr 1
    funext x
    simp only [U,neg_neg,Real.exp_log (gaussianDensity_pos x)]
  have hmap : Measure.map (gradient φ)
      (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))))=
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) := by rwa [hsrc]
  have he := ConvexHessianEquation.ae_hessian_equation hc hφ.continuous hU hV hmap
  rw [hsrc] at he
  have hd : {y | DifferentiableAt ℝ φ y}=univ :=
    Set.eq_univ_iff_forall.mpr (fun y => (hφ.differentiable one_ne_zero).differentiableAt)
  filter_upwards [he,hpos] with x hx hp
  have hh := hx.2.2.2.2
  rw [ConvexHessianEquation.hessian,hd,fderivWithin_univ] at hh
  rw [derivative_det_eq (gradient φ) (coordinateJacobian (gradient φ)) (fun _ _ _ => rfl),
    abs_of_pos hp.det_pos] at hh
  simpa only [U,sub_neg_eq_add] using hh

/-- Direct transport-law form of weak normalization continuity. -/
theorem normalization_tendsto_of_maps {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → E → ℝ} {ψ : E → ℝ} {K : NNReal}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : ∀ n, ConvexOn ℝ univ (φ n)) (hcψ : ConvexOn ℝ univ ψ)
    (hF : ∀ n, LipschitzWith K (gradient (φ n))) (hG : LipschitzWith K (gradient ψ))
    (hlim : ∀ x, Tendsto (fun n => gradient (φ n) x) l (𝓝 (gradient ψ x)))
    {a b : ℝ} (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (coordinateJacobian (gradient (φ n)) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient (φ n)) x) ⊆ Icc a b)
    (hA : ∀ᵐ x ∂γ, (coordinateJacobian (gradient ψ) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient ψ) x) ⊆ Icc a b)
    {V : E → ℝ} {Vn : α → E → ℝ}
    (hVn : ∀ n, Measurable (Vn n)) (hV : Continuous V)
    (hVlim : TendstoLocallyUniformly Vn V l)
    (hmap : Measure.map (gradient ψ) γ=
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))))
    (hmapn : ∀ n, Measure.map (gradient (φ n)) γ=
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-Vn n x)))) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
      (coordinateJacobian (gradient (φ n)) x) ∂γ) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient ψ) x) ∂γ)) := by
  let U : E → ℝ := fun x => -Real.log (gaussianDensity x)
  apply GaussianNormalizationEquation.normalization_tendsto_of_transport_equation
    hF hG hlim (fun _ => Eventually.of_forall fun _ _ _ => rfl)
    (Eventually.of_forall fun _ _ _ => rfl) ha hb hJ hA
    (U := U) ((Real.measurable_log.comp (continuous_gaussianDensity m).measurable).neg)
    hVn hV hVlim
  · intro n
    simpa only [U,sub_neg_eq_add] using!
      ae_logdet_of_map (hφ n) (hcφ n) (hVn n) ((hJ n).mono fun x hx => hx.1) (hmapn n)
  · simpa only [U,sub_neg_eq_add] using!
      ae_logdet_of_map hψ hcψ hV.measurable (hA.mono fun x hx => hx.1) hmap

end Submission.Obl.Root.GaussianWeakMapNormalization
