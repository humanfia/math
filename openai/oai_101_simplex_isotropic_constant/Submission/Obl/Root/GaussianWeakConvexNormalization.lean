import Submission.Obl.Root.GaussianWeakMapNormalization
import Submission.Obl.Root.TransportStability

/-! Convex-gradient compactness and uniqueness discharge map convergence in the
weak normalization-continuity theorem. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Matrix.Norms.L2Operator

namespace Submission.Obl.Root.GaussianWeakConvexNormalization

variable {m : ℕ} {α : Type*}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "γ" => stdGaussian E

/-- Convergence of target potentials and densities gives continuity of the
inverse-hazard normalization for C1 convex potentials with Lipschitz gradients. -/
theorem normalization_tendsto_of_convex_transports
    {l : Filter α} [l.IsCountablyGenerated]
    {φ : α → E → ℝ} {ψ : E → ℝ} {K : NNReal} {M a b : ℝ}
    (hφ : ∀ n, ContDiff ℝ 1 (φ n)) (hψ : ContDiff ℝ 1 ψ)
    (hcφ : ∀ n, ConvexOn ℝ univ (φ n)) (hcψ : ConvexOn ℝ univ ψ)
    (hF : ∀ n, LipschitzWith K (gradient (φ n))) (hG : LipschitzWith K (gradient ψ))
    (hmean : ∀ n, ‖∫ x, gradient (φ n) x ∂γ‖ ≤ M)
    (ha : 0<a) (hb : 0≤b)
    (hJ : ∀ n, ∀ᵐ x ∂γ, (coordinateJacobian (gradient (φ n)) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient (φ n)) x) ⊆ Icc a b)
    (hA : ∀ᵐ x ∂γ, (coordinateJacobian (gradient ψ) x).PosDef ∧
      spectrum ℝ (coordinateJacobian (gradient ψ) x) ⊆ Icc a b)
    {V : E → ℝ} {Vn : α → E → ℝ}
    (hVn : ∀ n, Measurable (Vn n)) (hV : Continuous V)
    (hVlim : TendstoLocallyUniformly Vn V l)
    (hi : Integrable (fun x => Real.exp (-V x)) volume)
    (hin : ∀ n, Integrable (fun x => Real.exp (-Vn n x)) volume)
    (hL1 : Tendsto (fun n => ∫ x, |Real.exp (-Vn n x)-Real.exp (-V x)|) l (𝓝 0))
    (hmap : Measure.map (gradient ψ) γ=
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))))
    (hmapn : ∀ n, Measure.map (gradient (φ n)) γ=
      volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-Vn n x)))) :
    Tendsto (fun n => ∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
      (coordinateJacobian (gradient (φ n)) x) ∂γ) l
      (𝓝 (∫ x, cfc Submission.Lib.GaussianTransport.inverseGaussianHazard
        (coordinateJacobian (gradient ψ) x) ∂γ)) := by
  have hmaps := locallyUniform_convex_transport hφ hψ hcφ hcψ hF hG hmean
    (fun _ _ => (Real.exp_pos _).le) hin (fun _ => (Real.exp_pos _).le) hi hL1 hmapn hmap
  exact GaussianWeakMapNormalization.normalization_tendsto_of_maps hφ hψ hcφ hcψ hF hG
    (fun x => hmaps.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
    ha hb hJ hA hVn hV hVlim hmap hmapn

end Submission.Obl.Root.GaussianWeakConvexNormalization
