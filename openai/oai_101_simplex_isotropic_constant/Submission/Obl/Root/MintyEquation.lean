import Submission.Obl.Root.MintyTransport
import Submission.Obl.Root.MintyJacobian
import Submission.Obl.Root.CocoerciveGradient
import Submission.Obl.Root.WeakHessian

/-! A weak Monge--Ampere equation in globally Lipschitz Moreau coordinates. -/

open MeasureTheory Set
open scoped Topology

namespace Submission.Obl.Root.MintyEquation

open Submission.Lib.Brenier.OptimalCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_equation {R S : E → E} (hR : LipschitzWith 1 R) (hS : LipschitzWith 1 S)
    {Q W : E → ℝ} (hQ : ConvexOn ℝ univ Q) (hW : ConvexOn ℝ univ W)
    (hCQ : ContDiff ℝ 1 Q) (hCW : ContDiff ℝ 1 W)
    (hgQ : gradient Q = R) (hgW : gradient W = S)
    (hsum : ∀ z, R z+S z=z) {η : Measure E} {U V : E → ℝ}
    (hU : Measurable U) (hV : Measurable V)
    (hmapR : Measure.map R η = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))))
    (hmapS : Measure.map S η = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∀ᵐ z ∂η, DifferentiableAt ℝ R z ∧ DifferentiableAt ℝ S z ∧
      (fderiv ℝ R z).IsPositive ∧ (fderiv ℝ S z).IsPositive ∧
      (fderiv ℝ R z).det ≠ 0 ∧ (fderiv ℝ S z).det ≠ 0 ∧
      fderiv ℝ R z+fderiv ℝ S z=ContinuousLinearMap.id ℝ E ∧
      Real.log |(fderiv ℝ S z).det|-Real.log |(fderiv ℝ R z).det|=V (S z)-U (R z) := by
  have hfirmR (x y : E) : ‖R x-R y‖^2 ≤ inner ℝ (R x-R y) (x-y) := by
    have hh := CocoerciveGradient.gradient_cocoercive hQ (hCQ.differentiable one_ne_zero)
      (L := 1) zero_lt_one
      (fun x y => by simpa only [hgQ,one_mul,NNReal.coe_one] using hR.norm_sub_le x y) x y
    simpa only [hgQ,one_mul] using hh
  have hfirmS (x y : E) : ‖S x-S y‖^2 ≤ inner ℝ (S x-S y) (x-y) := by
    have hh := CocoerciveGradient.gradient_cocoercive hW (hCW.differentiable one_ne_zero)
      (L := 1) zero_lt_one
      (fun x y => by simpa only [hgW,one_mul,NNReal.coe_one] using hS.norm_sub_le x y) x y
    simpa only [hgW,one_mul] using hh
  have hh := MintyJacobian.ae_log_jacobian_ratio hR hS
    (FirmFibers.convex_fibers hfirmR) (FirmFibers.convex_fibers hfirmS) volume hU hV hmapR hmapS
  filter_upwards [hh] with z hz
  have hpR : (fderiv ℝ R z).IsPositive := by
    apply WeakHessian.derivative_gradient_positive (hCQ.differentiable one_ne_zero) hQ
    rw [hgQ]
    exact hz.1.hasFDerivAt
  have hpS : (fderiv ℝ S z).IsPositive := by
    apply WeakHessian.derivative_gradient_positive (hCW.differentiable one_ne_zero) hW
    rw [hgW]
    exact hz.2.1.hasFDerivAt
  have hderiv : fderiv ℝ R z+fderiv ℝ S z=ContinuousLinearMap.id ℝ E := by
    have hd := hz.1.hasFDerivAt.add hz.2.1.hasFDerivAt
    have he : R+S=id := funext hsum
    rw [he] at hd
    exact hd.unique (hasFDerivAt_id z)
  exact ⟨hz.1,hz.2.1,hpR,hpS,hz.2.2.1,hz.2.2.2.1,hderiv,hz.2.2.2.2⟩

/-- A subgradient coupling with positive exponential marginal densities has
Lipschitz coordinates satisfying a positive, nondegenerate weak Jacobian equation. -/
theorem exists_coordinates_equation {μ ν : ProbabilityMeasure E}
    {π : ProbabilityMeasure (E × E)} (hπ : π ∈ couplings μ ν)
    {φ U V : E → ℝ} (hc : ConvexOn ℝ univ φ) (hφ : Continuous φ)
    (hs : ∀ p ∈ (π : Measure (E × E)).support, ∀ y,
      φ p.1+inner ℝ p.2 (y-p.1) ≤ φ y)
    (hU : Measurable U) (hV : Measurable V)
    (hμ : (μ : Measure E) = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x))))
    (hν : (ν : Measure E) = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    ∃ (η : ProbabilityMeasure E) (R S : E → E),
      (η : Measure E) ≪ volume ∧ LipschitzWith 1 R ∧ LipschitzWith 1 S ∧
      (∀ z, R z+S z=z) ∧
      Measure.map (fun z => (R z,S z)) (η : Measure E) = (π : Measure (E × E)) ∧
      Measure.map R (η : Measure E) = (μ : Measure E) ∧
      Measure.map S (η : Measure E) = (ν : Measure E) ∧
      ∀ᵐ z ∂(η : Measure E), DifferentiableAt ℝ R z ∧ DifferentiableAt ℝ S z ∧
        (fderiv ℝ R z).IsPositive ∧ (fderiv ℝ S z).IsPositive ∧
        (fderiv ℝ R z).det ≠ 0 ∧ (fderiv ℝ S z).det ≠ 0 ∧
        fderiv ℝ R z+fderiv ℝ S z=ContinuousLinearMap.id ℝ E ∧
        Real.log |(fderiv ℝ S z).det|-Real.log |(fderiv ℝ R z).det|=V (S z)-U (R z) := by
  have hμabs : (μ : Measure E) ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  obtain ⟨η,R,S,Q,W,_,hη,hR,hS,hsum,hCQ,hQ,hCW,hW,hgQ,hgW,hgraph,hmR,hmS⟩ :=
    MintyTransport.exists_lipschitz_coordinates hπ hμabs hc hφ hs
  refine ⟨η,R,S,hη,hR,hS,hsum,hgraph,hmR,hmS,?_⟩
  exact ae_equation hR hS hQ hW hCQ hCW (funext hgQ) (funext hgW) hsum hU hV
    (hmR.trans hμ) (hmS.trans hν)

end Submission.Obl.Root.MintyEquation
