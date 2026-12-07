import Submission.Obl.Root.SmoothNormalization
import Submission.Obl.Root.LocallyUniformComposition

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

/-- The logarithmic transport equation converts convergence of target potentials
and transport maps into local uniform convergence of the Jacobian log determinant. -/
theorem logdet_tendstoLocallyUniformly_of_transport_equation
    {m : ℕ} {α : Type*} {l : Filter α}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U V : EuclideanSpace ℝ (Fin m) → ℝ}
    {Vn : α → EuclideanSpace ℝ (Fin m) → ℝ}
    (hF : Continuous F) (hU : Continuous U) (hV : Continuous V)
    (hFlim : TendstoLocallyUniformly Fn F l) (hVlim : TendstoLocallyUniformly Vn V l)
    (hEq : ∀ x, Real.log (coordinateJacobian F x).det = V (F x) - U x)
    (hEqn : ∀ n x, Real.log (coordinateJacobian (Fn n) x).det = Vn n (Fn n x) - U x) :
    TendstoLocallyUniformly
      (fun n x => Real.log (coordinateJacobian (Fn n) x).det)
      (fun x => Real.log (coordinateJacobian F x).det) l := by
  simp_rw [hEq, hEqn]
  apply (locallyUniform_iff_joint ((hV.comp hF).sub hU)).2
  intro x
  have hc := locallyUniform_comp_varying hF hV hFlim hVlim
  exact ((locallyUniform_iff_joint (hV.comp hF)).1 hc x).sub
    (hU.continuousAt.tendsto.comp tendsto_snd)

/-- Once smooth elliptic transports are supplied, the transport equation and
locally uniform target potentials give continuity of the normalization expectation. -/
theorem normalization_expectation_of_transport_equation
    {m : ℕ} {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {Fn : α → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {U V : EuclideanSpace ℝ (Fin m) → ℝ}
    {Vn : α → EuclideanSpace ℝ (Fin m) → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hF : ContDiff ℝ 2 F) (hFn : ∀ n, ContDiff ℝ 1 (Fn n))
    (hA : ∀ x, (coordinateJacobian F x).PosDef)
    (hC : ∀ n x, (coordinateJacobian (Fn n) x).PosDef)
    (hAs : ∀ x, spectrum ℝ (coordinateJacobian F x) ⊆ Set.Icc a b)
    (hCs : ∀ n x, spectrum ℝ (coordinateJacobian (Fn n) x) ⊆ Set.Icc a b)
    (hU : Continuous U) (hV : Continuous V)
    (hFlim : TendstoLocallyUniformly Fn F l) (hVlim : TendstoLocallyUniformly Vn V l)
    (hEq : ∀ x, Real.log (coordinateJacobian F x).det = V (F x) - U x)
    (hEqn : ∀ n x, Real.log (coordinateJacobian (Fn n) x).det = Vn n (Fn n x) - U x) :
    Tendsto (fun n => ∫ x,
      cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (coordinateJacobian (Fn n) x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin m))) l
      (𝓝 (∫ x,
        cfc Submission.Lib.GaussianTransport.inverseGaussianHazard (coordinateJacobian F x)
          ∂stdGaussian (EuclideanSpace ℝ (Fin m)))) := by
  exact normalization_expectation_of_locallyUniform_smooth ha hb hF hFn hA hC hAs hCs hFlim
    (logdet_tendstoLocallyUniformly_of_transport_equation hF.continuous hU hV hFlim hVlim hEq hEqn)

end Submission.Obl.Root
