import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.NodeCurves

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace ParallelTransport
open Filter
open scoped Topology ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The transition correction has the same local smoothness as the chart
transition. In particular C² suffices for the endpoint energy variation. -/
theorem contDiffAt_transitionCorrection {ψ : F → F} {c a : F} {n : WithTop ℕ∞}
    (hψ : ContDiffAt ℝ n ψ c) : ContDiffAt ℝ n (transitionCorrection ψ c a) 0 := by
  have hl : ContDiff ℝ n (fun u : ℝ => c + u • a) := by fun_prop
  have hlin : ContDiff ℝ n (fun u : ℝ => u • fderiv ℝ ψ c a) := by fun_prop
  have hh : ContDiffAt ℝ n ψ ((fun u : ℝ => c + u • a) 0) := by simpa using hψ
  exact ((hh.comp 0 hl.contDiffAt).sub contDiffAt_const).sub hlin.contDiffAt

/-- The actual second derivative of the transition correction is the Hessian
of the chart change evaluated on the node variation vector twice. -/
theorem deriv_deriv_transitionCorrection_zero {ψ : F → F} {c a : F}
    (hψ : ContDiffAt ℝ 2 ψ c) :
    deriv (deriv (transitionCorrection ψ c a)) 0 = fderiv ℝ (fderiv ℝ ψ) c a a := by
  have hl : Continuous (fun u : ℝ => c + u • a) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 ψ (c + u • a) := by
    have ht : Tendsto (fun u : ℝ => c + u • a) (𝓝 0) (𝓝 c) := by
      simpa only [zero_smul, add_zero] using (hl.continuousAt (x := 0)).tendsto
    exact ht.eventually (hψ.eventually (by decide))
  have hD : DifferentiableAt ℝ (fderiv ℝ ψ) (c + (0 : ℝ) • a) := by
    simpa using (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)
  have h := hasDerivAt_deriv_transitionCorrection (c₀ := c) (a := a) (u := 0) hD
  have hh : HasDerivAt (deriv (transitionCorrection ψ c a))
      (fderiv ℝ (fderiv ℝ ψ) c a a) 0 := by
    have h' : HasDerivAt (fun u : ℝ => fderiv ℝ ψ (c + u • a) a - fderiv ℝ ψ c a)
        (fderiv ℝ (fderiv ℝ ψ) c a a) 0 := by simpa using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [hnear] with u hu
    exact (hasDerivAt_transitionCorrection (hu.differentiableAt (by decide))).deriv
  exact hh.deriv

end ParallelTransport
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
