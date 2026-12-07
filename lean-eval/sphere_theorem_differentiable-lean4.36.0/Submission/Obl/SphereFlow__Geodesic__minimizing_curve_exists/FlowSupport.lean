import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.StaticFlow

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace StaticFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (f : E → E) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)

theorem injective (t : ℝ) : Function.Injective (flow f hf hc t) := by
  let V := EulerSmoothBanachFlow.flowData 1 zero_le_one (field f hf hc)
  exact (show Function.LeftInverse (V.backward t) (flow f hf hc t) from
    V.backward_forward t).injective

/-- A cutoff field that vanishes outside a set preserves that set for all real time.
Injectivity prevents a trajectory from reaching a stationary exterior point. -/
theorem mapsTo (U : Set E) (hzero : ∀ x ∉ U, f x = 0) (t : ℝ) :
    MapsTo (flow f hf hc t) U U := by
  intro x hx
  by_contra hout
  have hfixed := fixed f hf hc (flow f hf hc t x) (hzero _ hout) t
  have heq : x = flow f hf hc t x := injective f hf hc t hfixed.symm
  exact hout (heq ▸ hx)

end StaticFlow
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
