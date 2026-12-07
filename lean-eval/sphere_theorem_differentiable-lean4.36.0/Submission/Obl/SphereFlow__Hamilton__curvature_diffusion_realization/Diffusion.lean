import Mathlib

open Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

/-- A continuous scalar function has nonpositive second derivative at a local
maximum, with the usual zero convention for a missing derivative. -/
theorem second_derivative_nonpos {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt f x) (hm : IsLocalMax f x) : deriv (deriv f) x ≤ 0 := by
  by_contra hp
  have hp' : 0 < deriv (deriv f) x := lt_of_not_ge hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp' hm.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, hmin] with y hmax hmin using le_antisymm hmax hmin
  have hz : deriv (deriv f) x = 0 := by
    rw [heq.deriv.deriv_eq]
    simp
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A supporting linear functional is nonpositive on each second derivative of
a curve through a maximum. -/
theorem linear_second_derivative_nonpos
    (L : V →L[ℝ] ℝ) (f f' : ℝ → V) (f'' : V)
    (hf : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f (f' r) r)
    (hf' : HasDerivAt f' f'' 0)
    (hm : ∀ᶠ r in 𝓝 (0 : ℝ), L (f r) ≤ L (f 0)) : L f'' ≤ 0 := by
  have hfirst : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => L (f s)) (L (f' r)) r := by
    filter_upwards [hf] with r hr
    exact L.hasFDerivAt.comp_hasDerivAt r hr
  have heq : deriv (fun r => L (f r)) =ᶠ[𝓝 (0 : ℝ)] fun r => L (f' r) := by
    filter_upwards [hfirst] with r hr using hr.deriv
  have hsecond : HasDerivAt (fun r => L (f' r)) (L f'') 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 hf'
  have hval : deriv (deriv (fun r => L (f r))) 0 = L f'' :=
    heq.deriv_eq.trans hsecond.deriv
  rw [← hval]
  exact second_derivative_nonpos hfirst.self_of_nhds.continuousAt hm

/-- The trace of second derivatives of curves in the frame-value range obeys the
scalar maximum property required by o095. Only the range, not a topology on the
index set, is needed here. -/
theorem maximum_property_of_curve_trace
    {K : Type*} {ι : Type*} [Fintype ι] (u : K → V) (z : K) (P : V)
    (f f' : ι → ℝ → V) (f'' : ι → V)
    (hP : P = ∑ i, f'' i)
    (hzero : ∀ i, f i 0 = u z)
    (hrange : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), f i r ∈ Set.range u)
    (hf : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (f i) (f' i r) r)
    (hf' : ∀ i, HasDerivAt (f' i) (f'' i) 0)
    (L : V →L[ℝ] ℝ) (hm : ∀ w, L (u w) ≤ L (u z)) : L P ≤ 0 := by
  rw [hP, map_sum]
  apply Finset.sum_nonpos
  intro i _
  apply linear_second_derivative_nonpos L (f i) (f' i) (f'' i) (hf i) (hf' i)
  filter_upwards [hrange i] with r hr
  obtain ⟨w, hw⟩ := hr
  rw [hzero, ← hw]
  exact hm w

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
