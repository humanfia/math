-- Adapted from this LOT tree, o058/x0145 at 045cb13, ProjectedDerivative.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, ProjectedDerivative.lean.
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-! # Strong limits of time-dependent projected equations -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ProjectedDerivative

open Set Metric Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Applying contracting projections to a convergent sequence of paths
preserves its compact-time limit when the projections approach the identity
on compact subsets of the target. -/
theorem projection_limit (P : ℕ → Y →L[ℝ] Y) (contract : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (approach : ∀ K : Set Y, IsCompact K → TendstoUniformlyOn (fun n => P n) id atTop K)
    (w : ℕ → C(ℝ,Y)) (z : C(ℝ,Y)) (hw : Tendsto w atTop (𝓝 z)) (K : Set ℝ) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n t => -(P n (w n t))) (fun t => -z t) atTop K := by
  have h0 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hw K hK
  have h1 := approach (z '' K) (hK.image z.continuous)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have half : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h0 (ε/2) half,
    Metric.tendstoUniformlyOn_iff.mp h1 (ε/2) half] with n hn hp t ht
  rw [dist_neg_neg]
  have hP : dist (P n (z t)) (P n (w n t)) ≤ dist (z t) (w n t) := by
    simpa only [dist_eq_norm,← map_sub] using contract n (z t-w n t)
  have h2 : dist (z t) (P n (z t)) < ε/2 := hp _ (mem_image_of_mem _ ht)
  linarith only [dist_triangle (z t) (P n (z t)) (P n (w n t)),h2,hP,hn t ht]

/-- Compact-time convergence in the graph norm permits passage to the
strong physical derivative for a continuous nonlinearity and convergent
time-dependent forcing. -/
theorem hasDerivAt_limit [CompleteSpace Y] (J : X →L[ℝ] Y) (q : C(X,Y))
    (P : ℕ → Y →L[ℝ] Y) (contract : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (approach : ∀ K : Set Y, IsCompact K → TendstoUniformlyOn (fun n => P n) id atTop K)
    (x : ℕ → C(ℝ,X)) (v : C(ℝ,X)) (hx : Tendsto x atTop (𝓝 v))
    (p : ℕ → C(ℝ,Y)) (f : C(ℝ,Y)) (hp : Tendsto p atTop (𝓝 f))
    (velocity : ∀ n t, HasDerivAt (fun s => J (x n s)) (-(P n (q (x n t)+p n t))) t) (t : ℝ) :
    HasDerivAt (fun s => J (v s)) (-(q (v t)+f t)) t := by
  let w n := q.comp (x n)+p n
  let z := q.comp v+f
  have h : Tendsto w atTop (𝓝 z) := (q.continuous_postcomp.continuousAt.tendsto.comp hx).add hp
  have hd := tendstoLocallyUniformly_iff_forall_isCompact.mpr (projection_limit P contract approach w z h)
  apply hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s => J (x n s)) isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr hd)
  · exact .of_forall fun n s _ => velocity n s
  · intro s _
    exact J.continuous.continuousAt.tendsto.comp ((continuous_eval_const s).continuousAt.tendsto.comp hx)
  · exact mem_univ _

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ProjectedDerivative
