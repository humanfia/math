-- Adapted from this LOT tree, o070/x0183 at fb27250, NonlinearWindows.lean.
-- Adapted from this LOT tree, o060/x0157 at d649add, NonlinearWindows.lean.
-- Adapted from this LOT tree, o058/x0146 at 5432f18, NonlinearWindows.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongProjected
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FamilyBounds

/-! # Compactness of Galerkin flows with cutoff-dependent lower-order terms -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NonlinearWindows

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Filter UniformSpace Metric
open scoped Topology NNReal RealInnerProductSpace

variable {V Y W Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoMetricSpace Z]
  {A : V →ₗ[ℝ] V} (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- Strong graph convergence for the corrected finite equations. Both the
time profile and the lower-order vector field may vary with the trial. -/
theorem compact (hA : A.IsSymmetric) (hJ : IsCompactOperator (GraphHilbert.inclusion A))
    (L : GraphHilbert.Space A →L[ℝ] W) (hL : IsCompactOperator L)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (p : ℕ → C(ℝ,Z)) (p₀ : C(ℝ,Z)) (hp : Tendsto p atTop (𝓝 p₀)) {D : ℝ≥0}
    (lp : ∀ n, LipschitzWith D (p n)) {S : Set Z} (hS : IsCompact S) (inS : ∀ n t, p n t ∈ S)
    (f : ℕ → C(W × Z,Y)) (f₀ : C(W × Z,Y))
    (localLip : ∀ K : Set W, IsCompact K → ∃ B : ℝ≥0, ∀ n, LipschitzOnWith B (f n) (K ×ˢ S))
    (limit : ∀ w z, z ∈ S → Tendsto (fun n => f n (w,z)) atTop (𝓝 (f₀ (w,z))))
    (x : ℕ → ℝ → GraphHilbert.Space A) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (modes : ∀ n t, x n t ∈ Galerkin.modes b (cut n))
    (vel : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(Galerkin.projection b F (cut n) (F (GraphHilbert.action A (x n t)) + f n (L (x n t),p n t)))) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,GraphHilbert.Space A)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K) ∧
      ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (v s)))
        (-(F (GraphHilbert.action A (v t)) + f₀ (L (v t),p₀ t))) t := by
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  obtain ⟨U,hU,inc⟩ := IsCompactOperator.image_closedBall_subset_compact (f := L.toLinearMap) hL R
  have hxU (n t) : L (x n t) ∈ U := inc ⟨_,mem_closedBall_zero_iff.mpr (bound n t),rfl⟩
  obtain ⟨B,hB⟩ := localLip U hU
  obtain ⟨approach,K,hK,inK⟩ := FamilyBounds.compact_family (hU.prod hS) (fun n => ⇑(f n)) hB f₀
    f₀.continuous.continuousOn (fun z hz => limit z.1 z.2 hz.2)
  let rhs (n : ℕ) (t : ℝ) := f n (L (x n t),p n t)
  have hrhs (n t) : rhs n t ∈ K := inK n _ ⟨hxU n t,inS n t⟩
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let κ := (‖T‖*R+M).toNNReal
  have lj (n : ℕ) : LipschitzWith κ (fun s => J (x n s)) := ForcedGraphLimit.speed b F (x n) (rhs n)
    (fun s => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound n s) (norm_nonneg _)))
    (fun s => hM _ (hrhs n s)) (vel n)
  have cx (n : ℕ) : Continuous (x n) := ForcedGraphLimit.finite_continuous b F hA _ (modes n) (lj n)
  have c_rhs (n : ℕ) : Continuous (rhs n) :=
    (f n).continuous.comp ((L.continuous.comp (cx n)).prodMk (p n).continuous)
  let H := (C*κ*(2*R)^3)^(1/4:ℝ)
  have mod (n : ℕ) (s t : ℝ) (h : |s-t| ≤ 1) :
      ‖rhs n s-rhs n t‖ ≤ (B*max H D)*|s-t|^(1/4:ℝ) := by
    have obs := FlowHolder.time_quarter J L hC hR interp (x n) (bound n) (lj n) s t
    have pow : |s-t| ≤ |s-t|^(1/4:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp (abs_nonneg _) h
        (by norm_num : (1/4:ℝ) ≤ 1) (by norm_num)
    have d : dist (p n s) (p n t) ≤ D*|s-t|^(1/4:ℝ) := (show dist _ _ ≤ D*|s-t| by
      simpa only [Real.dist_eq] using (lp n).dist_le_mul s t).trans (mul_le_mul_of_nonneg_left pow D.2)
    have dd : dist (L (x n s),p n s) (L (x n t),p n t) ≤ max H D * |s-t|^(1/4:ℝ) := by
      rw [Prod.dist_eq]
      have obs' : dist (L (x n s)) (L (x n t)) ≤ H*|s-t|^(1/4:ℝ) := by
        rw [dist_eq_norm]
        exact obs
      exact max_le (obs'.trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
        (d.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
    have q := (hB n).dist_le_mul (L (x n s),p n s) ⟨hxU n s,inS n s⟩ (L (x n t),p n t) ⟨hxU n t,inS n t⟩
    rw [dist_eq_norm (f n _) (f n _)] at q
    exact q.trans
      ((mul_le_mul_of_nonneg_left dd B.2).trans_eq (mul_assoc ..).symm)
  obtain ⟨φ,v,hφ,hv,conv⟩ := ForcedGraphLimit.compact b F hA hJ cut x rhs bound modes c_rhs mod hK hrhs vel
  refine ⟨φ,v,hφ,hv,conv,?_⟩
  let w (n : ℕ) : C(ℝ,GraphHilbert.Space A) := ⟨x (φ n),cx (φ n)⟩
  have cw : Tendsto w atTop (𝓝 v) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr conv
  let linear : C(GraphHilbert.Space A,W) := ⟨L,L.continuous⟩
  let args (n : ℕ) := (linear.comp (w n)).prodMk (p (φ n))
  let arg₀ := (linear.comp v).prodMk p₀
  have ca : Tendsto args atTop (𝓝 arg₀) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    have a₁ := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (linear.continuous_postcomp.continuousAt.tendsto.comp cw) K hK
    have a₂ := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (hp.comp hφ.tendsto_atTop) K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp a₁ ε he,Metric.tendstoUniformlyOn_iff.mp a₂ ε he]
      with n h₁ h₂ t ht
    exact max_lt (h₁ t ht) (h₂ t ht)
  let e (n : ℕ) := (f (φ n)).comp (args n)
  let e₀ := f₀.comp arg₀
  have ce : Tendsto e atTop (𝓝 e₀) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    have al := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
      (f₀.continuous_postcomp.continuousAt.tendsto.comp ca) K hK
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    have half : 0 < ε/2 := half_pos he
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp al (ε/2) half,
      hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp approach (ε/2) half)] with n hn hn' t ht
    have mem : args n t ∈ U ×ˢ S := ⟨hxU (φ n) t,inS (φ n) t⟩
    have d₁ : dist (e₀ t) (f₀ (args n t)) < ε/2 := hn t ht
    have d₂ : dist (f₀ (args n t)) (e n t) < ε/2 := hn' _ mem
    exact (dist_triangle (e₀ t) (f₀ (args n t)) (e n t)).trans_lt (by linarith only [d₁,d₂])
  apply ProjectedDerivative.hasDerivAt_limit J ⟨T,T.continuous⟩
    (fun n => Galerkin.projection b F (cut (φ n))) (fun n => Galerkin.projection_bound b F _) _ w v cw e e₀ ce
    (fun n t => vel (φ n) t)
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  exact (hcut.comp hφ.tendsto_atTop).eventually (Metric.tendstoUniformlyOn_iff.mp
    (FlowCoordinates.compact_tail b F hK) ε he)

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NonlinearWindows
