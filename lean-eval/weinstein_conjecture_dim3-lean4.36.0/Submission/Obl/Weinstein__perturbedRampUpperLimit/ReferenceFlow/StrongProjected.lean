-- Adapted from this LOT tree, o058/x0145 at a1a6253, StrongProjected.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, StrongProjected.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowHolder
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ForcedGraphLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ProjectedDerivative

/-! # Entire strong solutions obtained from finite-dimensional Hessian trajectories -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongProjected

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Metric Filter UniformSpace Topology Function
open scoped NNReal RealInnerProductSpace

variable {V Y W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- The cutoff can vary along any cofinal sequence. The entire paths and
the forcing may both vary, with convergence of the latter on compact time
intervals. -/
theorem varying_limit (hA : A.IsSymmetric) (hV : IsCompactOperator (GraphHilbert.inclusion A))
    (L : GraphHilbert.Space A →L[ℝ] W) (hL : IsCompactOperator L)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (B : W →L[ℝ] W →L[ℝ] Y)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop) (p : ℕ → C(ℝ,Y)) (f : C(ℝ,Y))
    (hp : Tendsto p atTop (𝓝 f)) {S : Set Y} (hS : IsCompact S) (hs : ∀ n t, p n t ∈ S)
    {D : ℝ≥0} (plip : ∀ n, LipschitzWith D (p n)) (x : ℕ → ℝ → GraphHilbert.Space A)
    {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R) (modes : ∀ n t, x n t ∈ Galerkin.modes b (cut n))
    (velocity : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(Galerkin.projection b F (cut n) (F (GraphHilbert.action A (x n t)) + B (L (x n t)) (L (x n t))+p n t))) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,GraphHilbert.Space A)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K) ∧
      ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (v s)))
        (-(F (GraphHilbert.action A (v t))+ B (L (v t)) (L (v t))+f t)) t := by
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  let Q := B.bilinearComp L L
  let rhs n t := Q (x n t) (x n t)+p n t
  obtain ⟨U,hU,contained⟩ := IsCompactOperator.image_closedBall_subset_compact (f := L.toLinearMap) hL R
  let addQ (z : W × Y) := B z.1 z.1+z.2
  have hsum : IsCompact (addQ '' (U ×ˢ S)) := (hU.prod hS).image
    (((B.continuous.comp continuous_fst).clm_apply continuous_fst).add continuous_snd)
  have rmem (n t) : rhs n t ∈ addQ '' (U ×ˢ S) := ⟨(L (x n t),p n t),
    ⟨contained ⟨_,mem_closedBall_zero_iff.mpr (bound n t),rfl⟩,hs n t⟩,rfl⟩
  obtain ⟨M,hM⟩ := hsum.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  have hTb (n t) : ‖F (GraphHilbert.action A (x n t))‖ ≤ ‖T‖*R :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (bound n t) (norm_nonneg _))
  have vel (n t) : HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(Galerkin.projection b F (cut n) (F (GraphHilbert.action A (x n t))+rhs n t))) t := by
    simpa only [rhs,add_assoc,Q,ContinuousLinearMap.bilinearComp_apply] using velocity n t
  let κ := (‖T‖*R+M).toNNReal
  have lip (n : ℕ) : LipschitzWith κ (fun t => J (x n t)) :=
    ForcedGraphLimit.speed b F _ _ (hTb n) (fun t => hM _ (rmem n t)) (vel n)
  have cx (n : ℕ) : Continuous (x n) := ForcedGraphLimit.finite_continuous b F hA _ (modes n) (lip n)
  have cr (n : ℕ) : Continuous (rhs n) := (((Q.continuous.comp (cx n)).clm_apply (cx n)).add (p n).continuous)
  obtain ⟨H,_,hH⟩ := FlowHolder.common_forcing_quarter J L B hC hR interp κ D
  have htime (n s t) (h : |s-t| ≤ 1) : ‖rhs n s-rhs n t‖ ≤ H*|s-t|^(1/4:ℝ) :=
    hH (p n) (plip n) (x n) (bound n) (lip n) s t h
  obtain ⟨φ,v,hφ,hv,conv⟩ := ForcedGraphLimit.compact b F hA hV cut x rhs bound modes cr htime hsum rmem vel
  refine ⟨φ,v,hφ,hv,conv,?_⟩
  let G : C(GraphHilbert.Space A,Y) := ⟨fun w => T w+Q w w,T.continuous.add (Q.continuous.clm_apply continuous_id)⟩
  let w (n : ℕ) : C(ℝ,GraphHilbert.Space A) := ⟨x (φ n),cx (φ n)⟩
  have hx : Tendsto w atTop (𝓝 v) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr conv
  apply ProjectedDerivative.hasDerivAt_limit J G (fun n => Galerkin.projection b F (cut (φ n)))
    (fun n => Galerkin.projection_bound b F _) _ w v hx (p ∘ φ) f (hp.comp hφ.tendsto_atTop)
    (fun n t => velocity (φ n) t)
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  exact (hcut.comp hφ.tendsto_atTop).eventually
    (Metric.tendstoUniformlyOn_iff.mp (FlowCoordinates.compact_tail b F hK) ε he)

theorem entire_limit (hA : A.IsSymmetric) (hV : IsCompactOperator (GraphHilbert.inclusion A))
    (L : GraphHilbert.Space A →L[ℝ] W) (hL : IsCompactOperator L)
    {C : ℝ} (hC : 0 ≤ C) (interp : ∀ x, ‖L x‖^4 ≤ C*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (B : W →L[ℝ] W →L[ℝ] Y) (p : ℝ → Y) {S : Set Y} (hS : IsCompact S) (hs : ∀ t, p t ∈ S)
    {D : ℝ≥0} (hp : LipschitzWith D p) (x : ℕ → ℝ → GraphHilbert.Space A)
    {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R) (modes : ∀ n t, x n t ∈ Galerkin.modes b n)
    (velocity : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(Galerkin.projection b F n (F (GraphHilbert.action A (x n t)) + B (L (x n t)) (L (x n t))+p t))) t) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → GraphHilbert.Space A), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧ Continuous v ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K) ∧
      ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (v s)))
        (-(F (GraphHilbert.action A (v t))+ B (L (v t)) (L (v t))+p t)) t := by
  let f : C(ℝ,Y) := ⟨p,hp.continuous⟩
  obtain ⟨φ,v,hφ,hv,conv,vel⟩ := varying_limit b F hA hV L hL hC interp B id tendsto_id
    (fun _ => f) f tendsto_const_nhds hS (fun _ => hs) (fun _ => hp) x hR bound modes velocity
  exact ⟨φ,v,hφ,hv,v.continuous,conv,vel⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongProjected
