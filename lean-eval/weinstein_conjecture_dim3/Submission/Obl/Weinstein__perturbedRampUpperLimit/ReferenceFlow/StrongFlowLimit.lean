-- Adapted from this LOT tree, o058/x0145 at 045cb13, StrongFlowLimit.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, StrongFlowLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.WindowTails
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Strong graph convergence from uniform control of the high action -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongFlowLimit

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Metric Filter UniformSpace Topology
open WindowTails

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- On every finite trial space the graph and physical norms are equivalent
with an explicit bound in terms of the cutoff. -/
theorem finite_graph_bound (hA : A.IsSymmetric) (n : ℕ) {z : GraphHilbert.Space A} (hz : z ∈ Galerkin.modes b n) :
    ‖z‖ ≤ (1+(n:ℝ))*‖F (GraphHilbert.inclusion A z)‖ := by
  have ht := low_action b F hA n z
  have hm := Galerkin.action_mem_target b F n hz
  rw [show Galerkin.projection b F n (F (GraphHilbert.action A z)) = _ from
    (Galerkin.target b F n).starProjection_eq_self_iff.mpr hm,F.norm_map,F.norm_map] at ht
  rw [F.norm_map]
  have h : ‖z‖ ≤ ‖GraphHilbert.inclusion A z‖+‖GraphHilbert.action A z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [GraphHilbert.completed_norm_sq A z,mul_nonneg (norm_nonneg (GraphHilbert.inclusion A z)) (norm_nonneg (GraphHilbert.action A z))]
  linarith

theorem strong_of_uniform_tails (hA : A.IsSymmetric) (x : ℕ → ℝ → GraphHilbert.Space A)
    (v : ℝ → GraphHilbert.Space A) {K : Set ℝ}
    (tail : ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n, ∀ t ∈ K, ‖F (GraphHilbert.action A (x n t)) -
      Galerkin.projection b F N (F (GraphHilbert.action A (x n t)))‖ ≤ ε)
    (low : TendstoUniformlyOn (fun n t => F (GraphHilbert.inclusion A (x n t)))
      (fun t => F (GraphHilbert.inclusion A (v t))) atTop K) :
    TendstoUniformlyOn x v atTop K := by
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  have graph (z : GraphHilbert.Space A) : ‖z‖ ≤ ‖J z‖+‖T z‖ := by
    change ‖z‖ ≤ ‖F (GraphHilbert.inclusion A z)‖+‖F (GraphHilbert.action A z)‖
    rw [F.norm_map,F.norm_map]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [GraphHilbert.completed_norm_sq A z,mul_nonneg (norm_nonneg (GraphHilbert.inclusion A z)) (norm_nonneg (GraphHilbert.action A z))]
  have hc : UniformCauchySeqOn x atTop K := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := tail (ε/4) (by positivity)
    let k : ℝ := 1+N
    have hk : 0 < k := by dsimp [k]; positivity
    obtain ⟨m,hm⟩ := Metric.uniformCauchySeqOn_iff.mp low.uniformCauchySeqOn (ε/2/k) (by positivity)
    refine ⟨m,fun p hp q hq t ht => ?_⟩
    let a := x p t
    let c := x q t
    let P := Galerkin.projection b F N
    have hj : ‖J (a-c)‖ < ε/2/k := by
      rw [map_sub]
      change ‖F (GraphHilbert.inclusion A (x p t))-F (GraphHilbert.inclusion A (x q t))‖ < _
      simpa only [dist_eq_norm] using hm p hp q hq t ht
    have ha : ‖T a-P (T a)‖ ≤ ε/4 := hN p t ht
    have hc : ‖T c-P (T c)‖ ≤ ε/4 := hN q t ht
    have split : T (a-c) = (T a-P (T a))+P (T (a-c))-(T c-P (T c)) := by simp only [map_sub]; abel
    have hT : ‖T (a-c)‖ ≤ ε/4 + (N:ℝ)*‖J (a-c)‖ + ε/4 := by
      calc
        _ ≤ ‖(T a-P (T a))+P (T (a-c))‖+‖T c-P (T c)‖ :=
          (congrArg norm split).le.trans (norm_sub_le _ _)
        _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add ha (low_action b F hA N (a-c)))) hc
    rw [dist_eq_norm]
    have hk' := (lt_div_iff₀ hk).mp hj
    dsimp only [k] at hk'
    linarith only [graph (a-c),hT,hk']
  apply hc.tendstoUniformlyOn_of_tendsto
  intro t ht
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (hc.cauchySeq ht)
  have he : J w = J (v t) := tendsto_nhds_unique (J.continuous.continuousAt.tendsto.comp hw) (low.tendsto_at ht)
  have hinj : Function.Injective J := F.injective.comp (GraphHilbert.inclusion_injective A hA)
  simpa only [hinj he] using hw

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongFlowLimit
