-- Adapted from this LOT tree, o058/x0145 at a1a6253, ForcedGraphLimit.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCompact
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HilbertBall
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.StrongFlowLimit
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.UniformActionTail

/-! # Compactness under arbitrary sequences of trial windows and forcing terms -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ForcedGraphLimit

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Metric Filter UniformSpace Topology Function
open scoped NNReal RealInnerProductSpace

variable {V Y : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

theorem speed {n : ℕ} (x : ℝ → GraphHilbert.Space A) (f : ℝ → Y) {R M : ℝ}
    (bound : ∀ t, ‖F (GraphHilbert.action A (x t))‖ ≤ R) (fbd : ∀ t, ‖f t‖ ≤ M)
    (vel : ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x s)))
      (-(Galerkin.projection b F n (F (GraphHilbert.action A (x t))+f t))) t) :
    LipschitzWith ((R+M).toNNReal) (fun t => F (GraphHilbert.inclusion A (x t))) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (vel t).differentiableAt)
  intro t
  change ‖deriv _ t‖ ≤ ((R+M).toNNReal:ℝ)
  rw [(vel t).deriv,norm_neg]
  exact ((Galerkin.projection_bound b F n _).trans ((norm_add_le _ _).trans
    (add_le_add (bound t) (fbd t)))).trans (Real.le_coe_toNNReal _)

theorem finite_continuous (hA : A.IsSymmetric) {n : ℕ} (x : ℝ → GraphHilbert.Space A)
    (hm : ∀ t, x t ∈ Galerkin.modes b n) {κ : ℝ≥0} (lip : LipschitzWith κ (fun t => F (GraphHilbert.inclusion A (x t)))) :
    Continuous x := by
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  apply LipschitzWith.continuous (K := (1+(n:ℝ≥0))*κ)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  have h0 := StrongFlowLimit.finite_graph_bound b F hA n ((Galerkin.modes b n).sub_mem (hm s) (hm t))
  have h1 := lip.dist_le_mul s t
  change dist (J (x s)) (J (x t)) ≤ (κ:ℝ)*dist s t at h1
  rw [dist_eq_norm,← J.map_sub] at h1
  rw [dist_eq_norm]
  calc
    _ ≤ (1+(n:ℝ))*‖J (x s-x t)‖ := h0
    _ ≤ (1+(n:ℝ))*((κ:ℝ)*dist s t) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by simp only [NNReal.coe_mul,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast,mul_assoc]

/-- A compact, uniformly Hölder family of physical sources yields graph
compactness for bounded entire trajectories in arbitrary trial windows. -/
theorem compact [CompleteSpace Y] (hA : A.IsSymmetric) (hJ : IsCompactOperator (GraphHilbert.inclusion A))
    (cut : ℕ → ℕ) (x : ℕ → ℝ → GraphHilbert.Space A) (f : ℕ → ℝ → Y)
    {R : ℝ} (bound : ∀ n t, ‖x n t‖ ≤ R) (modes : ∀ n t, x n t ∈ Galerkin.modes b (cut n))
    {C : ℝ} (hf : ∀ n, Continuous (f n)) (timebound : ∀ n s t, |s-t| ≤ 1 → ‖f n s-f n t‖ ≤ C*|s-t|^(1/4:ℝ))
    {U : Set Y} (hU : IsCompact U) (inU : ∀ n t, f n t ∈ U)
    (vel : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(Galerkin.projection b F (cut n) (F (GraphHilbert.action A (x n t))+f n t))) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,GraphHilbert.Space A)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K := by
  let J := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A)
  let T := F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)
  have hb (n t) : ‖F (GraphHilbert.action A (x n t))‖ ≤ ‖T‖*R := (T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (bound n t) (norm_nonneg _))
  obtain ⟨M,hM⟩ := hU.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  let κ := (‖T‖*R+M).toNNReal
  have fbd (n t) : ‖f n t‖ ≤ M := hM _ (inU n t)
  have lip (n : ℕ) : LipschitzWith κ (fun t => J (x n t)) := speed b F (x n) (f n) (hb n) (fbd n) (vel n)
  let w (n : ℕ) : C(ℝ,Y) := ⟨_,(lip n).continuous⟩
  have eqc := LipschitzWith.uniformEquicontinuous (fun n t => J (x n t)) κ lip
  have hJ' : IsCompactOperator J := hJ.clm_comp F.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨Z,hZ,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact (f := J.toLinearMap) hJ' R
  obtain ⟨φ,z,hφ,conv⟩ := FlowCompact.compact_paths w eqc hZ (fun n t =>
    hsub ⟨_,mem_closedBall_zero_iff.mpr (bound n t),rfl⟩)
  have low := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp conv
  have inBall (t : ℝ) : z t ∈ J '' closedBall 0 R :=
    (HilbertBall.closed_image_ball J R).mem_of_tendsto
      ((low {t} isCompact_singleton).tendsto_at (mem_singleton t))
      (.of_forall fun n => ⟨x (φ n) t,mem_closedBall_zero_iff.mpr (bound _ _),rfl⟩)
  choose v hv value using inBall
  have strong (K : Set ℝ) (hK : IsCompact K) : TendstoUniformlyOn (x ∘ φ) v atTop K := by
    apply StrongFlowLimit.strong_of_uniform_tails b F hA
    · intro ε he
      obtain ⟨N,hN⟩ := UniformActionTail.uniform_tail b F hA x f modes hf hb fbd timebound hU inU vel he
      exact ⟨N,fun n t _ => hN (φ n) t⟩
    · change TendstoUniformlyOn (fun n t => J (x (φ n) t)) (fun t => J (v t)) atTop K
      simp only [value]
      exact low K hK
  have cv := (tendstoLocallyUniformly_iff_forall_isCompact.mpr strong).continuous
    (Eventually.frequently (.of_forall fun n => finite_continuous b F hA (x (φ n)) (modes (φ n)) (lip (φ n))))
  exact ⟨φ,⟨v,cv⟩,hφ,fun t => mem_closedBall_zero_iff.mp (hv t),strong⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ForcedGraphLimit
