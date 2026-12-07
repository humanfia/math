-- Adapted from this LOT tree, o058/x0145 at 045cb13, FlowEquation.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, FlowEquation.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCompact
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.HilbertBall
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Limits of projected gradient equations on a real Hilbert graph -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowEquation

open Set Metric Filter Topology
open scoped NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Uniform limits on bounded graph balls remain actual graph sections at
each time and preserve the same bound. -/
theorem graph_limit (J : X →L[ℝ] Y) (L : X →L[ℝ] W)
    (hJ : IsCompactOperator J) (hL : IsCompactOperator L) {C : ℝ} (hC : 0 ≤ C)
    (interpolate : ∀ v, ‖L v‖^4 ≤ C*‖J v‖*‖v‖^3)
    (x : ℕ → ℝ → X) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (eqc : UniformEquicontinuous (fun n t => J (x n t))) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → X), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      Continuous (fun t => (J (v t),L (v t))) ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
        (fun n t => (J (x (φ n) t),L (x (φ n) t))) (fun t => (J (v t),L (v t))) atTop K := by
  obtain ⟨φ,z,hφ,hz⟩ := FlowCompact.trajectory_subsequence J L hJ hL hC interpolate x hR bound eqc
  have inBall (t : ℝ) : z t ∈ (J.prod L) '' closedBall 0 R :=
    (HilbertBall.closed_image_ball (J.prod L) R).mem_of_tendsto
      ((hz {t} isCompact_singleton).tendsto_at (mem_singleton t))
      (.of_forall fun n => ⟨x (φ n) t,mem_closedBall_zero_iff.mpr (bound _ _),rfl⟩)
  choose v hv he using inBall
  have h (t : ℝ) : (J (v t),L (v t)) = z t := he t
  refine ⟨φ,v,hφ,fun t => mem_closedBall_zero_iff.mp (hv t),?_,?_⟩
  · simpa only [h] using z.continuous
  · simpa only [h] using hz

omit [CompleteSpace Y] [CompleteSpace W] in
/-- Convergence in the physical norm implies convergence of any compact
observation, uniformly on the same time set. -/
theorem observe_uniform (J : X →L[ℝ] Y) (hinj : Function.Injective J)
    (D : X →L[ℝ] W) (hD : IsCompactOperator D) {x : ℕ → ℝ → X} {v : ℝ → X} {R : ℝ}
    (hbound : ∀ n t, ‖x n t‖ ≤ R) (hv : ∀ t, ‖v t‖ ≤ R) {K : Set ℝ}
    (h : TendstoUniformlyOn (fun n t => J (x n t)) (fun t => J (v t)) atTop K) :
    TendstoUniformlyOn (fun n t => D (x n t)) (fun t => D (v t)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,small⟩ := HilbertBall.observable_modulus J hinj D hD (2*R) hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with n hn t ht
  rw [dist_eq_norm,← map_sub]
  apply small
  · linarith [norm_sub_le (v t) (x n t),hbound n t,hv t]
  · simpa only [map_sub,dist_eq_norm] using hn t ht

omit [CompleteSpace X] [CompleteSpace Y] in
theorem gradient_bound (A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y) (f : Y) {M R : ℝ}
    (hf : ‖f‖ ≤ M) (hR : 0 ≤ R) {v : X} (hv : ‖v‖ ≤ R) :
    ‖A v + B v v + f‖ ≤ ‖A‖*R + ‖B‖*R*R + M := by
  have hA : ‖A v‖ ≤ ‖A‖*R := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg A))
  have hB : ‖B v v‖ ≤ ‖B‖*R*R := by
    apply ((B v).le_opNorm v).trans
    apply mul_le_mul _ hv (norm_nonneg v) (mul_nonneg (norm_nonneg B) hR)
    exact (B.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add hA hB) hf))

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Every graph-bounded projected solution has uniformly bounded physical
speed, independently of the rank of the contracting projections. -/
theorem gradient_lipschitz (J A : X →L[ℝ] Y) (B : X →L[ℝ] X →L[ℝ] Y)
    (P : ℕ → Y →L[ℝ] Y) (hP : ∀ n y, ‖P n y‖ ≤ ‖y‖) (f : ℝ → Y)
    {M R : ℝ} (hf : ∀ t, ‖f t‖ ≤ M) (hR : 0 ≤ R)
    (x : ℕ → ℝ → X) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (velocity : ∀ n t, HasDerivAt (fun s => J (x n s))
      (-(P n (A (x n t) + B (x n t) (x n t) + f t))) t) :
    ∀ n, LipschitzWith ((‖A‖*R + ‖B‖*R*R + M).toNNReal) (fun t => J (x n t)) := by
  let D := ‖A‖*R + ‖B‖*R*R + M
  intro n
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (velocity n t).differentiableAt)
  intro t
  change ‖deriv _ t‖ ≤ (D.toNNReal:ℝ)
  rw [(velocity n t).deriv, norm_neg]
  exact ((hP n _).trans (gradient_bound A B _ (hf t) hR (bound n t))).trans (Real.le_coe_toNNReal D)

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowEquation
