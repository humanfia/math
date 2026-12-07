-- Adapted from this LOT tree, o058/x0145 at ccb1008, FlowCompact.lean.
-- Adapted from this LOT tree, o008/x0024 at 4f740b0, FlowCompact.lean.
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Compactness of graph-bounded trajectories under spectral approximation -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCompact

open Set Filter Metric Topology
open scoped NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem interpolation_equicontinuous (J : X →L[ℝ] Y) (L : X →L[ℝ] W)
    {C : ℝ} (hC : 0 ≤ C) (interpolate : ∀ v, ‖L v‖^4 ≤ C * ‖J v‖ * ‖v‖^3)
    (x : ℕ → ℝ → X) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (hJ : UniformEquicontinuous (fun n t => J (x n t))) :
    UniformEquicontinuous (fun n t => (J (x n t),L (x n t))) := by
  rw [Metric.uniformEquicontinuous_iff] at hJ ⊢
  intro ε hε
  let D := 1+C*(2*R)^3
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨δ,hδ,small⟩ := hJ (min ε (ε^4/D)) (lt_min hε (div_pos (pow_pos hε _) hD))
  refine ⟨δ,hδ,fun s t hst n => ?_⟩
  have hj := small s t hst n
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨hj.trans_le (min_le_left ..),?_⟩
  rw [dist_eq_norm,← map_sub]
  apply lt_of_pow_lt_pow_left₀ 4 hε.le
  let z := x n s-x n t
  have hz : ‖z‖ ≤ 2*R := by linarith [norm_sub_le (x n s) (x n t),bound n s,bound n t]
  have hj' : ‖J z‖ < ε^4/D := by
    simpa only [z,map_sub,dist_eq_norm] using hj.trans_le (min_le_right ..)
  calc
    _ ≤ C*‖J z‖*‖z‖^3 := interpolate z
    _ ≤ D*‖J z‖ := by
      dsimp only [D]
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 3)
        (mul_nonneg hC (norm_nonneg (J z))),norm_nonneg (J z)]
    _ < ε^4 := by simpa [mul_comm] using (lt_div_iff₀ hD).mp hj'

/-- Pointwise precompactness and a common modulus give convergence on every compact interval. -/
theorem compact_paths_local {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (z : ℕ → C(ℝ,Z))
    (he : Equicontinuous (fun n => (z n : ℝ → Z)))
    (pointwise : ∀ t, ∃ U : Set Z, IsCompact U ∧ ∀ n, z n t ∈ U) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,Z)), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 v) := by
  let : T2Space (UniformOnFun ℝ (Z) {K : Set ℝ | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun t =>
      mem_sUnion_of_mem (mem_singleton t) isCompact_singleton)
  have hcomp : IsCompact (closure (range z)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set ℝ | IsCompact K})
      (F := fun f : C(ℝ,Z) => (f : ℝ → Z)) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K hK
      apply Equicontinuous.equicontinuousOn _ K
      intro t
      apply Metric.equicontinuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ,hδ,small⟩ := Metric.equicontinuousAt_iff.mp (he t) ε hε
      refine ⟨δ,hδ,fun u hut f => ?_⟩
      rcases f with ⟨_,n,rfl⟩
      exact small u hut n
    · intro K hK t ht
      obtain ⟨U,hU,h⟩ := pointwise t
      refine ⟨U,hU,?_⟩
      rintro _ ⟨n,rfl⟩
      exact h n
  obtain ⟨v,_,φ,hφ,hconv⟩ := hcomp.tendsto_subseq (x := z) (fun n => subset_closure (mem_range_self n))
  exact ⟨φ,v,hφ,hconv⟩

theorem compact_paths_pointwise {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (z : ℕ → C(ℝ,Z))
    (he : UniformEquicontinuous (fun n => (z n : ℝ → Z)))
    (pointwise : ∀ t, ∃ U : Set Z, IsCompact U ∧ ∀ n, z n t ∈ U) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,Z)), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 v) :=
  compact_paths_local z he.equicontinuous pointwise

/-- Equicontinuous paths with a common compact range have a subsequence
converging on every compact subset of the entire real time axis. -/
theorem compact_paths {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (z : ℕ → C(ℝ,Z))
    (he : UniformEquicontinuous (fun n => (z n : ℝ → Z))) {U : Set Z}
    (hU : IsCompact U) (contained : ∀ n t, z n t ∈ U) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,Z)), StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 v) :=
  compact_paths_pointwise z he fun t => ⟨U,hU,fun n => contained n t⟩

variable [CompleteSpace Y] [CompleteSpace W]

/-- From a common graph bound and a common modulus of continuity in the
physical norm, one subsequence converges in both norms uniformly on every
compact time interval of the entire real line. -/
theorem trajectory_subsequence (J : X →L[ℝ] Y) (L : X →L[ℝ] W)
    (hJ : IsCompactOperator J) (hL : IsCompactOperator L) {C : ℝ} (hC : 0 ≤ C)
    (interpolate : ∀ v, ‖L v‖^4 ≤ C*‖J v‖*‖v‖^3)
    (x : ℕ → ℝ → X) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (eqc : UniformEquicontinuous (fun n t => J (x n t))) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,Y × W)), StrictMono φ ∧
      ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn
        (fun n t => (J (x (φ n) t),L (x (φ n) t))) v atTop K := by
  let z n t := (J (x n t), L (x n t))
  have he : UniformEquicontinuous z := interpolation_equicontinuous J L hC interpolate x hR bound eqc
  let F (n : ℕ) : C(ℝ,Y × W) := ⟨z n, (he.equicontinuous.continuous n)⟩
  obtain ⟨U,hU,hJU⟩ := IsCompactOperator.image_closedBall_subset_compact (f := J.toLinearMap) hJ R
  obtain ⟨V,hV,hLV⟩ := IsCompactOperator.image_closedBall_subset_compact (f := L.toLinearMap) hL R
  obtain ⟨φ,v,hφ,hconv⟩ := compact_paths F he (hU.prod hV) (fun n t => by
    have hv := mem_closedBall_zero_iff.mpr (bound n t)
    exact ⟨hJU ⟨_,hv,rfl⟩,hLV ⟨_,hv,rfl⟩⟩)
  exact ⟨φ,v,hφ,ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv⟩

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.FlowCompact
