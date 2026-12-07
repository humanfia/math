-- Adapted from this LOT tree, o058/x0147 at 7a7615f, GalerkinCompactness.lean.
-- Adapted from this LOT tree, o028/x0139 at 28a70e1, GalerkinCompactness.lean.
-- Adapted from this LOT tree, o008/x0087 at 2551309, GalerkinCompactness.lean.
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-! # Limits of projected equations on a compactly embedded graph domain -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.Galerkin

open Set Filter Metric Function
open scoped Topology

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Strongly convergent contractions also converge on a varying right hand side. -/
theorem projected_tendsto_of_limit (Q : Y →L[ℝ] Y) (P : ℕ → Y →L[ℝ] Y) (contract : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (strong : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 (Q y))) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {y : ℕ → Y} {z : Y} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => P (φ n) (y n)) atTop (𝓝 (Q z)) := by
  have hdiff : Tendsto (fun n => P (φ n) (y n - z)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => contract (φ n) _) <|
      (tendsto_iff_norm_sub_tendsto_zero.mp hy)
  simpa only [map_sub,sub_add_cancel,zero_add,comp_def] using hdiff.add ((strong z).comp hφ)

/-- A graph bound gives subsequential strong convergence for projected near-zeros
when the nonlinear part factors continuously through a compact embedding. -/
theorem subsequence_of_limit (Q : Y →L[ℝ] Y) (J T : X →L[ℝ] Y) (L : X →L[ℝ] W)
    (graph : ∀ x, ‖x‖^2 = ‖J x‖^2 + ‖T x‖^2) (hJ : IsCompactOperator J)
    (hL : IsCompactOperator L) (q : W → Y) (hq : Continuous q)
    (P : ℕ → Y →L[ℝ] Y) (contract : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (strong : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 (Q y)))
    (x : ℕ → X) {R : ℝ} (bounded : ∀ n, ‖x n‖ ≤ R) (f : ℕ → Y) {f₀ : Y}
    (hf : Tendsto f atTop (𝓝 f₀)) (fixed : ∀ n, P n (T (x n)) = T (x n))
    (residual : Tendsto (fun n => P n (T (x n) + q (L (x n)) - f n)) atTop (𝓝 0)) :
    ∃ (v : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 v) ∧ T v + Q (q (L v)) = Q f₀ := by
  obtain ⟨K,hK,hinc⟩ := hJ.image_closedBall_subset_compact R
  obtain ⟨S,hS,hvec⟩ := hL.image_closedBall_subset_compact R
  obtain ⟨⟨j,l⟩,_,φ,hφ,hpair⟩ := (hK.prod hS).tendsto_subseq (x := fun n => (J (x n),L (x n)))
    (fun n => ⟨hinc ⟨x n,mem_closedBall_zero_iff.mpr (bounded n),rfl⟩,
               hvec ⟨x n,mem_closedBall_zero_iff.mpr (bounded n),rfl⟩⟩)
  have hj : Tendsto (fun n => J (x (φ n))) atTop (𝓝 j) := continuous_fst.continuousAt.tendsto.comp hpair
  have hl : Tendsto (fun n => L (x (φ n))) atTop (𝓝 l) := continuous_snd.continuousAt.tendsto.comp hpair
  have ht : Tendsto (fun n => T (x (φ n))) atTop (𝓝 (Q (f₀ - q l))) := by
    have h := projected_tendsto_of_limit Q P contract strong hφ.tendsto_atTop
      ((hf.comp hφ.tendsto_atTop).sub (hq.continuousAt.tendsto.comp hl))
    have both := (residual.comp hφ.tendsto_atTop).add h
    rw [zero_add] at both
    apply both.congr'
    exact Eventually.of_forall fun n => by
      change P (φ n) (T (x (φ n)) + q (L (x (φ n))) - f (φ n)) + P (φ n) (f (φ n) - q (L (x (φ n)))) = _
      rw [← map_add,show T (x (φ n)) + q (L (x (φ n))) - f (φ n) + (f (φ n) - q (L (x (φ n)))) = T (x (φ n)) by abel,fixed]
  have hgraph (v w : X) : dist v w ≤ dist (J v) (J w) + dist (T v) (T w) := by
    simp only [dist_eq_norm,← map_sub]
    apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith only [graph (v-w),mul_nonneg (norm_nonneg (J (v-w))) (norm_nonneg (T (v-w)))]
  have hc : CauchySeq (x ∘ φ) := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hj.cauchySeq (ε/2) (half_pos hε)
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/2) (half_pos hε)
    refine ⟨max N M,fun m hm n hn => ?_⟩
    exact (hgraph _ _).trans_lt <| (add_lt_add (hN m ((le_max_left ..).trans hm) n ((le_max_left ..).trans hn))
      (hM m ((le_max_right ..).trans hm) n ((le_max_right ..).trans hn))).trans_eq (add_halves ε)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v,φ,hφ,hv,?_⟩
  have h₁ : T v = Q (f₀ - q l) := tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hv) ht
  have h₂ : L v = l := tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hv) hl
  rw [h₁,h₂,map_sub,sub_add_cancel]

/-- A graph bound gives subsequential strong convergence for projected near-zeros
when the nonlinear part factors continuously through a compact embedding. -/
theorem subsequence (J T : X →L[ℝ] Y) (L : X →L[ℝ] W)
    (graph : ∀ x, ‖x‖^2 = ‖J x‖^2 + ‖T x‖^2) (hJ : IsCompactOperator J)
    (hL : IsCompactOperator L) (q : W → Y) (hq : Continuous q)
    (P : ℕ → Y →L[ℝ] Y) (contract : ∀ n y, ‖P n y‖ ≤ ‖y‖)
    (strong : ∀ y, Tendsto (fun n => P n y) atTop (𝓝 y))
    (x : ℕ → X) {R : ℝ} (bounded : ∀ n, ‖x n‖ ≤ R) (f : ℕ → Y) {f₀ : Y}
    (hf : Tendsto f atTop (𝓝 f₀)) (fixed : ∀ n, P n (T (x n)) = T (x n))
    (residual : Tendsto (fun n => P n (T (x n) + q (L (x n)) - f n)) atTop (𝓝 0)) :
    ∃ (v : X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 v) ∧ T v + q (L v) = f₀ :=
  subsequence_of_limit (ContinuousLinearMap.id ℝ Y) J T L graph hJ hL q hq P contract strong x bounded f hf fixed residual

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.Galerkin
