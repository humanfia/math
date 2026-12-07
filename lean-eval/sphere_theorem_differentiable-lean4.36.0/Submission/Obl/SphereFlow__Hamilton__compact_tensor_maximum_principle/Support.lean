import Mathlib

namespace Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle

open Set Metric
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A nearest point supplies a supporting functional and a bound valid at every point. -/
theorem exists_support (F : Set E) (hF : IsClosed F) (hcv : Convex ℝ F)
    (hne : F.Nonempty) (x : E) :
    ∃ y ∈ F, ‖x - y‖ = infDist x F ∧
      (∀ v ∈ F, inner ℝ (x - y) (v - y) ≤ 0) ∧
      (∀ v : E, inner ℝ (x - y) (v - y) ≤ ‖x - y‖ * infDist v F) := by
  obtain ⟨y, hy, hdist⟩ := hF.exists_infDist_eq_dist hne x
  have hnorm : ‖x - y‖ = infDist x F := by simpa [dist_eq_norm] using hdist.symm
  have hsupp : ∀ v ∈ F, inner ℝ (x - y) (v - y) ≤ 0 := by
    apply (norm_eq_iInf_iff_real_inner_le_zero hcv hy).mp
    simpa [infDist_eq_iInf, dist_eq_norm] using hnorm
  refine ⟨y, hy, hnorm, hsupp, ?_⟩
  intro v
  obtain ⟨w, hw, hw_dist⟩ := hF.exists_infDist_eq_dist hne v
  calc
    inner ℝ (x - y) (v - y) =
        inner ℝ (x - y) (v - w) + inner ℝ (x - y) (w - y) := by
      rw [← inner_add_right]
      congr 1
      abel
    _ ≤ inner ℝ (x - y) (v - w) := by linarith [hsupp w hw]
    _ ≤ ‖x - y‖ * ‖v - w‖ := real_inner_le_norm _ _
    _ = ‖x - y‖ * infDist v F := by rw [hw_dist, dist_eq_norm]

/-- At a maximum on a time interval, the derivative from the left is nonnegative. -/
theorem derivative_nonneg_at_max {f : ℝ → ℝ} {a b d : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hmax : IsMaxOn f (Icc 0 b) a)
    (hd : HasDerivWithinAt f d (Icc 0 b) a) : 0 ≤ d := by
  have hseg : segment ℝ a 0 ⊆ Icc 0 b := by
    rw [segment_symm, segment_eq_Icc ha.le]
    exact Icc_subset_Icc le_rfl hab
  have hcone := sub_mem_posTangentConeAt_of_segment_subset hseg
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd hcone
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, zero_sub] at h
  nlinarith

/-- Forward ODE invariance forces the vector field into every supporting half-space. -/
theorem reaction_support_nonpos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (Q : V → V) (hQ : ContDiff ℝ 1 Q) (F : Set V)
    (hinv : ∀ (R : ℝ → V) (c : ℝ), R 0 ∈ F →
      (∀ s ∈ Icc 0 c, HasDerivWithinAt R (Q (R s)) (Icc 0 c) s) →
      ∀ s ∈ Icc 0 c, R s ∈ F)
    (y : V) (hy : y ∈ F) (L : V →L[ℝ] ℝ)
    (hL : ∀ v ∈ F, L v ≤ L y) : L (Q y) ≤ 0 := by
  obtain ⟨R, hR0, ε, hε, hR⟩ :=
    (hQ.contDiffAt (x := y)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hsol : ∀ s ∈ Icc 0 (ε / 2),
      HasDerivWithinAt R (Q (R s)) (Icc 0 (ε / 2)) s := by
    intro s hs
    exact (hR s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivWithinAt
  have hmem := hinv R (ε / 2) (hR0.symm ▸ hy) hsol
  have hmax : IsMaxOn (fun s => L (R s)) (Icc 0 (ε / 2)) 0 := by
    intro s hs
    change L (R s) ≤ L (R 0)
    rw [hR0]
    exact hL _ (hmem s hs)
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
    (hsol 0 ⟨le_rfl, by positivity⟩)
  have hseg : segment ℝ (0 : ℝ) (ε / 2) ⊆ Icc 0 (ε / 2) := by
    rw [segment_eq_Icc (by positivity : (0 : ℝ) ≤ ε / 2)]
  have h := hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos hd
    (sub_mem_posTangentConeAt_of_segment_subset hseg)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sub_zero, hR0] at h
  nlinarith

end Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle
