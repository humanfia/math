import Mathlib

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology
open scoped InnerProductSpace BoundedContinuousFunction

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairing against a continuous compact family of Hilbert-space vectors. -/
noncomputable def featureEvaluation (k : C(X, E)) : E →L[ℝ] (X →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun u := BoundedContinuousFunction.mkOfCompact
        ⟨fun x => ⟪k x, u⟫_ℝ, k.continuous.inner continuous_const⟩
      map_add' u v := by ext x; exact inner_add_right _ _ _
      map_smul' a u := by ext x; exact real_inner_smul_right _ _ _ }
    ‖k‖ (fun u => by
      apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg k) (norm_nonneg u))).mpr
      intro x
      change ‖⟪k x, u⟫_ℝ‖ ≤ ‖k‖ * ‖u‖
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (k.norm_coe_le_norm x) (norm_nonneg u)))

lemma featureEvaluation_apply (k : C(X, E)) (u : E) (x : X) :
    featureEvaluation k u x = ⟪k x, u⟫_ℝ := rfl

/-- Arzelà--Ascoli makes the feature evaluation map compact. -/
theorem featureEvaluation_isCompactOperator (k : C(X, E)) :
    IsCompactOperator (featureEvaluation k) := by
  let A : Set (X →ᵇ ℝ) := featureEvaluation k '' Metric.closedBall (0 : E) 1
  have hvalues : ∀ f : X →ᵇ ℝ, ∀ x : X, f ∈ A → f x ∈ Icc (-‖k‖) ‖k‖ := by
    intro f x hf
    obtain ⟨u, hu, rfl⟩ := hf
    have hule : ‖u‖ ≤ 1 := by simpa using hu
    have hval : |⟪k x, u⟫_ℝ| ≤ ‖k‖ := by
      calc
        _ ≤ ‖k x‖ * ‖u‖ := by
          simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (k x) u)
        _ ≤ ‖k‖ * 1 := mul_le_mul (k.norm_coe_le_norm x) hule
          (norm_nonneg _) (norm_nonneg _)
        _ = ‖k‖ := mul_one _
    exact abs_le.mp hval
  have heq : Equicontinuous ((↑) : A → X → ℝ) := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have hnear : ∀ᶠ y in nhds x, dist (k x) (k y) < ε := by
      have hc : Continuous (fun y => dist (k x) (k y)) := continuous_const.dist k.continuous
      exact (hc.continuousAt (x := x)).preimage_mem_nhds (by simpa using Iio_mem_nhds hε)
    filter_upwards [hnear] with y hy
    intro f
    obtain ⟨u, hu, huf⟩ := f.property
    have hule : ‖u‖ ≤ 1 := by simpa using hu
    change dist (f.1 x) (f.1 y) < ε
    rw [← huf]
    change dist ⟪k x, u⟫_ℝ ⟪k y, u⟫_ℝ < ε
    calc
      _ = ‖⟪k x - k y, u⟫_ℝ‖ := by rw [dist_eq_norm, inner_sub_left]
      _ ≤ ‖k x - k y‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ ‖k x - k y‖ * 1 := mul_le_mul_of_nonneg_left hule (norm_nonneg _)
      _ < ε := by simpa only [mul_one, dist_eq_norm] using hy
  have hcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Icc (-‖k‖) ‖k‖) isCompact_Icc A hvalues heq
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
  exact ⟨Metric.closedBall (0 : E) 1, Metric.closedBall_mem_nhds _ (by norm_num),
    closure A, hcompact, subset_closure⟩

end Submission.Obl.hs304_escape_cutoff_decay
