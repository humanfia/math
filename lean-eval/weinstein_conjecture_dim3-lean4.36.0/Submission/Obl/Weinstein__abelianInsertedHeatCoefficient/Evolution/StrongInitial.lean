import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution.SpatialKernels

/-! # Strong initial values for uniformly bounded continuous rows -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution

open Filter Set MeasureTheory
open scoped Topology

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SecondCountableTopologyEither X V] (μ : Measure X) [IsFiniteMeasure μ]

/-- Pointwise convergence of continuous rows uniformly bounded at small positive times
gives convergence of the rows in the physical square-integrable norm. -/
theorem toLp_initial (u : ℝ → C(X,V)) (v : C(X,V))
    (h : ∀ x, Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x)))
    {C : ℝ} (hb : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ‖u t x‖ ≤ C) :
    Tendsto (fun t => ContinuousMap.toLp 2 μ ℝ (u t)) (𝓝[>] 0)
      (𝓝 (ContinuousMap.toLp 2 μ ℝ v)) := by
  let d (t : ℝ) (x : X) := ‖u t x - v x‖^2
  have hm (t : ℝ) : AEStronglyMeasurable (d t) μ :=
    (((u t).continuous.sub v.continuous).norm.pow 2).aestronglyMeasurable
  have hb' : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ, ‖d t x‖ ≤ (C+‖v‖)^2 := by
    filter_upwards [hb] with t ht
    apply Eventually.of_forall
    intro x
    dsimp only [d]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add (ht x) (v.norm_coe_le_norm x))) 2
  have hlim (x : X) : Tendsto (fun t => d t x) (𝓝[>] 0) (𝓝 0) := by
    simpa [d] using (((h x).sub (tendsto_const_nhds (x := v x))).norm.pow 2)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (f := fun _ => (0:ℝ)) (fun _ => (C+‖v‖)^2) (Eventually.of_forall hm)
    hb' (integrable_const _) (Eventually.of_forall hlim)
  simp only [integral_zero] at hi
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hnorm (t : ℝ) : ‖ContinuousMap.toLp 2 μ ℝ (u t) - ContinuousMap.toLp 2 μ ℝ v‖^2 =
      ∫ x, d t x ∂μ := by
    rw [← map_sub, SpatialKernels.toLp_norm_sq]
    rfl
  simp_rw [← hnorm] at hi
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hi.sqrt

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Evolution
