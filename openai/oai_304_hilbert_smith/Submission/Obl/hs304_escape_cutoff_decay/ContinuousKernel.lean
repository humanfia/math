import Submission.Obl.hs304_escape_cutoff_decay.CompactFeatureOperator
import Submission.Obl.hs304_escape_cutoff_decay.L2KernelBound

namespace Submission.Obl.hs304_escape_cutoff_decay

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- The rows of a continuous kernel, considered in `L²`. -/
noncomputable def continuousKernelFeature (k : C(X × X, ℝ)) : C(X, Lp ℝ 2 μ) where
  toFun x := ContinuousMap.toLp 2 μ ℝ (k.curry x)
  continuous_toFun := (ContinuousMap.toLp 2 μ ℝ).continuous.comp k.curry.continuous

/-- The continuous representative of the kernel applied to an `L²` vector. -/
noncomputable def continuousKernelApply (k : C(X × X, ℝ)) (u : Lp ℝ 2 μ) : X →ᵇ ℝ :=
  featureEvaluation (continuousKernelFeature μ k) u

/-- The integral operator associated to a continuous real kernel. -/
noncomputable def continuousKernelOperator (k : C(X × X, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℝ).comp
    (featureEvaluation (continuousKernelFeature μ k))

omit [SecondCountableTopology X] in
theorem continuousKernelOperator_compact (k : C(X × X, ℝ)) :
    IsCompactOperator (continuousKernelOperator μ k) :=
  (featureEvaluation_isCompactOperator (continuousKernelFeature μ k)).clm_comp
    (BoundedContinuousFunction.toLp 2 μ ℝ)

omit [SecondCountableTopology X] in
lemma continuousKernelApply_apply (k : C(X × X, ℝ)) (u : Lp ℝ 2 μ) (x : X) :
    continuousKernelApply μ k u x = ∫ t, u t * k (x, t) ∂μ := by
  rw [continuousKernelApply, featureEvaluation_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (k.curry x)] with t ht
  change inner ℝ ((ContinuousMap.toLp 2 μ ℝ (k.curry x)) t) (u t) = u t * k (x, t)
  rw [Real.inner_apply, ht]
  exact mul_comm _ _

lemma continuousKernelOperator_ae (k : C(X × X, ℝ)) (u : Lp ℝ 2 μ) :
    continuousKernelOperator μ k u =ᵐ[μ] fun x => ∫ t, u t * k (x, t) ∂μ := by
  have hc := BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (continuousKernelApply μ k u)
  exact hc.trans (ae_of_all _ (continuousKernelApply_apply μ k u))

omit [SecondCountableTopology X] in
lemma continuousKernel_row_integrable (k : C(X × X, ℝ)) (u : Lp ℝ 2 μ) (x : X) :
    Integrable (fun t => u t * k (x, t)) μ := by
  apply ((Lp.memLp u).integrable (by norm_num)).mul_bdd
    ((k.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  exact ae_of_all _ (fun t => k.norm_coe_le_norm (x, t))

lemma continuousKernelOperator_inner (k : C(X × X, ℝ)) (u v : Lp ℝ 2 μ) :
    ⟪u, continuousKernelOperator μ k v⟫_ℝ =
      ∫ x, ∫ t, u x * v t * k (x, t) ∂μ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x, u x * (∫ t, v t * k (x, t) ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [continuousKernelOperator_ae μ k v] with x hx
      rw [Real.inner_apply, hx]
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      dsimp only
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun t => by ring)

theorem continuousKernelOperator_symmetric (k : C(X × X, ℝ))
    (hsym : ∀ x t, k (x, t) = k (t, x)) :
    ∀ u v : Lp ℝ 2 μ,
      ⟪u, continuousKernelOperator μ k v⟫_ℝ = ⟪continuousKernelOperator μ k u, v⟫_ℝ := by
  intro u v
  have hprod : Integrable (fun p : X × X => u p.1 * v p.2 * k p) (μ.prod μ) := by
    apply (((Lp.memLp u).integrable (by norm_num)).mul_prod
      ((Lp.memLp v).integrable (by norm_num))).mul_bdd k.continuous.aestronglyMeasurable
    exact ae_of_all _ k.norm_coe_le_norm
  calc
    _ = ∫ x, ∫ t, u x * v t * k (x, t) ∂μ ∂μ := continuousKernelOperator_inner μ k u v
    _ = ∫ t, ∫ x, u x * v t * k (x, t) ∂μ ∂μ := integral_integral_swap hprod
    _ = ∫ t, ∫ x, v t * u x * k (t, x) ∂μ ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp only; rw [hsym x t]; ring)
    _ = ⟪v, continuousKernelOperator μ k u⟫_ℝ := (continuousKernelOperator_inner μ k v u).symm
    _ = _ := real_inner_comm _ _

/-- The energy of a kernel bounded above by one is at most one on
nonnegative probability densities. -/
theorem continuousKernelOperator_quadratic_le_one (k : C(X × X, ℝ))
    (hk : ∀ x t, k (x, t) ≤ 1) (u : Lp ℝ 2 μ)
    (hupos : ∀ᵐ x ∂μ, 0 ≤ u x) (humass : ∫ x, u x ∂μ = 1) :
    ⟪u, continuousKernelOperator μ k u⟫_ℝ ≤ 1 := by
  apply L2_quadratic_le_one_of_kernel_formula μ (continuousKernelOperator μ k)
    (fun x t => k (x, t)) ?_ ?_ hk (continuousKernelOperator_ae μ k) u hupos humass
  · intro x
    exact (k.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x
    exact ⟨‖k‖, fun t => k.norm_coe_le_norm (x, t)⟩

end Submission.Obl.hs304_escape_cutoff_decay
