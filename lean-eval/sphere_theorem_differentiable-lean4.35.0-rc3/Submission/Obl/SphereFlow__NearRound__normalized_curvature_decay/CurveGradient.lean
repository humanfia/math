import Mathlib

/-! Scalar variation along a Riemannian curve. -/

/-! Relocated from the same-tree o083/x0300 development. -/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set Filter
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The scalar chain rule along a curve, including the endpoints of a closed interval. -/
theorem hasDerivWithinAt_scalar_curve
    {S : M → ℝ} {γ : ℝ → M} {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b)
    (hS : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) S (γ t))
    (hγ : MDifferentiableWithinAt (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t) :
    HasDerivWithinAt (fun s => S (γ s))
      (mvfderiv I S (γ t)
        (mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1)) (Icc a b) t := by
  have hu : UniqueMDiffWithinAt (modelWithCornersSelf ℝ ℝ) (Icc a b) t :=
    (uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt
  have hc := mvfderiv_comp_mfderivWithin t hS hγ hu
  have hd : DifferentiableWithinAt ℝ (S ∘ γ) (Icc a b) t :=
    (hS.comp_mdifferentiableWithinAt t hγ).differentiableWithinAt
  have he := congrArg (fun f : TangentSpace (modelWithCornersSelf ℝ ℝ) t →L[ℝ] ℝ => f 1) hc
  simp only [mvfderivWithin_eq_fderivWithin, ContinuousLinearMap.comp_apply] at he
  change HasDerivWithinAt (S ∘ γ) _ _ _
  rw [← he]
  exact hd.hasFDerivWithinAt.hasDerivWithinAt

/-- A bound on metric-unit vectors extends homogeneously to every tangent vector. -/
theorem linear_form_sq_le_of_unit_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (x : M) (f : TangentSpace I x →L[ℝ] ℝ) (K : ℝ)
    (hunit : ∀ v : TangentSpace I x, g.inner x v v = 1 → (f v) ^ 2 ≤ K ^ 2)
    (v : TangentSpace I x) : (f v) ^ 2 ≤ K ^ 2 * g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  have hq : 0 < Real.sqrt (g.inner x v v) := Real.sqrt_pos.2 (g.pos x v hv)
  let q := Real.sqrt (g.inner x v v)
  have hq0 : q ≠ 0 := hq.ne'
  have hq2 : q ^ 2 = g.inner x v v := Real.sq_sqrt (g.pos x v hv).le
  let w : TangentSpace I x := q⁻¹ • v
  have hw : g.inner x w w = 1 := by
    dsimp [w]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hq2]
    field_simp
  have hrep : v = q • w := by
    simp [w, smul_smul, hq0]
  calc
    (f v) ^ 2 = q ^ 2 * (f w) ^ 2 := by
      conv_lhs => rw [hrep, map_smul]
      simp only [smul_eq_mul, mul_pow]
    _ ≤ q ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left (hunit w hw) (sq_nonneg _)
    _ = K ^ 2 * g.inner x v v := by rw [hq2, mul_comm]

/-- A directional gradient bound controls scalar variation along a unit-speed curve. -/
theorem scalar_variation_of_unit_speed
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {S : M → ℝ} {γ : ℝ → M} {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (hS : MDifferentiable I (modelWithCornersSelf ℝ ℝ) S)
    (hγ : MDifferentiableOn (modelWithCornersSelf ℝ ℝ) I γ (Icc a b))
    (hspeed : ∀ t ∈ Icc a b, g.inner (γ t)
      (mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1)
      (mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1) = 1)
    (hgrad : ∀ x (v : TangentSpace I x), g.inner x v v = 1 →
      (mvfderiv I S x v) ^ 2 ≤ K ^ 2) :
    ∀ t ∈ Icc a b, |S (γ t) - S (γ a)| ≤ K * (t - a) := by
  have hder := fun t ht => hasDerivWithinAt_scalar_curve hab ht (hS (γ t)) (hγ t ht)
  have hbound : ∀ t ∈ Ico a b,
      ‖mvfderiv I S (γ t)
        (mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1)‖ ≤ K := by
    intro t ht
    apply (sq_le_sq₀ (norm_nonneg _) hK).mp
    simpa only [Real.norm_eq_abs, sq_abs] using
      hgrad (γ t) _ (hspeed t (Ico_subset_Icc_self ht))
  simpa only [Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' hder hbound


/-- Scalar variation for a globally differentiable curve with its usual derivative. -/
theorem scalar_variation_of_unit_speed_global
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {S : M → ℝ} {γ : ℝ → M} {a b K : ℝ} (hab : a < b) (hK : 0 ≤ K)
    (hS : MDifferentiable I (modelWithCornersSelf ℝ ℝ) S)
    (hγ : MDifferentiable (modelWithCornersSelf ℝ ℝ) I γ)
    (hspeed : ∀ t ∈ Icc a b, g.inner (γ t)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1)
    (hgrad : ∀ x (v : TangentSpace I x), g.inner x v v = 1 →
      (mvfderiv I S x v) ^ 2 ≤ K ^ 2) :
    ∀ t ∈ Icc a b, |S (γ t) - S (γ a)| ≤ K * (t - a) := by
  apply scalar_variation_of_unit_speed g hab hK hS hγ.mdifferentiableOn ?_ hgrad
  intro t ht
  rw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt) (hγ t)]
  exact hspeed t ht

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
