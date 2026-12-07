import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CurveGradient

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Integrating a unit directional gradient bound along a `C¹` curve gives a bound
by its Riemannian length. No parametrization by arclength is required. -/
theorem scalar_variation_pathELength
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {S : M → ℝ} {γ : ℝ → M} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hS : ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 S)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b))
    (hgrad : ∀ x (v : TangentSpace I x), g.inner x v v = 1 →
      (mvfderiv I S x v) ^ 2 ≤ K ^ 2) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ‖S (γ b) - S (γ a)‖ₑ ≤ ENNReal.ofReal K * pathELength I γ a b := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  rcases lt_or_eq_of_le hab with hab | rfl
  · have hcomp : ContDiffOn ℝ 1 (S ∘ γ) (Icc a b) :=
      (hS.comp_contMDiffOn hγ).contDiffOn
    refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hcomp hab.le).trans ?_
    rw [pathELength_eq_lintegral_mfderivWithin_Icc,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hd := hasDerivWithinAt_scalar_curve hab ht
      (hS.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiableOn one_ne_zero t ht)
    change HasDerivWithinAt (S ∘ γ) _ _ _ at hd
    rw [hd.derivWithin (uniqueDiffOn_Icc hab t ht)]
    let v : TangentSpace I (γ t) :=
      mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1
    have hv : ‖v‖ ^ 2 = g.inner (γ t) v v := (real_inner_self_eq_norm_sq v).symm
    have hb := linear_form_sq_le_of_unit_bound g (γ t) (mvfderiv I S (γ t)) K
      (hgrad (γ t)) v
    have hb' : ‖mvfderiv I S (γ t) v‖ ≤ K * ‖v‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
      simpa only [Real.norm_eq_abs, sq_abs, mul_pow, hv] using hb
    simpa only [ENNReal.ofReal_mul hK, ofReal_norm] using ENNReal.ofReal_le_ofReal hb'
  · simp

/-- The real-valued form of the path-length estimate, for a curve of finite length. -/
theorem scalar_variation_pathLength
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {S : M → ℝ} {γ : ℝ → M} {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (hS : ContMDiff I (modelWithCornersSelf ℝ ℝ) 1 S)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b))
    (hgrad : ∀ x (v : TangentSpace I x), g.inner x v v = 1 →
      (mvfderiv I S x v) ^ 2 ≤ K ^ 2) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    pathELength I γ a b ≠ ⊤ →
      |S (γ b) - S (γ a)| ≤ K * (pathELength I γ a b).toReal := by
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  intro hlen
  have h := scalar_variation_pathELength g hab hK hS hγ hgrad
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlen) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, toReal_enorm,
    Real.norm_eq_abs] using h'

/-- A continuous Riemannian metric gives continuous speed for a `C¹` curve. -/
theorem continuousOn_curve_speed [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    ContinuousOn (fun t => ‖mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ
      (Icc a b) t 1‖) (Icc a b) := by
  have hsec : Continuous (fun t : ℝ =>
      TotalSpace.mk' ℝ t (1 : TangentSpace (modelWithCornersSelf ℝ ℝ) t)) := by
    exact (tangentBundleModelSpaceHomeomorph (modelWithCornersSelf ℝ ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hder := hγ.continuousOn_tangentMapWithin le_rfl
    (fun t ht => (uniqueDiffOn_Icc hab t ht).uniqueMDiffWithinAt)
  have hvel : ContinuousOn (fun t => TotalSpace.mk' E (γ t)
      (mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1)) (Icc a b) :=
    hder.comp hsec.continuousOn (fun t ht => ht)
  have hsq := hvel.inner_bundle hvel
  simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hsq.sqrt

/-- A common interval can be used to calculate the speed on each of its subintervals. -/
theorem pathELength_eq_lintegral_speed_on_superinterval
    [RiemannianBundle (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    pathELength I γ c d = ∫⁻ t in Icc c d,
      ‖mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1‖ₑ := by
  rw [pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds (hac.trans_lt ht.1) (ht.2.trans_le hdb))]

/-- Every `C¹` curve on a compact parameter interval has finite Riemannian length. -/
theorem pathELength_ne_top_of_contMDiffOn [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    pathELength I γ a b ≠ ⊤ := by
  rcases lt_or_eq_of_le hab with hab | rfl
  · have h := (continuousOn_curve_speed hab hγ).integrableOn_Icc (μ := volume) |>.hasFiniteIntegral
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    apply ne_of_lt
    simpa only [HasFiniteIntegral, ← ofReal_norm, norm_norm] using h
  · simp

/-- The length of an initial segment varies continuously with its endpoint. -/
theorem continuousOn_pathLength_initial [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    ContinuousOn (fun t => (pathELength I γ a t).toReal) (Icc a b) := by
  let v := fun t => mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1
  have hint : IntegrableOn (fun t => ‖v t‖) (Icc a b) :=
    (continuousOn_curve_speed hab hγ).integrableOn_Icc
  apply (intervalIntegral.continuousOn_primitive_Icc hint).congr
  intro t ht
  dsimp only
  rw [pathELength_eq_lintegral_speed_on_superinterval (a := a) (b := b) le_rfl ht.2]
  symm
  simpa only [ofReal_norm] using integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun s => norm_nonneg (v s)))
    (hint.mono_set (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable

/-- Initial-segment length is nondecreasing along a `C¹` curve. -/
theorem monotoneOn_pathLength_initial [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 γ (Icc a b)) :
    MonotoneOn (fun t => (pathELength I γ a t).toReal) (Icc a b) := by
  have hfinite := pathELength_ne_top_of_contMDiffOn hab hγ
  intro s hs t ht hst
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top hfinite (pathELength_mono le_rfl ht.2))
  exact pathELength_mono le_rfl hst

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
