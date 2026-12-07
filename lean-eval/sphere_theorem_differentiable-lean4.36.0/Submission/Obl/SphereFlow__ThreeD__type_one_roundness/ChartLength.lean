import Mathlib
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartMetricDef

set_option maxSynthPendingDepth 3

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace ChartMetric

open Set Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  [T2Space M] [CompactSpace M] in
/-- The norm of a tangent vector for the Riemannian structure given by `g`. -/
theorem norm_tangentSpace_eq (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (v : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ‖v‖ = √(g.inner x v v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  exact norm_eq_sqrt_real_inner v

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- A chart vector field pushed forward by the inverse chart is a continuous section. -/
theorem continuousOn_chartDeriv_section {X : Type*} [TopologicalSpace X] (p : M) {s : Set X}
    {U W : X → E} (hU : ContinuousOn U s) (hUt : ∀ x ∈ s, U x ∈ (extChartAt I p).target)
    (hW : ContinuousOn W s) :
    ContinuousOn (fun x => (TotalSpace.mk' E ((extChartAt I p).symm (U x))
      (chartDeriv (I := I) p (U x) (W x)) : TangentBundle I M)) s := by
  have hb : ∀ x ∈ s, (extChartAt I p).symm (U x) ∈ (chartAt H p).source := fun x hx => by
    have := (extChartAt I p).map_target (hUt x hx)
    rwa [extChartAt_source] at this
  have h1 : ContinuousOn (fun x => ((extChartAt I p).symm (U x), W x)) s :=
    ((continuousOn_extChartAt_symm p).comp hU (fun x hx => hUt x hx)).prodMk hW
  have h2 := (trivializationAt E (TangentSpace I : M → Type _) p).continuousOn_symm.comp h1
    (fun x hx => ⟨hb x hx, mem_univ _⟩)
  refine h2.congr (fun x hx => ?_)
  simp only [Function.comp_apply]
  congr 1
  rw [← Trivialization.symmL_apply (R := ℝ) _ (hb x hx),
    TangentBundle.symmL_trivializationAt (hb x hx), (extChartAt I p).right_inv (hUt x hx)]
  rfl

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The coordinate expression of a continuous metric is continuous on the chart target. -/
theorem continuousOn_chartMetric (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x))) (p : M) :
    ContinuousOn (chartMetric g p) (extChartAt I p).target := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  refine continuousOn_clm_apply.2 (fun v => continuousOn_clm_apply.2 (fun w => ?_))
  have hv := continuousOn_chartDeriv_section (I := I) p (U := fun u => u) (W := fun _ => v)
    continuousOn_id (fun u hu => hu) continuousOn_const
  have hw := continuousOn_chartDeriv_section (I := I) p (U := fun u => u) (W := fun _ => w)
    continuousOn_id (fun u hu => hu) continuousOn_const
  refine (ContinuousOn.inner_bundle hv hw).congr (fun u _ => ?_)
  rw [chartMetric_apply]
  rfl

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- (1) Length of a C¹ path inside a chart source, in chart coordinates. -/
theorem pathELength_eq_chart_integral (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {σ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 σ (Icc a b))
    (hsrc : ∀ s ∈ Icc a b, σ s ∈ (extChartAt I p).source) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ContDiffOn ℝ 1 (extChartAt I p ∘ σ) (Icc a b) ∧
    pathELength I σ a b = ENNReal.ofReal (∫ s in a..b,
      √(chartMetric g p (extChartAt I p (σ s)) (derivWithin (extChartAt I p ∘ σ) (Icc a b) s)
        (derivWithin (extChartAt I p ∘ σ) (Icc a b) s))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have hζ : ContDiffOn ℝ 1 (extChartAt I p ∘ σ) (Icc a b) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine contMDiffOn_extChartAt.comp hσ (fun s hs => ?_)
    have := hsrc s hs
    rwa [extChartAt_source] at this
  refine ⟨hζ, ?_⟩
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab'
  have htgt : ∀ s ∈ Icc a b, extChartAt I p (σ s) ∈ (extChartAt I p).target :=
    fun s hs => (extChartAt I p).map_source (hsrc s hs)
  have hinv : ∀ s ∈ Icc a b, (extChartAt I p).symm (extChartAt I p (σ s)) = σ s :=
    fun s hs => (extChartAt I p).left_inv (hsrc s hs)
  -- the derivative of `σ` in terms of the chart curve
  have hD : ∀ s ∈ Icc a b, (mfderivWithin 𝓘(ℝ, ℝ) I σ (Icc a b) s 1 : E) =
      chartDeriv (I := I) p (extChartAt I p (σ s))
        (derivWithin (extChartAt I p ∘ σ) (Icc a b) s) := by
    intro s hs
    have h1 := mfderivWithin_congr (I := 𝓘(ℝ, ℝ)) (I' := I) (s := Icc a b) (x := s)
      (f₁ := σ) (f := (extChartAt I p).symm ∘ (extChartAt I p ∘ σ))
      (fun x hx => (hinv x hx).symm) (hinv s hs).symm
    have h2 : mfderivWithin 𝓘(ℝ, ℝ) I ((extChartAt I p).symm ∘ (extChartAt I p ∘ σ)) (Icc a b) s =
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (extChartAt I p (σ s))).comp
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (extChartAt I p ∘ σ) (Icc a b) s) := by
      apply mfderivWithin_comp
      · exact mdifferentiableWithinAt_extChartAt_symm (htgt s hs)
      · exact ((contMDiffOn_iff_contDiffOn.2 hζ).mdifferentiableOn one_ne_zero) s hs
      · intro x hx; exact extChartAt_target_subset_range p (htgt x hx)
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]; exact hU s hs
    rw [h1, h2]
    simp only [ContinuousLinearMap.comp_apply]
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  have key : ∀ x y : M, x = y → ∀ v w : E, g.inner x v w = g.inner y v w := by
    rintro x _ rfl v w; rfl
  have hnorm : ∀ s ∈ Icc a b, ‖mfderivWithin 𝓘(ℝ, ℝ) I σ (Icc a b) s 1‖ₑ =
      ENNReal.ofReal (√(chartMetric g p (extChartAt I p (σ s))
        (derivWithin (extChartAt I p ∘ σ) (Icc a b) s)
        (derivWithin (extChartAt I p ∘ σ) (Icc a b) s))) := by
    intro s hs
    rw [← ofReal_norm, norm_tangentSpace_eq g, chartMetric_apply, hD s hs]
    rw [key _ _ (hinv s hs)]
  have hcont : ContinuousOn (fun s => √(chartMetric g p (extChartAt I p (σ s))
      (derivWithin (extChartAt I p ∘ σ) (Icc a b) s)
      (derivWithin (extChartAt I p ∘ σ) (Icc a b) s))) (Icc a b) := by
    have hG := continuousOn_chartMetric g hg p
    have h1 : ContinuousOn (fun s => chartMetric g p (extChartAt I p (σ s))) (Icc a b) :=
      hG.comp hζ.continuousOn (fun s hs => htgt s hs)
    have h2 := hζ.continuousOn_derivWithin hU le_rfl
    exact ((h1.clm_apply h2).clm_apply h2).sqrt
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, setLIntegral_congr_fun measurableSet_Icc hnorm,
    ← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
      (ae_of_all _ (fun s => Real.sqrt_nonneg _)),
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- (2) Length of a C¹ chart curve. -/
theorem pathELength_chart_curve (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {z : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hz : ContDiffOn ℝ 1 z (Icc a b)) (hzt : ∀ s ∈ Icc a b, z s ∈ (extChartAt I p).target) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 ((extChartAt I p).symm ∘ z) (Icc a b) ∧
    pathELength I ((extChartAt I p).symm ∘ z) a b = ENNReal.ofReal (∫ s in a..b,
      √(chartMetric g p (z s) (derivWithin z (Icc a b) s) (derivWithin z (Icc a b) s))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 ((extChartAt I p).symm ∘ z) (Icc a b) :=
    (contMDiffOn_extChartAt_symm p).comp (contMDiffOn_iff_contDiffOn.2 hz) (fun s hs => hzt s hs)
  refine ⟨hσ, ?_⟩
  have hsrc : ∀ s ∈ Icc a b, ((extChartAt I p).symm ∘ z) s ∈ (extChartAt I p).source :=
    fun s hs => (extChartAt I p).map_target (hzt s hs)
  have heq : EqOn (extChartAt I p ∘ ((extChartAt I p).symm ∘ z)) z (Icc a b) :=
    fun s hs => (extChartAt I p).right_inv (hzt s hs)
  rw [(pathELength_eq_chart_integral g hg p hab hσ hsrc).2]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hab] at hs
  have e1 : extChartAt I p (((extChartAt I p).symm ∘ z) s) = z s := heq hs
  have e2 : derivWithin (extChartAt I p ∘ ((extChartAt I p).symm ∘ z)) (Icc a b) s =
      derivWithin z (Icc a b) s := derivWithin_congr heq (heq hs)
  simp only [e1, e2]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- (3) The distance is at most the length of the straight chart segment. -/
theorem riemannianEDist_le_segment (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {u w : E} (hseg : segment ℝ u w ⊆ (extChartAt I p).target) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w) ≤
      ENNReal.ofReal (∫ τ in (0:ℝ)..1, √(chartMetric g p (u + τ • (w - u)) (w - u) (w - u))) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have hz : ContDiffOn ℝ 1 (fun τ : ℝ => u + τ • (w - u)) (Icc 0 1) := by
    apply ContDiff.contDiffOn
    fun_prop
  have hzt : ∀ s ∈ Icc (0:ℝ) 1, (fun τ : ℝ => u + τ • (w - u)) s ∈ (extChartAt I p).target := by
    intro s hs
    apply hseg
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  obtain ⟨hσ, hL⟩ := pathELength_chart_curve g hg p zero_le_one hz hzt
  calc riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w)
      ≤ pathELength I ((extChartAt I p).symm ∘ (fun τ : ℝ => u + τ • (w - u))) 0 1 :=
        riemannianEDist_le_pathELength hσ (by simp) (by simp) zero_le_one
    _ = _ := hL
    _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        have hd : derivWithin (fun τ : ℝ => u + τ • (w - u)) (Icc 0 1) s = w - u := by
          have : HasDerivAt (fun τ : ℝ => u + τ • (w - u)) (w - u) s := by
            simpa using ((hasDerivAt_id s).smul_const (w - u)).const_add u
          exact this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
        simp only [hd]

/-- Cauchy–Schwarz for a symmetric positive semidefinite bilinear form. -/
theorem bilin_le_sqrt_mul_sqrt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hBs : ∀ v w, B v w = B w v) (hBn : ∀ v, 0 ≤ B v v) (v w : F) :
    B v w ≤ √(B v v) * √(B w w) := by
  have h : ∀ t : ℝ, 0 ≤ B w w * (t * t) + 2 * B v w * t + B v v := by
    intro t
    have := hBn (v + t • w)
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul] at this
    rw [hBs w v] at this
    nlinarith [this]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  have h2 : (B v w) ^ 2 ≤ B v v * B w w := by nlinarith
  rw [← Real.sqrt_mul (hBn v)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h2)

/-- For a symmetric positive semidefinite bilinear form, the associated seminorm of an integral
is at most the integral of the seminorm. -/
theorem sqrt_bilin_integral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F]
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hBs : ∀ v w, B v w = B w v) (hBn : ∀ v, 0 ≤ B v v)
    {f : ℝ → F} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) ≤ ∫ s in a..b, √(B (f s) (f s)) := by
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hsq : ContinuousOn (fun s => √(B (f s) (f s))) (Icc a b) :=
    ((B.continuous.comp_continuousOn hf).clm_apply hf).sqrt
  have hI : 0 ≤ ∫ s in a..b, √(B (f s) (f s)) :=
    intervalIntegral.integral_nonneg hab (fun s _ => Real.sqrt_nonneg _)
  have h1 : B (∫ s in a..b, f s) (∫ s in a..b, f s) =
      ∫ s in a..b, B (∫ s in a..b, f s) (f s) :=
    ((B (∫ s in a..b, f s)).intervalIntegral_comp_comm hfi).symm
  have h2 : ∫ s in a..b, B (∫ s in a..b, f s) (f s) ≤
      ∫ s in a..b, √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) * √(B (f s) (f s)) := by
    apply intervalIntegral.integral_mono_on hab
    · exact ((B (∫ s in a..b, f s)).continuous.comp_continuousOn hf).intervalIntegrable_of_Icc hab
    · exact (continuousOn_const.mul hsq).intervalIntegrable_of_Icc hab
    · intro s _
      exact bilin_le_sqrt_mul_sqrt hBs hBn _ (f s)
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 : √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) *
      √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) ≤
      √(B (∫ s in a..b, f s) (∫ s in a..b, f s)) * ∫ s in a..b, √(B (f s) (f s)) := by
    rw [Real.mul_self_sqrt (hBn _)]
    linarith
  rcases (Real.sqrt_nonneg (B (∫ s in a..b, f s) (∫ s in a..b, f s))).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hI
  · exact le_of_mul_le_mul_left h3 hpos

/-- A positive definite bilinear form on a finite-dimensional space is coercive. -/
theorem exists_pos_mul_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {B : F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ B v v := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · refine ⟨1, one_pos, fun v => ?_⟩
    rw [Subsingleton.elim v 0]
    simp
  · have hK : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : F) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous (fun v => B v v) := B.continuous.clm_apply continuous_id
    obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
    have hv₀ne : v₀ ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hv₀
      exact zero_ne_one hv₀
    refine ⟨B v₀ v₀, hB v₀ hv₀ne, fun v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := isMinOn_iff.1 hmin _ hu
      simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
      have h2 : ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) * ‖v‖ ^ 2 = (‖v‖⁻¹ * ‖v‖) ^ 2 * B v v := by ring
      rw [inv_mul_cancel₀ hn.ne', one_pow, one_mul] at h2
      calc B v₀ v₀ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = B v v := h2

set_option maxHeartbeats 20000000 in
/-- (4) Sharp local lower bound for the distance. -/
theorem sharp_lower_bound (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) (hGc : ContinuousOn (chartMetric g p) (extChartAt I p).target)
    {u₀ : E} (hu₀ : u₀ ∈ (extChartAt I p).target) {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ∃ r > 0, ∀ u ∈ Metric.ball u₀ r, ∀ w ∈ Metric.ball u₀ r,
      ENNReal.ofReal ((1 - ε) * √(chartMetric g p u₀ (w - u) (w - u))) ≤
        riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w) := by
  -- the trivial case `1 ≤ ε`
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine ⟨1, one_pos, fun u _ w _ => ?_⟩
    have : (1 - ε) * √(chartMetric g p u₀ (w - u) (w - u)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    rw [ENNReal.ofReal_of_nonpos this]
    exact zero_le
  have hε0 : 0 ≤ 1 - ε := by linarith
  have hk : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
  -- coercivity of the metric at `u₀`
  obtain ⟨c, hc, hcB⟩ := exists_pos_mul_sq_le (B := chartMetric g p u₀)
    (fun v hv => chartMetric_pos g p hu₀ hv)
  have hδpos : 0 < c * (1 - (1 - ε) ^ 2) := mul_pos hc hk
  have hopen : IsOpen (extChartAt I p).target := isOpen_extChartAt_target p
  have hGu₀ : ContinuousAt (chartMetric g p) u₀ := hGc.continuousAt (hopen.mem_nhds hu₀)
  obtain ⟨R₁, hR₁, hR₁'⟩ := Metric.continuousAt_iff.mp hGu₀ _ hδpos
  obtain ⟨R₂, hR₂, hR₂'⟩ := Metric.isOpen_iff.mp hopen u₀ hu₀
  obtain ⟨R, hRpos, hRR₁, hRR₂⟩ : ∃ R > 0, R ≤ R₁ ∧ R ≤ R₂ :=
    ⟨min R₁ R₂, lt_min hR₁ hR₂, min_le_left _ _, min_le_right _ _⟩
  have hballT : Metric.ball u₀ R ⊆ (extChartAt I p).target :=
    (Metric.ball_subset_ball hRR₂).trans hR₂'
  -- comparison of the metric near `u₀` with the metric at `u₀`
  have hcomp : ∀ z ∈ Metric.ball u₀ R, ∀ v,
      (1 - ε) ^ 2 * chartMetric g p u₀ v v ≤ chartMetric g p z v v := by
    intro z hz v
    have hz1 : dist z u₀ < R₁ := lt_of_lt_of_le (Metric.mem_ball.mp hz) hRR₁
    have hd := hR₁' hz1
    rw [dist_eq_norm] at hd
    have h1 : |chartMetric g p z v v - chartMetric g p u₀ v v| ≤
        c * (1 - (1 - ε) ^ 2) * ‖v‖ ^ 2 := by
      have := (chartMetric g p z - chartMetric g p u₀).le_opNorm₂ v v
      rw [Real.norm_eq_abs] at this
      simp only [_root_.sub_apply] at this
      calc _ ≤ ‖chartMetric g p z - chartMetric g p u₀‖ * ‖v‖ * ‖v‖ := this
        _ ≤ c * (1 - (1 - ε) ^ 2) * ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))
            (norm_nonneg _)
        _ = c * (1 - (1 - ε) ^ 2) * ‖v‖ ^ 2 := by ring
    have h3 := (abs_le.mp h1).1
    have h4 : c * (1 - (1 - ε) ^ 2) * ‖v‖ ^ 2 ≤
        (1 - (1 - ε) ^ 2) * chartMetric g p u₀ v v := by
      calc c * (1 - (1 - ε) ^ 2) * ‖v‖ ^ 2 = (1 - (1 - ε) ^ 2) * (c * ‖v‖ ^ 2) := by ring
        _ ≤ (1 - (1 - ε) ^ 2) * chartMetric g p u₀ v v :=
          mul_le_mul_of_nonneg_left (hcB v) hk.le
    linarith
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  have : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, hg, fun _ _ _ => rfl⟩
  -- a neighbourhood of the base point in which short paths stay
  have hq₀ : (extChartAt I p).symm u₀ ∈ (extChartAt I p).source :=
    (extChartAt I p).map_target hu₀
  have hS : (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (Metric.ball u₀ R) ∈
      𝓝 ((extChartAt I p).symm u₀) := by
    refine inter_mem (extChartAt_source_mem_nhds' hq₀) ?_
    apply (continuousAt_extChartAt' hq₀).preimage_mem_nhds
    rw [(extChartAt I p).right_inv hu₀]
    exact Metric.ball_mem_nhds _ hRpos
  obtain ⟨C, hC, hCS⟩ := setOfPred_riemannianEDist_lt_subset_nhds I hS
  have hC3 : (0 : ℝ≥0∞) < (C : ℝ≥0∞) / 3 :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hC.ne') (by simp)
  have hev : ∀ᶠ u in 𝓝 u₀, riemannianEDist I ((extChartAt I p).symm u₀)
      ((extChartAt I p).symm u) < (C : ℝ≥0∞) / 3 :=
    Filter.Tendsto.eventually (continuousAt_extChartAt_symm'' hu₀)
      (eventually_riemannianEDist_lt I ((extChartAt I p).symm u₀) hC3)
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.eventually_nhds_iff_ball.mp hev
  obtain ⟨r, hrpos, hrr₁, hrR⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ R :=
    ⟨min r₁ R, lt_min hr₁ hRpos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨r, hrpos, fun u hu w hw => ?_⟩
  have hut : u ∈ (extChartAt I p).target := hballT (Metric.ball_subset_ball hrR hu)
  have hwt : w ∈ (extChartAt I p).target := hballT (Metric.ball_subset_ball hrR hw)
  have hdu := hr₁' u (Metric.ball_subset_ball hrr₁ hu)
  have hdw := hr₁' w (Metric.ball_subset_ball hrr₁ hw)
  by_contra hlt
  rw [not_le] at hlt
  have hduw : riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w) <
      (C : ℝ≥0∞) / 3 + (C : ℝ≥0∞) / 3 := by
    calc riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w)
        ≤ riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm u₀) +
          riemannianEDist I ((extChartAt I p).symm u₀) ((extChartAt I p).symm w) :=
          riemannianEDist_triangle
      _ = riemannianEDist I ((extChartAt I p).symm u₀) ((extChartAt I p).symm u) +
          riemannianEDist I ((extChartAt I p).symm u₀) ((extChartAt I p).symm w) := by
          rw [riemannianEDist_comm]
      _ < (C : ℝ≥0∞) / 3 + (C : ℝ≥0∞) / 3 := ENNReal.add_lt_add hdu hdw
  obtain ⟨σ, hσ0, hσ1, hσ, hlen⟩ := exists_lt_of_riemannianEDist_lt (lt_min hlt hduw)
  have hlen' : pathELength I σ 0 1 < (C : ℝ≥0∞) / 3 + (C : ℝ≥0∞) / 3 :=
    lt_of_lt_of_le hlen (min_le_right _ _)
  have hσS : ∀ t ∈ Icc (0:ℝ) 1,
      σ t ∈ (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' (Metric.ball u₀ R) := by
    intro t ht
    apply hCS
    show riemannianEDist I ((extChartAt I p).symm u₀) (σ t) < (C : ℝ≥0∞)
    have h1 : riemannianEDist I ((extChartAt I p).symm u) (σ t) ≤ pathELength I σ 0 1 := by
      calc riemannianEDist I ((extChartAt I p).symm u) (σ t) ≤ pathELength I σ 0 t := by
            rw [← hσ0]
            exact riemannianEDist_le_pathELength (hσ.mono (Icc_subset_Icc le_rfl ht.2)) rfl rfl
              ht.1
        _ ≤ pathELength I σ 0 1 := pathELength_mono le_rfl ht.2
    calc riemannianEDist I ((extChartAt I p).symm u₀) (σ t)
        ≤ riemannianEDist I ((extChartAt I p).symm u₀) ((extChartAt I p).symm u) +
          riemannianEDist I ((extChartAt I p).symm u) (σ t) := riemannianEDist_triangle
      _ ≤ riemannianEDist I ((extChartAt I p).symm u₀) ((extChartAt I p).symm u) +
          pathELength I σ 0 1 := add_le_add le_rfl h1
      _ < (C : ℝ≥0∞) / 3 + ((C : ℝ≥0∞) / 3 + (C : ℝ≥0∞) / 3) := ENNReal.add_lt_add hdu hlen'
      _ = (C : ℝ≥0∞) := by rw [← add_assoc, ENNReal.add_thirds]
  have hsrc : ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ (extChartAt I p).source := fun t ht => (hσS t ht).1
  have hball : ∀ t ∈ Icc (0:ℝ) 1, extChartAt I p (σ t) ∈ Metric.ball u₀ R :=
    fun t ht => (hσS t ht).2
  obtain ⟨hζ, hL⟩ := pathELength_eq_chart_integral g hg p zero_le_one hσ hsrc
  -- endpoints in the chart
  have hζ0 : (extChartAt I p ∘ σ) 0 = u := by
    simp only [Function.comp_apply, hσ0]
    exact (extChartAt I p).right_inv hut
  have hζ1 : (extChartAt I p ∘ σ) 1 = w := by
    simp only [Function.comp_apply, hσ1]
    exact (extChartAt I p).right_inv hwt
  have hFTC : ∫ s in (0:ℝ)..1, derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s = w - u := by
    rw [intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hζ zero_le_one, hζ0, hζ1]
  have hU : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hζ' := hζ.continuousOn_derivWithin hU le_rfl
  -- the seminorm of the displacement is at most the length for the frozen metric
  have hint1 := sqrt_bilin_integral_le (chartMetric_symm g p u₀) (chartMetric_nonneg g p u₀)
    zero_le_one hζ'
  rw [hFTC] at hint1
  -- comparison of the integrands
  have hGcont : ContinuousOn (fun s => √(chartMetric g p (extChartAt I p (σ s))
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s))) (Icc 0 1) := by
    have h1 : ContinuousOn (fun s => chartMetric g p (extChartAt I p (σ s))) (Icc (0:ℝ) 1) :=
      hGc.comp hζ.continuousOn (fun s hs => hballT (hball s hs))
    exact ((h1.clm_apply hζ').clm_apply hζ').sqrt
  have hBcont : ContinuousOn (fun s => √(chartMetric g p u₀
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s))) (Icc 0 1) :=
    ((continuousOn_const.clm_apply hζ').clm_apply hζ').sqrt
  have hint2 : (1 - ε) * ∫ s in (0:ℝ)..1, √(chartMetric g p u₀
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)) ≤
      ∫ s in (0:ℝ)..1, √(chartMetric g p (extChartAt I p (σ s))
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
      (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (continuousOn_const.mul hBcont).intervalIntegrable_of_Icc zero_le_one
    · exact hGcont.intervalIntegrable_of_Icc zero_le_one
    · intro s hs
      have := hcomp _ (hball s hs) (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
      calc (1 - ε) * √(chartMetric g p u₀ (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
            (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s))
          = √((1 - ε) ^ 2 * chartMetric g p u₀ (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)
            (derivWithin (extChartAt I p ∘ σ) (Icc 0 1) s)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε0]
        _ ≤ _ := Real.sqrt_le_sqrt this
  have hfinal : ENNReal.ofReal ((1 - ε) * √(chartMetric g p u₀ (w - u) (w - u))) ≤
      pathELength I σ 0 1 := by
    rw [hL]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hint1 hε0).trans hint2
  exact absurd hfinal (not_le.mpr (lt_of_lt_of_le hlen (min_le_left _ _)))

/-- (4') Version of `sharp_lower_bound` without the continuity hypothesis on the coordinate
metric, which follows from the continuity of `g` (`continuousOn_chartMetric`). -/
theorem sharp_lower_bound' (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : Continuous (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    (p : M) {u₀ : E} (hu₀ : u₀ ∈ (extChartAt I p).target) {ε : ℝ} (hε : 0 < ε) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
    ∃ r > 0, ∀ u ∈ Metric.ball u₀ r, ∀ w ∈ Metric.ball u₀ r,
      ENNReal.ofReal ((1 - ε) * √(chartMetric g p u₀ (w - u) (w - u))) ≤
        riemannianEDist I ((extChartAt I p).symm u) ((extChartAt I p).symm w) :=
  sharp_lower_bound g hg p (continuousOn_chartMetric g hg p) hu₀ hε

end ChartMetric
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
