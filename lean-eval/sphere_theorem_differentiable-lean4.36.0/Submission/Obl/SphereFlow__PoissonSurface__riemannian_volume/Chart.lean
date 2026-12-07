import Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume.Algebra
import Submission.Obl.constant_curvature_sphere.ChartMetric
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.Chart

open Bundle Set Filter ContinuousLinearMap Module MeasureTheory
open scoped Manifold ContDiff Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

noncomputable def chartMetric (x₀ : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y)

lemma chartMetric_apply (x₀ : M) (y : E) (v w : E) :
    chartMetric (I := I) x₀ y v w =
      inner ℝ (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v)
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y w) := rfl

lemma chart_inverse_invertible (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y).IsInvertible := by
  simpa only [I.range_eq_univ, mfderivWithin_univ] using
    isInvertible_mfderivWithin_extChartAt_symm (I := I) hy

lemma chartMetric_positive (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    PositiveMetric (chartMetric (I := I) x₀ y) := by
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp only [chartMetric_apply]
    exact real_inner_comm _ _
  simp only [chartMetric_apply]
  apply real_inner_self_pos.mpr
  intro h
  apply hv
  exact (chart_inverse_invertible x₀ hy).injective (h.trans (map_zero _).symm)

lemma chartMetric_eq (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    chartMetric (I := I) x₀ y =
      Submission.Obl.constant_curvature_sphere.ChartConnection.metricInChart (I := I) x₀ y := by
  have hx : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := by
    simpa only [← extChartAt_source I] using (extChartAt I x₀).map_target hy
  unfold chartMetric
  unfold Submission.Obl.constant_curvature_sphere.ChartConnection.metricInChart
    Submission.Obl.constant_curvature_sphere.ChartConnection.metric
    Submission.Obl.constant_curvature_sphere.ChartConnection.triv
  rw [TangentBundle.symmL_trivializationAt hx, (extChartAt I x₀).right_inv hy,
    I.range_eq_univ, mfderivWithin_univ]

lemma contDiffOn_chartMetric (x₀ : M) :
    ContDiffOn ℝ ∞ (chartMetric (I := I) x₀) (extChartAt I x₀).target := by
  apply (Submission.Obl.constant_curvature_sphere.ChartConnection.contDiffOn_metricInChart x₀).congr
  intro y hy
  exact chartMetric_eq x₀ hy

noncomputable def chartInverse (x₀ : M) (y : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  (chartMetric (I := I) x₀ y).inverse

lemma contDiffOn_chartInverse (x₀ : M) :
    ContDiffOn ℝ ∞ (chartInverse (I := I) x₀) (extChartAt I x₀).target :=
  contDiffOn_inverse_metric (contDiffOn_chartMetric x₀) (fun _ hy => chartMetric_positive x₀ hy)

lemma chartInverse_symm (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (l k : E →L[ℝ] ℝ) : k (chartInverse (I := I) x₀ y l) = l (chartInverse (I := I) x₀ y k) :=
  (chartMetric_positive x₀ hy).inverse_symm l k

lemma chartInverse_pos (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target)
    (l : E →L[ℝ] ℝ) (hl : l ≠ 0) : 0 < l (chartInverse (I := I) x₀ y l) :=
  (chartMetric_positive x₀ hy).inverse_pos l hl

lemma chartMetric_at_source (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source)
    (v w : E) :
    chartMetric (I := I) x₀ (extChartAt I x₀ x) v w =
      inner ℝ ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x v)
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ x w) := by
  rw [chartMetric_eq x₀ ((extChartAt I x₀).map_source hx)]
  rw [Submission.Obl.constant_curvature_sphere.ChartConnection.metricInChart_apply x₀
    (by simpa only [Submission.Obl.constant_curvature_sphere.ChartConnection.domain_eq,
      extChartAt_source] using hx)]
  rfl

lemma chartInverse_pair (hdim : finrank ℝ E = 2) (x₀ : M)
    {a b P : M → ℝ} (ha : ContMDiff I 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℝ) ∞ b)
    (hP : ∀ (x : M) (v w : TangentSpace I x), inner ℝ v v = 1 → inner ℝ w w = 1 →
      inner ℝ v w = 0 → P x = mvfderiv I a x v * mvfderiv I b x v +
        mvfderiv I a x w * mvfderiv I b x w)
    {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    P x = fderiv ℝ (b ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x)
      (chartInverse (I := I) x₀ (extChartAt I x₀ x)
        (fderiv ℝ (a ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x))) := by
  classical
  let t := trivializationAt E (TangentSpace I) x₀
  have hxt : x ∈ t.baseSet := by
    simpa only [t, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hx
  let e : TangentSpace I x ≃L[ℝ] E := t.continuousLinearEquivAt ℝ x hxt
  let c : OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr hdim)
  let d : Basis (Fin 2) ℝ E := c.toBasis.map e.toLinearEquiv
  have hd (i j : Fin 2) : chartMetric (I := I) x₀ (extChartAt I x₀ x) (d i) (d j) =
      if i = j then 1 else 0 := by
    rw [chartMetric_at_source x₀ hx]
    have hinv (v : TangentSpace I x) : t.symmL ℝ x (e v) = v := by
      rw [← t.symm_continuousLinearEquivAt_eq hxt]
      exact e.symm_apply_apply v
    change inner ℝ (t.symmL ℝ x (e (c i))) (t.symmL ℝ x (e (c j))) = _
    rw [hinv, hinv]
    exact c.inner_eq_ite i j
  have hder (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (i : Fin 2) :
      fderiv ℝ (u ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) (d i) =
        mvfderiv I u x (c i) := by
    have hlocal := (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    have hu' := (hlocal.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      ((extChartAt I x₀).map_source hx))).differentiableAt (by simp)
    rw [Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.mvfderiv_eq_fderiv_chart
      x₀ hx hu']
    congr 1
    change e (c i) = mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x (c i)
    rw [show (e : TangentSpace I x → E) = t.continuousLinearMapAt ℝ x from
      t.coe_continuousLinearEquivAt_eq hxt]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa only [extChartAt_source] using hx)]
    rfl
  rw [chartInverse, inverse_pair_orthonormal_basis d
    (chartMetric_positive x₀ ((extChartAt I x₀).map_source hx)) hd]
  simp only [Fin.sum_univ_two, hder a ha, hder b hb]
  exact hP x (c 0) (c 1) (by simp) (by simp)
    (by simp [c.inner_eq_ite])

/-- The domain of a coordinate transition. -/
noncomputable def chartOverlap (x₀ x₁ : M) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (extChartAt I x₁).source

lemma isOpen_chartOverlap (x₀ x₁ : M) : IsOpen (chartOverlap (I := I) x₀ x₁) := by
  exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) (isOpen_extChartAt_source x₁)

lemma chart_change_contDiffAt (x₀ x₁ : M) {y : E}
    (hy : y ∈ chartOverlap (I := I) x₀ x₁) :
    ContDiffAt ℝ ∞ ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) y := by
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy.1)
  have hj : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I x₁) ((extChartAt I x₀).symm y) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source, Set.mem_preimage] using hy.2)
  exact (hj.comp y hi).contDiffAt

lemma chart_change_deriv (x₀ x₁ : M) {y : E}
    (hy : y ∈ chartOverlap (I := I) x₀ x₁) :
    fderiv ℝ ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) y =
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) ((extChartAt I x₀).symm y)).comp
        (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y) := by
  have hi := ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hj := mdifferentiableAt_extChartAt
    (I := I) (by simpa only [extChartAt_source, Set.mem_preimage] using hy.2)
  have h := mvfderiv_comp y hj hi
  rw [mvfderiv_eq_fderiv] at h
  ext v
  convert! congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm v)) h using 1

lemma chart_change_metric (x₀ x₁ : M) {y : E}
    (hy : y ∈ chartOverlap (I := I) x₀ x₁) :
    chartMetric (I := I) x₀ y =
      (chartMetric (I := I) x₁ (extChartAt I x₁ ((extChartAt I x₀).symm y))).bilinearComp
        (fderiv ℝ ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) y)
        (fderiv ℝ ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) y) := by
  let x := (extChartAt I x₀).symm y
  let t := trivializationAt E (TangentSpace I) x₁
  have hx : x ∈ (chartAt H x₁).source := by
    simpa only [extChartAt_source, Set.mem_preimage] using hy.2
  have hxt : x ∈ t.baseSet := by
    simpa only [t, TangentBundle.trivializationAt_baseSet] using hx
  have hc (v : E) : t.symmL ℝ x
      (fderiv ℝ ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) y v) =
        mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v := by
    have hd := chart_change_deriv x₀ x₁ hy
    have he := t.symmL_continuousLinearMapAt (R := ℝ) hxt
      (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y v)
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hx] at he
    convert! he using 1
    congr 1
    exact congrArg (fun L : E →L[ℝ] E => L v) hd
  ext v w
  simp only [bilinearComp_apply, chartMetric_at_source x₁ hy.2, chartMetric_apply]
  change _ = inner ℝ (t.symmL ℝ x _) (t.symmL ℝ x _)
  rw [hc, hc]

variable [MeasurableSpace E] [BorelSpace E]

noncomputable def chartDensity (b : Basis (Fin 2) ℝ E) (ν : Measure E) (x₀ : M) (y : E) : ℝ :=
  metricDensity b ν (chartMetric (I := I) x₀ y)

lemma contDiffOn_chartDensity (b : Basis (Fin 2) ℝ E) (ν : Measure E) (x₀ : M) :
    ContDiffOn ℝ ∞ (chartDensity (I := I) b ν x₀) (extChartAt I x₀).target :=
  contDiffOn_metricDensity b ν (contDiffOn_chartMetric x₀) (fun _ hy => chartMetric_positive x₀ hy)

lemma chartDensity_pos (b : Basis (Fin 2) ℝ E) (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    (x₀ : M) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    0 < chartDensity (I := I) b ν x₀ y := metricDensity_pos b ν (chartMetric_positive x₀ hy)

lemma chart_change_density (b : Basis (Fin 2) ℝ E) (ν : Measure E)
    (x₀ x₁ : M) {y : E} (hy : y ∈ chartOverlap (I := I) x₀ x₁) :
    chartDensity (I := I) b ν x₀ y =
      |(fderiv ℝ ((extChartAt I x₁) ∘ (extChartAt I x₀).symm) y).det| *
        chartDensity (I := I) b ν x₁ (extChartAt I x₁ ((extChartAt I x₀).symm y)) := by
  unfold chartDensity
  rw [chart_change_metric x₀ x₁ hy, metricDensity_comp]

end Submission.Obl.SphereFlow__PoissonSurface__riemannian_volume
