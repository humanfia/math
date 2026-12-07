import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MetricRate

open Set Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a time line, with values in any normed vector space. -/
theorem slice_hasDerivWithinAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set ℝ} {U : Set E} {f : ℝ × E → V} {t : ℝ} {y : E}
    (hy : y ∈ U) (hf : DifferentiableWithinAt ℝ f (S ×ˢ U) (t, y)) :
    HasDerivWithinAt (fun r => f (r, y))
      (fderivWithin ℝ f (S ×ˢ U) (t, y) (1, 0)) S t := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt (s := S))
    (show MapsTo (fun r : ℝ => (r, y)) S (S ×ˢ U) from fun r hr => ⟨hr, hy⟩)

/-- Differentiating in time preserves joint smoothness on a product domain. -/
theorem contDiffOn_slice_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set ℝ} {U : Set E} (hS : UniqueDiffOn ℝ S) (hU : UniqueDiffOn ℝ U)
    {f : ℝ × E → V} (hf : ContDiffOn ℝ ∞ f (S ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => derivWithin (fun r => f (r, p.2)) S p.1)
      (S ×ˢ U) := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f (S ×ˢ U)) (S ×ˢ U) :=
    hf.fderivWithin (hS.prod hU) (by simp)
  have h := hd.clm_apply
    (contDiffOn_const (c := ((1 : ℝ), (0 : E))))
  apply h.congr
  intro p hp
  exact (slice_hasDerivWithinAt hp.2
    (hf.differentiableOn (by simp) p hp)).derivWithin (hS p.1 hp.1)

/-- Pull a bilinear form back by a fixed linear coordinate map. -/
noncomputable def pullForm (G : E →L[ℝ] E →L[ℝ] ℝ) (F : E →L[ℝ] E) :
    E →L[ℝ] E →L[ℝ] ℝ := ((G.comp F).flip.comp F).flip

theorem pullForm_apply (G : E →L[ℝ] E →L[ℝ] ℝ) (F : E →L[ℝ] E) (v w : E) :
    pullForm G F v w = G (F v) (F w) := rfl

open scoped Manifold
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- The tangent trivialization as an equivalence of the fixed model spaces. -/
noncomputable def coordinateFrameEquiv (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) :
    E ≃L[ℝ] E :=
  ((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ q
    (mem_baseSet_of_mem_chart (I := I) hq)).symm

theorem coordinateFrameEquiv_apply (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) (v : E) :
    coordinateFrameEquiv (I := I) x₀ q hq v = frameMap I x₀ q v := by
  simp only [coordinateFrameEquiv, frameMap]
  rw [← (trivializationAt E (TangentSpace I : M → Type _) x₀).symm_continuousLinearEquivAt_eq
    (mem_baseSet_of_mem_chart (I := I) hq)]
  rfl

/-- The full coordinate metric, rather than its individual coefficients. -/
noncomputable def coordinateForm
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M) (p : ℝ × E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  pullForm (metricAt (g p.1) ((extChartAt I x₀).symm p.2))
    (frameMap I x₀ ((extChartAt I x₀).symm p.2))

theorem coordinateForm_apply
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M)
    (p : ℝ × E) (v w : E) : coordinateForm g x₀ p v w = coordMetric g x₀ p v w := rfl

theorem coordinateForm_smooth
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : MetricTests g S) (x₀ : M) :
    ContDiffOn ℝ ∞ (coordinateForm g x₀) (S ×ˢ (extChartAt I x₀).target) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  exact coordMetric_contDiffOn g S (metric_contMDiffOn_of_tests g S hg) x₀ v w

theorem coordinateForm_isInvertible
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x₀ : M)
    (t : ℝ) {y : E} (hy : y ∈ (extChartAt I x₀).target) :
    (coordinateForm g x₀ (t, y)).IsInvertible := by
  let q := (extChartAt I x₀).symm y
  have hq : q ∈ (chartAt H x₀).source := by
    simpa [q] using (extChartAt I x₀).map_target hy
  let F := coordinateFrameEquiv (I := I) x₀ q hq
  apply form_isInvertible_of_positive
  intro v hv
  have hz : F v = 0 := by
    by_contra hn
    have hp := (g t).pos q (F v) hn
    apply hp.ne'
    convert hv using 1 <;>
      simp only [F, coordinateFrameEquiv_apply, coordinateForm, pullForm_apply, metricAt, q] <;> rfl
  exact F.injective (hz.trans F.map_zero.symm)

/-- Jointly smooth Ricci form in the chosen chart, obtained from the metric's time derivative. -/
noncomputable def coordinateRate
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (x₀ : M) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  metricRate (fun r => coordinateForm g x₀ (r, p.2)) S p.1

theorem coordinateRate_smooth
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (x₀ : M) :
    ContDiffOn ℝ ∞ (coordinateRate g S x₀) (S ×ˢ (extChartAt I x₀).target) := by
  exact (contDiffOn_slice_deriv (V := E →L[ℝ] E →L[ℝ] ℝ)
    (f := coordinateForm g x₀) hS (isOpen_extChartAt_target x₀).uniqueDiffOn
    (coordinateForm_smooth g S hg x₀)).const_smul (-1 / 2 : ℝ)

/-- Uhlenbeck transport generator in the fixed coordinate fiber. -/
noncomputable def coordinateGenerator
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (x₀ : M) (p : ℝ × E) : E →L[ℝ] E :=
  metricGenerator (coordinateForm g x₀ p) (coordinateRate g S x₀ p)

theorem coordinateGenerator_smooth
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (x₀ : M) :
    ContDiffOn ℝ ∞ (coordinateGenerator g S x₀) (S ×ˢ (extChartAt I x₀).target) := by
  intro p hp
  exact contDiffWithinAt_metricGenerator ((coordinateForm_smooth g S hg x₀) p hp)
    ((coordinateRate_smooth g S hS hg x₀) p hp)
    (coordinateForm_isInvertible g x₀ p.1 hp.2)

theorem coordinateGenerator_conjugate
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (x₀ : M)
    {q : M} (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ S) (v : E) :
    frameMap I x₀ q (coordinateGenerator g S x₀ (t, extChartAt I x₀ q) v) =
      timeGenerator g S t q (frameMap I x₀ q v) := by
  let F := coordinateFrameEquiv (I := I) x₀ q hq
  let y := extChartAt I x₀ q
  have hy : y ∈ (extChartAt I x₀).target := (extChartAt I x₀).map_source (by simpa using hq)
  have hxy : (extChartAt I x₀).symm y = q := (extChartAt I x₀).left_inv (by simpa using hq)
  have hG : DifferentiableWithinAt ℝ (fun r => coordinateForm g x₀ (r, y)) S t :=
    (slice_hasDerivWithinAt (V := E →L[ℝ] E →L[ℝ] ℝ)
      (f := coordinateForm g x₀) hy ((coordinateForm_smooth g S hg x₀).differentiableOn
      (by simp) (t, y) ⟨ht, hy⟩)).differentiableWithinAt
  have hf (r : ℝ) (v w : E) :
      metricAt (g r) q (F v) (F w) = coordinateForm g x₀ (r, y) v w := by
    simp only [F, coordinateFrameEquiv_apply, coordinateForm, pullForm_apply]
    rw [hxy]
    rfl
  have h := metricGenerator_conjugate (metricAt (g t) q)
    (metricRate (fun r => metricAt (g r) q) S t)
    (coordinateForm g x₀ (t, y)) (coordinateRate g S x₀ (t, y))
    (metric_inner_isInvertible (g t) q) (coordinateForm_isInvertible g x₀ t hy) F
    (hf t) (fun v w => metricRate_change_coordinates (hS t ht) ht
      ((metric_time_smooth g S hg q).differentiableOn (by simp) t ht) hG F.toContinuousLinearMap
      (fun r _ => hf r) v w) v
  simpa only [F, coordinateFrameEquiv_apply, coordinateGenerator, timeGenerator, y] using h

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
