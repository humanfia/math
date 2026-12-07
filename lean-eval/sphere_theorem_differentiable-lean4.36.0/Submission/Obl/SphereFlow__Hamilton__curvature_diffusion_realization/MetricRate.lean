import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.MatrixFields
import Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization.Coordinates

open Set Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Minus one half the time derivative of the metric. For Ricci flow this is Ricci. -/
noncomputable def metricRate (G : ℝ → E →L[ℝ] E →L[ℝ] ℝ) (S : Set ℝ) (t : ℝ) :
    E →L[ℝ] E →L[ℝ] ℝ := (-1 / 2 : ℝ) • derivWithin G S t

theorem hasDerivWithinAt_bilinear_apply {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    {G' : E →L[ℝ] E →L[ℝ] ℝ} {S : Set ℝ} {t : ℝ}
    (hG : HasDerivWithinAt G G' S t) (v w : E) :
    HasDerivWithinAt (fun r => G r v w) (G' v w) S t := by
  simpa only [map_zero, zero_add, add_zero, zero_apply] using
    (hG.clm_apply (hasDerivWithinAt_const t S v)).clm_apply (hasDerivWithinAt_const t S w)

theorem metricRate_hasDerivWithinAt {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {S : Set ℝ} {t : ℝ}
    (hG : DifferentiableWithinAt ℝ G S t) :
    HasDerivWithinAt G ((-2 : ℝ) • metricRate G S t) S t := by
  have he : (-2 : ℝ) • metricRate G S t = derivWithin G S t := by
    simp only [metricRate, smul_smul]
    norm_num
  rw [he]
  exact (DifferentiableWithinAt.hasDerivWithinAt (f := G) hG)

theorem metricRate_symmetric {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {S : Set ℝ} {t : ℝ}
    (hS : UniqueDiffWithinAt ℝ S t) (ht : t ∈ S)
    (hG : DifferentiableWithinAt ℝ G S t)
    (hsymm : ∀ r ∈ S, ∀ v w, G r v w = G r w v) (v w : E) :
    metricRate G S t v w = metricRate G S t w v := by
  have hd₁ := hasDerivWithinAt_bilinear_apply (DifferentiableWithinAt.hasDerivWithinAt (f := G) hG) v w
  have hd₂ := hasDerivWithinAt_bilinear_apply (DifferentiableWithinAt.hasDerivWithinAt (f := G) hG) w v
  have hd₃ := hd₁.congr_of_mem (fun r hr => hsymm r hr w v) ht
  have he := (hd₃.derivWithin hS).symm.trans (hd₂.derivWithin hS)
  simp only [metricRate, smul_apply, he]

theorem contDiffOn_metricRate {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hG : ContDiffOn ℝ ∞ G S) :
    ContDiffOn ℝ ∞ (metricRate G S) S :=
  (hG.derivWithin hS (by simp)).const_smul (-1 / 2 : ℝ)

/-- A time-independent coordinate change commutes with the metric rate. -/
theorem metricRate_change_coordinates
    {G G' : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {S : Set ℝ} {t : ℝ}
    (hS : UniqueDiffWithinAt ℝ S t) (ht : t ∈ S)
    (hG : DifferentiableWithinAt ℝ G S t) (hG' : DifferentiableWithinAt ℝ G' S t)
    (F : E →L[ℝ] E) (hF : ∀ r ∈ S, ∀ v w, G r (F v) (F w) = G' r v w)
    (v w : E) : metricRate G S t (F v) (F w) = metricRate G' S t v w := by
  have hd := (hasDerivWithinAt_bilinear_apply (DifferentiableWithinAt.hasDerivWithinAt (f := G) hG) (F v) (F w)).congr_of_mem
    (fun r hr => (hF r hr v w).symm) ht
  have hd' := hasDerivWithinAt_bilinear_apply (DifferentiableWithinAt.hasDerivWithinAt (f := G') hG') v w
  have he := (hd.derivWithin hS).symm.trans (hd'.derivWithin hS)
  simp only [metricRate, smul_apply, he]

open Bundle
open scoped Manifold

variable [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- The metric in the fixed model vector space of a tangent fiber. -/
noncomputable def metricAt
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    E →L[ℝ] E →L[ℝ] ℝ := g.inner x

/-- The test-field smoothness controls the whole time-dependent metric at a fixed point. -/
theorem metric_time_smooth
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hg : MetricTests g S) (x : M) :
    ContDiffOn ℝ ∞ (fun t => metricAt (g t) x) S := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (x := x) v
  obtain ⟨Y, hY, hYx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (x := x) w
  have h := (hg X Y hX hY).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := x)))
    (show MapsTo (fun t : ℝ => (t, x)) S (S ×ˢ univ) from fun t ht => ⟨ht, trivial⟩)
  convert contMDiffOn_iff_contDiffOn.mp h using 1 <;>
    simp only [Function.comp_def, id_eq, metricAt, hXx, hYx] <;> rfl

/-- The intrinsic metric at each point is an invertible bilinear form. -/
theorem metric_inner_isInvertible
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    (metricAt g x).IsInvertible := by
  apply form_isInvertible_of_positive
  intro v hv
  by_contra hne
  exact (g.pos x v hne).ne' hv

/-- The intrinsic time-transport coefficient. -/
noncomputable def timeGenerator
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (t : ℝ) (x : M) : E →L[ℝ] E :=
  metricGenerator (metricAt (g t) x) (metricRate (fun r => metricAt (g r) x) S t)

theorem timeGenerator_time_smooth
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (x : M) :
    ContDiffOn ℝ ∞ (fun t => timeGenerator g S t x) S := by
  intro t ht
  exact contDiffWithinAt_metricGenerator ((metric_time_smooth g S hg x) t ht)
    ((contDiffOn_metricRate hS (metric_time_smooth g S hg x)) t ht)
    (metric_inner_isInvertible (g t) x)

/-- The tested flow equation identifies the metric rate with the intrinsic Ricci form. -/
theorem metricRate_eq_ricci
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) (S : Set ℝ)
    (hS : UniqueDiffOn ℝ S) (hg : MetricTests g S) (hflow : RicciTests g D S)
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hR : ∀ t ∈ S, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x)
    {t : ℝ} (ht : t ∈ S) (x : M) (v w : E) :
    metricRate (fun r => metricAt (g r) x) S t v w =
      LinearMap.trace ℝ E (((R t x).flip v).flip w) := by
  have hd := hasDerivWithinAt_bilinear_apply
    (metricRate_hasDerivWithinAt ((metric_time_smooth g S hg x).differentiableOn (by simp) t ht)) v w
  have hr := ricci_derivative_of_tests g D S hflow R hR ht x v w
  have he := (hd.derivWithin (hS t ht)).symm.trans (hr.derivWithin (hS t ht))
  change -2 * metricRate (fun r => metricAt (g r) x) S t v w =
    -2 * LinearMap.trace ℝ E (((R t x).flip v).flip w) at he
  linarith

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
