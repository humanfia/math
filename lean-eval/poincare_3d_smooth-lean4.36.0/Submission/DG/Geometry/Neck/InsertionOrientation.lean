-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Neck/Naturality.lean, DifferentialGeometry/Geometry/Neck/Scaling.lean, DifferentialGeometry/Geometry/Neck/InsertionOrientation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Neck.InsertionInput
import Submission.DG.Geometry.Curvature.Metric.Scaling
import Submission.DG.Geometry.Neck.Orientation
import Submission.DG.Geometry.Neck.InsertionChart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Neck/Naturality.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck.datumIsometry
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [Fact (Module.finrank ℝ E' = 3)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {g' : SmoothRiemannianMetric J N}
  {x₀ : M} {x₀' : N} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {d' : normalizedDatum g' x₀' δ k}

private def sourceMap (F : datumIsometry d d') : bufferedCylinder δ → F.source :=
  fun q => ⟨d.map q, F.image_source q⟩
private theorem sourceMap_smooth (F : datumIsometry d d') : ContMDiff IC I ∞ (sourceMap F) :=
  (ContMDiff.subtypeVal_comp_iff F.source (sourceMap F)).mp d.smooth
private theorem sourceMap_deriv (F : datumIsometry d d') (q : bufferedCylinder δ) :
    mfderiv IC I (sourceMap F) q = mfderiv IC I d.map q := by
  have he : (Subtype.val : F.source → M) ∘ sourceMap F = d.map := rfl
  rw [← he, mfderiv_comp q
    (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    ((sourceMap_smooth F).mdifferentiableAt (by decide)), mfderiv_subtype_val]
  rfl

private theorem targetMap_deriv (F : datumIsometry d d') (q : bufferedCylinder δ) :
    mfderiv IC J d'.map q =
      (mfderiv I J F.equiv (sourceMap F q)).comp (mfderiv IC I d.map q) := by
  have he : (Subtype.val : F.target → N) ∘ F.equiv ∘ sourceMap F = d'.map :=
    funext F.chart_eq
  rw [← he, mfderiv_comp q
    (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
    ((F.equiv.contMDiff.comp (sourceMap_smooth F)).mdifferentiableAt (by decide)),
    mfderiv_subtype_val]
  change mfderiv IC J (F.equiv ∘ sourceMap F) q = _
  rw [mfderiv_comp q (F.equiv.contMDiff.mdifferentiableAt (by decide))
    ((sourceMap_smooth F).mdifferentiableAt (by decide)), sourceMap_deriv]

theorem normalizedMetric_eq (F : datumIsometry d d') : d'.normalizedMetric = d.normalizedMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro q u v
  rw [normalizedDatum.normalizedMetric_inner, normalizedDatum.normalizedMetric_inner, F.scalar_eq]
  congr 1
  have hh := congrArg (fun G : SmoothRiemannianMetric I F.source =>
    G.inner (sourceMap F q) (mfderiv IC I d.map q u) (mfderiv IC I d.map q v)) F.metric_eq
  erw [Diffeomorph.pullbackMetricCross_inner] at hh
  change g'.inner (F.equiv (sourceMap F q)).val
      (mfderiv I J F.equiv (sourceMap F q) (mfderiv IC I d.map q u))
      (mfderiv I J F.equiv (sourceMap F q) (mfderiv IC I d.map q v)) =
    g.inner (d.map q) (mfderiv IC I d.map q u) (mfderiv IC I d.map q v) at hh
  have hp : (F.equiv (sourceMap F q)).val = d'.map q := F.chart_eq q
  rw [hp] at hh
  rw [targetMap_deriv F q]
  exact hh

theorem controlledMetric_eq (F : datumIsometry d d') : d'.controlledMetric = d.controlledMetric := by
  change d'.normalizedMetric.restrictOpenOfSubset _ = d.normalizedMetric.restrictOpenOfSubset _
  rw [F.normalizedMetric_eq]
end DifferentialGeometry.Geometry.Neck.datumIsometry
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/Naturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/Scaling.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
private local instance : NeZero (Module.finrank ℝ E) := ⟨by rw [show Module.finrank ℝ E = 3 from Fact.out]; decide⟩

private theorem rescaled_scalar_pos (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    0 < metricScalarAt (scaleMetric c hc g) x₀ := by
  rw [metricScalarAt_scaleMetric]
  exact mul_pos (inv_pos.mpr hc) d.scalar_pos

private theorem rescaled_center_metric (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    scaleMetric (metricScalarAt (scaleMetric c hc g) x₀) (rescaled_scalar_pos d c hc)
        (scaleMetric c hc g) = scaleMetric (metricScalarAt g x₀) d.scalar_pos g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, metricScalarAt_scaleMetric]
  field_simp [hc.ne']

def rescaled (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    normalizedDatum (scaleMetric c hc g) x₀ δ k := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = Module.finrank ℝ E := by
    rw [show Module.finrank ℝ E = 3 from Fact.out]
    simp
  let hloc := isLocalDiffeomorph_of_injective_mfderiv d.map d.smooth d.immersion hdim
  refine
    { precision_pos := d.precision_pos
      precision_lt_one := d.precision_lt_one
      map := d.map
      smooth := d.smooth
      injective := d.injective
      immersion := d.immersion
      center_eq := d.center_eq
      scalar_pos := rescaled_scalar_pos d c hc
      retainedSide := d.retainedSide
      error_lt := ?_ }
  change metricDerivENormSupOn (controlledCylinder δ) k
    (pullbackMetricOfInjectiveLocalDiffeomorph
      (scaleMetric (metricScalarAt (scaleMetric c hc g) x₀) (rescaled_scalar_pos d c hc)
        (scaleMetric c hc g)) d.map hloc d.injective)
      (referenceMetric δ) (referenceMetric δ) < ENNReal.ofReal δ
  rw [rescaled_center_metric d c hc]
  exact d.error_lt

theorem rescaled_map (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    (d.rescaled c hc).map = d.map := rfl

theorem rescaled_retainedSide (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    (d.rescaled c hc).retainedSide = d.retainedSide := rfl

theorem rescaled_normalizedMetric (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    (d.rescaled c hc).normalizedMetric = d.normalizedMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  rw [normalizedMetric_inner, normalizedMetric_inner, rescaled_map,
    scaleMetric_inner, metricScalarAt_scaleMetric]
  field_simp [hc.ne']

theorem rescaled_controlledMetric (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    (d.rescaled c hc).controlledMetric = d.controlledMetric := by
  change (d.rescaled c hc).normalizedMetric.restrictOpenOfSubset _ = d.normalizedMetric.restrictOpenOfSubset _
  rw [rescaled_normalizedMetric]

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/Scaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/InsertionOrientation.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)

def controlledOrientation (B σ : ℝ) (hσ : σ ^ 2 = 1) : openCylinder B → openCylinder B :=
  fun q => ⟨(q.val.1, σ * q.val.2), by
    change -B < σ * q.val.2 ∧ σ * q.val.2 < B
    have hq : -B < q.val.2 ∧ q.val.2 < B := q.property
    rcases sq_eq_one_iff.mp hσ with rfl | rfl
    · simpa using hq
    · constructor <;> linarith [hq.1, hq.2]⟩

theorem controlledOrientation_involutive (B σ : ℝ) (hσ : σ ^ 2 = 1) :
    Involutive (controlledOrientation B σ hσ) := by
  intro q
  apply Subtype.ext
  change (q.val.1, σ * (σ * q.val.2)) = (q.val.1, q.val.2)
  congr 1
  calc
    _ = σ ^ 2 * q.val.2 := by ring
    _ = q.val.2 := by rw [hσ, one_mul]

private theorem controlledOrientation_buffered (δ σ : ℝ) (hσ : σ ^ 2 = 1)
    (q : openCylinder δ⁻¹) :
    Opens.inclusion (openCylinder_inv_le_bufferedCylinder δ) (controlledOrientation δ⁻¹ σ hσ q) =
      bufferedCylinderOrientation δ σ hσ (Opens.inclusion (openCylinder_inv_le_bufferedCylinder δ) q) := by
  apply Subtype.ext
  rw [bufferedCylinderOrientation_apply]
  rfl

namespace normalizedDatum
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem oriented_controlledMap (d : normalizedDatum g x₀ δ k) (q : openCylinder δ⁻¹) :
    d.oriented.controlledMap q =
      d.controlledMap (controlledOrientation δ⁻¹ d.retainedSign d.retainedSign_sq q) := by
  rw [controlledMap_apply, oriented_map, controlledMap_apply, controlledOrientation_buffered]

theorem oriented_controlledImage (d : normalizedDatum g x₀ δ k) :
    d.oriented.controlledImage = d.controlledImage := by
  apply Opens.ext
  change range d.oriented.controlledMap = range d.controlledMap
  have he : d.oriented.controlledMap =
      d.controlledMap ∘ controlledOrientation δ⁻¹ d.retainedSign d.retainedSign_sq :=
    funext d.oriented_controlledMap
  rw [he]
  exact (controlledOrientation_involutive δ⁻¹ d.retainedSign d.retainedSign_sq).surjective.range_comp _

theorem oriented_rescaled (d : normalizedDatum g x₀ δ k) (c : ℝ) (hc : 0 < c) :
    (d.rescaled c hc).oriented = d.oriented.rescaled c hc := rfl

end normalizedDatum
namespace datumIsometry
variable {E E' H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [Fact (Module.finrank ℝ E' = 3)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {g' : SmoothRiemannianMetric J N}
  {x₀ : M} {x₀' : N} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {d' : normalizedDatum g' x₀' δ k}

def oriented (F : datumIsometry d d') : datumIsometry d.oriented d'.oriented where
  source := F.source
  target := F.target
  image_source := fun q => F.image_source (bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq q)
  image_target := fun q => F.image_target (bufferedCylinderOrientation δ d'.retainedSign d'.retainedSign_sq q)
  equiv := F.equiv
  metric_eq := F.metric_eq
  chart_eq := by
    intro q
    have hσ : d'.retainedSign = d.retainedSign := by
      simp only [normalizedDatum.retainedSign, F.retainedSide_eq]
    have hz : bufferedCylinderOrientation δ d'.retainedSign d'.retainedSign_sq q =
        bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq q := by
      apply Subtype.ext
      simp only [bufferedCylinderOrientation_apply, hσ]
    exact (F.chart_eq (bufferedCylinderOrientation δ d.retainedSign d.retainedSign_sq q)).trans
      (congrArg d'.map hz.symm)
  scalar_eq := F.scalar_eq
  retainedSide_eq := rfl

theorem oriented_equiv (F : datumIsometry d d') : F.oriented.equiv = F.equiv := rfl
end datumIsometry
end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/InsertionOrientation.lean ======
