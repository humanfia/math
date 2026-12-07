-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/QuadraticBounds/TimeSlab.lean, DifferentialGeometry/Geometry/Metric/Family/Basic.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.QuadraticBounds.Unit
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Metric
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Submission.DG.Geometry.Connection.MetricCompatibility.Defs
import Submission.DG.Geometry.Metric.Comparison.BallMonotonicity
import Submission.DG.Geometry.Metric.Basic
import Submission.DG.Analysis.TimeInterval

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/QuadraticBounds/TimeSlab.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Tensor0SBundle Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

def metricTimeBundleQuad
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (q : {t : Real // t ∈ K} × TangentBundle I M) : Real :=
  (G q.1.1).inner q.2.proj q.2.2 q.2.2

def metricUnitTimeSlabRefQuad
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    Real :=
  (G q.1.1).inner
    (MetricUnitTangent.base (I := I) (M := M) q.2)
    (MetricUnitTangent.vec (I := I) (M := M) q.2)
    (MetricUnitTangent.vec (I := I) (M := M) q.2)

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlabRefQuad_cont_of_bundle
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hquad : Continuous (metricTimeBundleQuad (I := I) (M := M) G K)) :
    Continuous (metricUnitTimeSlabRefQuad (I := I) (M := M) G K g₀) := by
  let incl :
      ({t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) ->
        {t : Real // t ∈ K} × TangentBundle I M :=
    fun q => (q.1, q.2.1)
  have hincl : Continuous incl := by
    dsimp [incl]
    exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  change Continuous (metricTimeBundleQuad (I := I) (M := M) G K ∘ incl)
  exact hquad.comp hincl

noncomputable def metricUnitTimeSlabScale
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    Real :=
  (Real.sqrt (metricUnitTimeSlabRefQuad (I := I) (M := M) G K g₀ q))⁻¹

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem metricUnitTimeSlabRefQuad_pos
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    0 < metricUnitTimeSlabRefQuad (I := I) (M := M) G K g₀ q := by
  have hv : MetricUnitTangent.vec (I := I) (M := M) q.2 ≠ 0 := by
    intro hv0
    have hbad := MetricUnitTangent.unit (I := I) (M := M) q.2
    rw [hv0] at hbad
    norm_num at hbad
  exact (G q.1.1).pos
    (MetricUnitTangent.base (I := I) (M := M) q.2)
    (MetricUnitTangent.vec (I := I) (M := M) q.2) hv

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlabScale_cont
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hquad :
      Continuous (metricUnitTimeSlabRefQuad (I := I) (M := M) G K g₀)) :
    Continuous (metricUnitTimeSlabScale (I := I) (M := M) G K g₀) := by
  unfold metricUnitTimeSlabScale
  exact (Real.continuous_sqrt.comp hquad).inv₀
    (fun q => ne_of_gt
      (Real.sqrt_pos.mpr
        (metricUnitTimeSlabRefQuad_pos (I := I) (M := M) G K g₀ q)))

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlabScale_cont_of_bundle
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hquad : Continuous (metricTimeBundleQuad (I := I) (M := M) G K)) :
    Continuous (metricUnitTimeSlabScale (I := I) (M := M) G K g₀) :=
  metricUnitTimeSlabScale_cont (I := I) (M := M) G K g₀
    (metricUnitTimeSlabRefQuad_cont_of_bundle (I := I) (M := M) G K g₀ hquad)

noncomputable def metricUnitTimeSlabScaledBundle
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    TangentBundle I M :=
  ⟨MetricUnitTangent.base (I := I) (M := M) q.2,
    metricUnitTimeSlabScale (I := I) (M := M) G K g₀ q •
      MetricUnitTangent.vec (I := I) (M := M) q.2⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem metricUnitTimeSlabScaledBundle_unit
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    (G q.1.1).inner
      (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q).proj
      (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q).2
      (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q).2 = 1 := by
  let r : Real := metricUnitTimeSlabRefQuad (I := I) (M := M) G K g₀ q
  have hrpos : 0 < r := metricUnitTimeSlabRefQuad_pos (I := I) (M := M) G K g₀ q
  let s : Real := Real.sqrt r
  have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
  have hsne : s ≠ 0 := ne_of_gt hspos
  let a : Real := s⁻¹
  let x : M := MetricUnitTangent.base (I := I) (M := M) q.2
  let v : TangentSpace I x := MetricUnitTangent.vec (I := I) (M := M) q.2
  have hss : s * s = r := by
    simpa [sq] using (Real.sq_sqrt (le_of_lt hrpos))
  have haa : a * a * r = 1 := by
    have hmul : (s * s) * (s⁻¹ * s⁻¹) = 1 := by
      field_simp [hsne]
    calc
      a * a * r = (s⁻¹ * s⁻¹) * (s * s) := by
        rw [hss]
      _ = (s * s) * (s⁻¹ * s⁻¹) := by ring
      _ = 1 := hmul
  calc
    (G q.1.1).inner
        (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q).proj
        (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q).2
        (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q).2
        = a * a * r := by
          change (G q.1.1).inner x (a • v) (a • v) = a * a * r
          rw [metric_smul2]
          rfl
    _ = 1 := haa

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem tangentBundle_smul_cont :
    Continuous (fun p : Real × TangentBundle I M =>
      (⟨p.2.proj, p.1 • p.2.2⟩ : TangentBundle I M)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · change ContinuousAt (TotalSpace.proj ∘ Prod.snd) p₀
    exact (((FiberBundle.continuous_proj E (TangentSpace I)).comp
      continuous_snd).continuousAt)
  · let e := trivializationAt E (TangentSpace I : M -> Type _) p₀.2.proj
    have hbase :
        e.baseSet ∈ nhds p₀.2.proj :=
      e.open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M -> Type _) p₀.2.proj)
    have hev :
        ∀ᶠ p : Real × TangentBundle I M in nhds p₀, p.2.proj ∈ e.baseSet :=
      (((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd).continuousAt)
        hbase
    have hcoord :
        ContinuousAt (fun p : Real × TangentBundle I M => (e p.2).2) p₀ := by
      have hp :
          ContinuousAt (fun p : Real × TangentBundle I M => p.2) p₀ :=
        continuous_snd.continuousAt
      exact ((FiberBundle.continuousAt_totalSpace
        (F := E) (E := (TangentSpace I : M -> Type _))
        (f := fun p : Real × TangentBundle I M => p.2)).mp hp).2
    change
      ContinuousAt
        (fun p : Real × TangentBundle I M =>
          (e (⟨p.2.proj, p.1 • p.2.2⟩ : TangentBundle I M)).2) p₀
    refine ContinuousAt.congr (continuousAt_fst.smul hcoord) ?_
    filter_upwards [hev] with p hp
    calc
      p.1 • (e p.2).2
          = p.1 • (e.linearMapAt Real p.2.proj p.2.2) := by
              rw [e.coe_linearMapAt_of_mem (R := Real) hp]
      _ = e.linearMapAt Real p.2.proj (p.1 • p.2.2) := by
              rw [map_smul]
      _ = (e (⟨p.2.proj, p.1 • p.2.2⟩ : TangentBundle I M)).2 := by
              rw [e.coe_linearMapAt_of_mem (R := Real) hp]

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlabScaledBundle_cont_of_bundle
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hquad : Continuous (metricTimeBundleQuad (I := I) (M := M) G K)) :
    Continuous (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀) := by
  have hscale :
      Continuous (metricUnitTimeSlabScale (I := I) (M := M) G K g₀) :=
    metricUnitTimeSlabScale_cont_of_bundle (I := I) (M := M) G K g₀ hquad
  let sourceToPair :
      ({t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) ->
        Real × TangentBundle I M :=
    fun q => (metricUnitTimeSlabScale (I := I) (M := M) G K g₀ q, q.2.1)
  have hpair : Continuous sourceToPair := by
    dsimp [sourceToPair]
    exact hscale.prodMk (continuous_subtype_val.comp continuous_snd)
  change Continuous
    ((fun p : Real × TangentBundle I M ↦
      (⟨p.2.proj, p.1 • p.2.2⟩ : TangentBundle I M)) ∘ sourceToPair)
  exact tangentBundle_smul_cont (I := I) (M := M).comp hpair

noncomputable def metricUnitTimeSlabParam
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    MetricUnitTangentTimeSlab (I := I) (M := M) G K := by
  let t : Real := q.1.1
  let x : M := MetricUnitTangent.base (I := I) (M := M) q.2
  let v : TangentSpace I x := MetricUnitTangent.vec (I := I) (M := M) q.2
  have hv : v ≠ 0 := by
    intro hv0
    have hbad : (0 : Real) = 1 := by
      simpa [x, v, hv0] using
        (MetricUnitTangent.unit (I := I) (M := M) q.2)
    norm_num at hbad
  let r : Real := (G t).inner x v v
  have hrpos : 0 < r := (G t).pos x v hv
  let s : Real := Real.sqrt r
  have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
  have hsne : s ≠ 0 := ne_of_gt hspos
  let a : Real := s⁻¹
  let u : TangentSpace I x := a • v
  have hss : s * s = r := by
    simpa [sq] using (Real.sq_sqrt (le_of_lt hrpos))
  have hunit : (G t).inner x u u = 1 := by
    have haa : a * a * r = 1 := by
      have hmul : (s * s) * (s⁻¹ * s⁻¹) = 1 := by
        field_simp [hsne]
      calc
        a * a * r = (s⁻¹ * s⁻¹) * (s * s) := by
          rw [hss]
        _ = (s * s) * (s⁻¹ * s⁻¹) := by ring
        _ = 1 := hmul
    calc
      (G t).inner x u u = a * a * r := by
        simpa [u, r] using metric_smul2 (I := I) (M := M) (G t) a v
      _ = 1 := haa
  exact ⟨(q.1, (⟨x, u⟩ : TangentBundle I M)), hunit⟩

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
@[simp]
theorem metricUnitTimeSlabParam_time
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (q : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) :
    MetricUnitTangentTimeSlab.time (I := I) (M := M)
      (metricUnitTimeSlabParam (I := I) (M := M) G K g₀ q) = q.1.1 := by
  rfl

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlabParam_cont_of_scaledBundle
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hscaled :
      Continuous (metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀)) :
    Continuous (metricUnitTimeSlabParam (I := I) (M := M) G K g₀) := by
  let pairMap :
      ({t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀) ->
        {t : Real // t ∈ K} × TangentBundle I M :=
    fun q => (q.1, metricUnitTimeSlabScaledBundle (I := I) (M := M) G K g₀ q)
  have hpair : Continuous pairMap := by
    dsimp [pairMap]
    exact continuous_fst.prodMk hscaled
  have hsub :
      Continuous (fun q =>
        (⟨pairMap q,
          metricUnitTimeSlabScaledBundle_unit (I := I) (M := M) G K g₀ q⟩ :
          MetricUnitTangentTimeSlab (I := I) (M := M) G K)) :=
    Continuous.subtype_mk hpair
      (fun q => metricUnitTimeSlabScaledBundle_unit (I := I) (M := M) G K g₀ q)
  refine hsub.congr ?_
  intro q
  apply Subtype.ext
  simp [pairMap, metricUnitTimeSlabParam, metricUnitTimeSlabScaledBundle,
    metricUnitTimeSlabScale, metricUnitTimeSlabRefQuad,
    MetricUnitTangent.base, MetricUnitTangent.vec]

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlabParam_cont_of_bundle
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hquad : Continuous (metricTimeBundleQuad (I := I) (M := M) G K)) :
    Continuous (metricUnitTimeSlabParam (I := I) (M := M) G K g₀) :=
  metricUnitTimeSlabParam_cont_of_scaledBundle (I := I) (M := M) G K g₀
    (metricUnitTimeSlabScaledBundle_cont_of_bundle (I := I) (M := M) G K g₀ hquad)

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem metricUnitTimeSlabParam_surjective
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M) :
    Function.Surjective
      (metricUnitTimeSlabParam (I := I) (M := M) G K g₀) := by
  rintro ⟨⟨⟨t, ht⟩, ⟨x, v⟩⟩, hGunit⟩
  have hGtunit : (G t).inner x v v = 1 := by
    simpa using hGunit
  have hv : v ≠ 0 := by
    intro hv0
    have hbad := hGtunit
    rw [hv0] at hbad
    norm_num at hbad
  let r₀ : Real := g₀.inner x v v
  have hr₀pos : 0 < r₀ := g₀.pos x v hv
  let s₀ : Real := Real.sqrt r₀
  have hs₀pos : 0 < s₀ := Real.sqrt_pos.mpr hr₀pos
  have hs₀ne : s₀ ≠ 0 := ne_of_gt hs₀pos
  let a₀ : Real := s₀⁻¹
  let u : TangentSpace I x := a₀ • v
  have hs₀s₀ : s₀ * s₀ = r₀ := by
    simpa [sq] using (Real.sq_sqrt (le_of_lt hr₀pos))
  have hunit₀ : g₀.inner x u u = 1 := by
    have haa : a₀ * a₀ * r₀ = 1 := by
      have hmul : (s₀ * s₀) * (s₀⁻¹ * s₀⁻¹) = 1 := by
        field_simp [hs₀ne]
      calc
        a₀ * a₀ * r₀ = (s₀⁻¹ * s₀⁻¹) * (s₀ * s₀) := by
          rw [hs₀s₀]
        _ = (s₀ * s₀) * (s₀⁻¹ * s₀⁻¹) := by ring
        _ = 1 := hmul
    calc
      g₀.inner x u u = a₀ * a₀ * r₀ := by
        simpa [u, r₀] using metric_smul2 (I := I) (M := M) g₀ a₀ v
      _ = 1 := haa
  let p₀ : MetricUnitTangent (I := I) (M := M) g₀ :=
    ⟨(⟨x, u⟩ : TangentBundle I M), hunit₀⟩
  let source : {t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀ :=
    (⟨t, ht⟩, p₀)
  refine ⟨source, ?_⟩
  apply Subtype.ext
  dsimp [source, metricUnitTimeSlabParam, p₀, u, a₀]
  have hsqrtRaw :
      Real.sqrt (s₀⁻¹ * (s₀⁻¹ * (G t).inner x v v)) = s₀⁻¹ := by
    rw [hGtunit, mul_one]
    have hnonneg : 0 ≤ s₀⁻¹ := le_of_lt (inv_pos.mpr hs₀pos)
    have hsq : s₀⁻¹ * s₀⁻¹ = (s₀⁻¹) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg hnonneg
  have hvecRaw :
      (Real.sqrt (s₀⁻¹ * (s₀⁻¹ * (G t).inner x v v)))⁻¹ •
          (s₀⁻¹ • v) = v := by
    rw [hsqrtRaw]
    calc
      (s₀⁻¹)⁻¹ • (s₀⁻¹ • v) = ((s₀⁻¹)⁻¹ * s₀⁻¹) • v := by
        simp [smul_smul]
      _ = v := by
        have hcoef : (s₀⁻¹)⁻¹ * s₀⁻¹ = 1 := by
          field_simp [hs₀ne]
        rw [hcoef]
        simp
  rw [hGtunit, mul_one] at hvecRaw
  congr 2
  change (Real.sqrt ((G t).inner x (s₀⁻¹ • v) (s₀⁻¹ • v)))⁻¹ •
    (s₀⁻¹ • v) = v
  rw [metric_smul2, hGtunit, mul_one]
  exact hvecRaw

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlab_compact_of_param
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hsource :
      IsCompact
        (Set.univ :
          Set ({t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀)))
    (hcont :
      Continuous (metricUnitTimeSlabParam (I := I) (M := M) G K g₀))
    (hsurj :
      Function.Surjective
        (metricUnitTimeSlabParam (I := I) (M := M) G K g₀)) :
    IsCompact
      (Set.univ : Set (MetricUnitTangentTimeSlab (I := I) (M := M) G K)) := by
  simpa [Set.image_univ, hsurj.range_eq] using hsource.image hcont

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlab_compact_of_param_cont
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hsource :
      IsCompact
        (Set.univ :
          Set ({t : Real // t ∈ K} × MetricUnitTangent (I := I) (M := M) g₀)))
    (hcont :
      Continuous (metricUnitTimeSlabParam (I := I) (M := M) G K g₀)) :
    IsCompact
      (Set.univ : Set (MetricUnitTangentTimeSlab (I := I) (M := M) G K)) :=
  metricUnitTimeSlab_compact_of_param (I := I) (M := M) G K g₀ hsource hcont
    (metricUnitTimeSlabParam_surjective (I := I) (M := M) G K g₀)

omit [FiniteDimensional ℝ E] in
theorem metricUnitTimeSlab_compact_of_param_cont_compactSpace
    (G : Real -> SmoothRiemannianMetric I M) (K : Set Real)
    (g₀ : SmoothRiemannianMetric I M)
    [CompactSpace {t : Real // t ∈ K}]
    [CompactSpace (MetricUnitTangent (I := I) (M := M) g₀)]
    (hcont :
      Continuous (metricUnitTimeSlabParam (I := I) (M := M) G K g₀)) :
    IsCompact
      (Set.univ : Set (MetricUnitTangentTimeSlab (I := I) (M := M) G K)) :=
  metricUnitTimeSlab_compact_of_param_cont (I := I) (M := M) G K g₀
    isCompact_univ hcont

theorem metricUnitTimeSlab_icc_compact_of_param_cont
    [CompactSpace M] [T2Space M]
    (G : Real -> SmoothRiemannianMetric I M) (t0 t1 : Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hcont :
      Continuous (metricUnitTimeSlabParam (I := I) (M := M)
        G (Set.Icc t0 t1) g₀)) :
    IsCompact
      (Set.univ :
        Set (MetricUnitTangentTimeSlab (I := I) (M := M) G
          (Set.Icc t0 t1))) := by
  let : CompactSpace {t : Real // t ∈ Set.Icc t0 t1} :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hsource :
      IsCompact
        (Set.univ :
          Set ({t : Real // t ∈ Set.Icc t0 t1} ×
            MetricUnitTangent (I := I) (M := M) g₀)) := by
    convert
      (isCompact_univ.prod
        (metricUnit_compact (I := I) (M := M) g₀) :
        IsCompact
          ((Set.univ : Set {t : Real // t ∈ Set.Icc t0 t1}) ×ˢ
            (Set.univ : Set (MetricUnitTangent (I := I) (M := M) g₀)))) using 1
    ext q
    simp
  exact metricUnitTimeSlab_compact_of_param_cont
    (I := I) (M := M) G (Set.Icc t0 t1) g₀ hsource hcont

theorem metricUnitTimeSlab_icc_compact_of_bundle
    [CompactSpace M] [T2Space M]
    (G : Real -> SmoothRiemannianMetric I M) (t0 t1 : Real)
    (g₀ : SmoothRiemannianMetric I M)
    (hquad :
      Continuous (metricTimeBundleQuad (I := I) (M := M) G (Set.Icc t0 t1))) :
    IsCompact
      (Set.univ :
        Set (MetricUnitTangentTimeSlab (I := I) (M := M) G
          (Set.Icc t0 t1))) :=
  metricUnitTimeSlab_icc_compact_of_param_cont (I := I) (M := M) G t0 t1 g₀
    (metricUnitTimeSlabParam_cont_of_bundle (I := I) (M := M)
      G (Set.Icc t0 t1) g₀ hquad)

omit [FiniteDimensional ℝ E] in
theorem unitAbsBound_to_all
    (g : SmoothRiemannianMetric I M)
    (A : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {C : Real}
    (hunit :
      ∀ p : MetricUnitTangent (I := I) (M := M) g,
        |quad02 (I := I) (M := M)
          (A (MetricUnitTangent.base (I := I) (M := M) p))
          (MetricUnitTangent.vec (I := I) (M := M) p)| ≤ C) :
    ∀ x (v : TangentSpace I x),
      |quad02 (I := I) (M := M) (A x) v| ≤ C * g.inner x v v := by
  intro x v
  by_cases hv : v = 0
  · subst v
    have hzero :
        quad02 (I := I) (M := M) (A x) (0 : TangentSpace I x) = 0 := by
      simpa using tensor02_smul2 (I := I) (M := M) (A x)
        0 (0 : TangentSpace I x)
    simp [hzero]
  let r : Real := g.inner x v v
  have hrpos : 0 < r := g.pos x v hv
  let s : Real := Real.sqrt r
  have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
  have hsne : s ≠ 0 := ne_of_gt hspos
  let a : Real := s⁻¹
  let u : TangentSpace I x := a • v
  have hss : s * s = r := by
    simpa [sq] using (Real.sq_sqrt (le_of_lt hrpos))
  have hunit_u : g.inner x u u = 1 := by
    have haa : a * a * r = 1 := by
      have hmul : (s * s) * (s⁻¹ * s⁻¹) = 1 := by
        field_simp [hsne]
      calc
        a * a * r = (s⁻¹ * s⁻¹) * (s * s) := by
          rw [hss]
        _ = (s * s) * (s⁻¹ * s⁻¹) := by ring
        _ = 1 := hmul
    calc
      g.inner x u u = a * a * r := by
        simpa [u, r] using metric_smul2 (I := I) (M := M) g a v
      _ = 1 := haa
  have hu_bound := hunit
    (⟨(⟨x, u⟩ : TangentBundle I M), hunit_u⟩ :
      MetricUnitTangent (I := I) (M := M) g)
  have hv_from_u : s • u = v := by
    calc
      s • u = (s * a) • v := by simp [u, smul_smul]
      _ = v := by
        have hsa : s * a = 1 := by simp [a, hsne]
        simp [hsa]
  have hscale :
      quad02 (I := I) (M := M) (A x) v =
        s * s * quad02 (I := I) (M := M) (A x) u := by
    rw [← hv_from_u]
    exact tensor02_smul2 (I := I) (M := M) (A x) s u
  have hs2_nonneg : 0 ≤ s * s := mul_nonneg (le_of_lt hspos) (le_of_lt hspos)
  calc
    |quad02 (I := I) (M := M) (A x) v|
        = s * s * |quad02 (I := I) (M := M) (A x) u| := by
          rw [hscale, abs_mul, abs_of_nonneg hs2_nonneg]
    _ ≤ s * s * C := mul_le_mul_of_nonneg_left hu_bound hs2_nonneg
    _ = C * g.inner x v v := by
      rw [hss]
      ring

omit [FiniteDimensional ℝ E] in
theorem compactUnitSlab_absBound
    (G : Real -> SmoothRiemannianMetric I M)
    (A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (t0 t1 : Real)
    [TopologicalSpace (MetricUnitTangentSlab (I := I) (M := M) G t0 t1)]
    (hcompact :
      IsCompact (Set.univ : Set (MetricUnitTangentSlab (I := I) (M := M) G t0 t1)))
    (hcont : Continuous
      (fun p : MetricUnitTangentSlab (I := I) (M := M) G t0 t1 =>
        |quad02 (I := I) (M := M)
          (A p.1.1 (MetricUnitTangent.base (I := I) (M := M) p.2))
          (MetricUnitTangent.vec (I := I) (M := M) p.2)|)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ t, t ∈ Set.Icc t0 t1 ->
        ∀ x (v : TangentSpace I x),
          |quad02 (I := I) (M := M) (A t x) v| ≤ C * (G t).inner x v v := by
  classical
  let slab := MetricUnitTangentSlab (I := I) (M := M) G t0 t1
  let f : slab -> Real :=
    fun p =>
      |quad02 (I := I) (M := M)
        (A p.1.1 (MetricUnitTangent.base (I := I) (M := M) p.2))
        (MetricUnitTangent.vec (I := I) (M := M) p.2)|
  by_cases hne : (Set.univ : Set slab).Nonempty
  · obtain ⟨p0, _hp0, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
    let C : Real := f p0
    have hC : 0 ≤ C := by
      dsimp [C, f]
      positivity
    refine ⟨C, hC, ?_⟩
    intro t ht x v
    apply unitAbsBound_to_all (I := I) (M := M) (g := G t)
      (A := A t)
    intro p
    let q : slab := ⟨⟨t, ht⟩, p⟩
    have hq := (isMaxOn_iff.mp hmax) q (Set.mem_univ q)
    exact hq
  · refine ⟨0, le_rfl, ?_⟩
    intro t ht x v
    apply unitAbsBound_to_all (I := I) (M := M) (g := G t)
      (A := A t)
    intro p
    exfalso
    exact hne ⟨⟨⟨t, ht⟩, p⟩, Set.mem_univ _⟩

omit [FiniteDimensional ℝ E] in
theorem compactUnitTimeSlab_absBound
    (G : Real -> SmoothRiemannianMetric I M)
    (A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (K : Set Real)
    (hcompact :
      IsCompact
        (Set.univ :
          Set (MetricUnitTangentTimeSlab (I := I) (M := M) G K)))
    (hcont : Continuous
      (fun p : MetricUnitTangentTimeSlab (I := I) (M := M) G K =>
        |quad02 (I := I) (M := M)
          (A (MetricUnitTangentTimeSlab.time (I := I) (M := M) p)
            (MetricUnitTangentTimeSlab.base (I := I) (M := M) p))
          (MetricUnitTangentTimeSlab.vec (I := I) (M := M) p)|)) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ t, t ∈ K ->
        ∀ x (v : TangentSpace I x),
          |quad02 (I := I) (M := M) (A t x) v| ≤ C * (G t).inner x v v := by
  classical
  let slab := MetricUnitTangentTimeSlab (I := I) (M := M) G K
  let f : slab -> Real :=
    fun p =>
      |quad02 (I := I) (M := M)
        (A (MetricUnitTangentTimeSlab.time (I := I) (M := M) p)
          (MetricUnitTangentTimeSlab.base (I := I) (M := M) p))
        (MetricUnitTangentTimeSlab.vec (I := I) (M := M) p)|
  by_cases hne : (Set.univ : Set slab).Nonempty
  · obtain ⟨p0, _hp0, hmax⟩ := hcompact.exists_isMaxOn hne hcont.continuousOn
    let C : Real := f p0
    have hC : 0 ≤ C := by
      dsimp [C, f]
      positivity
    refine ⟨C, hC, ?_⟩
    intro t ht x v
    apply unitAbsBound_to_all (I := I) (M := M) (g := G t)
      (A := A t)
    intro p
    let q : slab := ⟨(⟨t, ht⟩, (p.1 : TangentBundle I M)), by
      exact MetricUnitTangent.unit (I := I) (M := M) p⟩
    have hq := (isMaxOn_iff.mp hmax) q (Set.mem_univ q)
    simpa [C, f, q, MetricUnitTangent.base, MetricUnitTangent.vec,
      MetricUnitTangentTimeSlab.time, MetricUnitTangentTimeSlab.base,
      MetricUnitTangentTimeSlab.vec, MetricUnitTangentTimeSlab.bundlePoint] using hq
  · refine ⟨0, le_rfl, ?_⟩
    intro t ht x v
    apply unitAbsBound_to_all (I := I) (M := M) (g := G t)
      (A := A t)
    intro p
    exfalso
    let q : slab := ⟨(⟨t, ht⟩, (p.1 : TangentBundle I M)), by
      exact MetricUnitTangent.unit (I := I) (M := M) p⟩
    exact hne ⟨q, Set.mem_univ q⟩

theorem timeSlabAbsQuadCont
    (G : Real -> SmoothRiemannianMetric I M)
    (A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (K : Set Real)
    (hA :
      Continuous (fun q : {t : Real // t ∈ K} × TangentBundle I M =>
        TotalSpace.mk' (Tensor0SModel 2 Real E)
          (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
          (A q.1.1 q.2.proj))) :
    Continuous
      (fun p : MetricUnitTangentTimeSlab (I := I) (M := M) G K =>
        |quad02 (I := I) (M := M)
          (A (MetricUnitTangentTimeSlab.time (I := I) (M := M) p)
            (MetricUnitTangentTimeSlab.base (I := I) (M := M) p))
          (MetricUnitTangentTimeSlab.vec (I := I) (M := M) p)|) := by
  let P := MetricUnitTangentTimeSlab (I := I) (M := M) G K
  let b : P -> M := fun p => MetricUnitTangentTimeSlab.base (I := I) (M := M) p
  let T : (p : P) -> Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (b p) :=
    fun p => A (MetricUnitTangentTimeSlab.time (I := I) (M := M) p) (b p)
  let v : Fin 2 -> (p : P) -> TangentSpace I (b p) :=
    fun _ p => MetricUnitTangentTimeSlab.vec (I := I) (M := M) p
  have hb : Continuous b := by
    dsimp [b, MetricUnitTangentTimeSlab.base, MetricUnitTangentTimeSlab.bundlePoint]
    exact (FiberBundle.continuous_proj E (TangentSpace I)).comp
      (continuous_snd.comp continuous_subtype_val)
  have hT : Continuous (fun p : P =>
      TotalSpace.mk' (Tensor0SModel 2 Real E)
        (E := fun x : M => Tensor0SSpace 2 I x) (b p) (T p)) := by
    change Continuous
      ((fun q : {t : Real // t ∈ K} × TangentBundle I M ↦
        TotalSpace.mk' (Tensor0SModel 2 Real E)
          (E := fun x : M ↦ Tensor0SSpace 2 I x) q.2.proj
            (A q.1 q.2.proj)) ∘ Subtype.val)
    exact hA.comp continuous_subtype_val
  have hv : ∀ i : Fin 2, Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b p) (v i p)) := by
    intro i
    change Continuous (Prod.snd ∘ Subtype.val : P → TangentBundle I M)
    exact continuous_snd.comp continuous_subtype_val
  have hEval := TensorMultilinear.continuous_section_apply_base
    (𝕜 := Real) (I := I) (M := M) (P := P) (n := 2)
    b hb T hT v hv
  change Continuous (fun p : P ↦
    |Tensor0SSpace.toModel (T p) (fun i : Fin 2 ↦ v i p)|)
  exact hEval.abs

theorem metric_lower_icc
    [CompactSpace M] [T2Space M]
    (G : Real → SmoothRiemannianMetric I M) (t0 t1 : Real)
    (gRef : SmoothRiemannianMetric I M)
    (hquad :
      Continuous
        (metricTimeBundleQuad (I := I) (M := M) G (Set.Icc t0 t1))) :
    ∃ c : Real, 0 < c ∧
      ∀ t, t ∈ Set.Icc t0 t1 →
        ∀ x (v : TangentSpace I x),
          c * gRef.inner x v v ≤ (G t).inner x v v := by
  classical
  let K : Set Real := Set.Icc t0 t1
  have hcompact :
      IsCompact
        (Set.univ :
          Set (MetricUnitTangentTimeSlab (I := I) (M := M) G K)) := by
    simpa only [K] using
      metricUnitTimeSlab_icc_compact_of_bundle
        (I := I) (M := M) G t0 t1 gRef hquad
  have hcont :
      Continuous
        (fun p : MetricUnitTangentTimeSlab (I := I) (M := M) G K =>
          |quad02 (I := I) (M := M)
            (Tensor0SBundle.metricTensorField (I := I) gRef
              (MetricUnitTangentTimeSlab.base (I := I) (M := M) p))
            (MetricUnitTangentTimeSlab.vec (I := I) (M := M) p)|) := by
    change Continuous (fun p : MetricUnitTangentTimeSlab (I := I) (M := M) G K =>
      |gRef.inner p.val.2.proj p.val.2.2 p.val.2.2|)
    exact ((metricQuad_cont (I := I) (M := M) gRef).comp
      (continuous_snd.comp continuous_subtype_val)).abs
  obtain ⟨C, hC, hbound⟩ :=
    compactUnitTimeSlab_absBound (I := I) (M := M) G
      (fun _ x => Tensor0SBundle.metricTensorField (I := I) gRef x)
      K hcompact hcont
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨(C + 1)⁻¹, inv_pos.mpr hC1, ?_⟩
  intro t ht x v
  have href : 0 ≤ gRef.inner x v v := by
    by_cases hv : v = 0
    · subst v
      simp
    · exact (gRef.pos x v hv).le
  have hGt : 0 ≤ (G t).inner x v v := by
    by_cases hv : v = 0
    · subst v
      simp
    · exact ((G t).pos x v hv).le
  have hraw := hbound t (by simpa only [K] using ht) x v
  have href_le : gRef.inner x v v ≤ C * (G t).inner x v v := by
    simpa [quad02, Tensor0SBundle.metricTensorField_apply,
      abs_of_nonneg href] using hraw
  have hratio : (C + 1)⁻¹ * C ≤ 1 :=
    (inv_mul_le_one₀ hC1).2 (by linarith)
  calc
    (C + 1)⁻¹ * gRef.inner x v v
        ≤ (C + 1)⁻¹ * (C * (G t).inner x v v) :=
      mul_le_mul_of_nonneg_left href_le (inv_pos.mpr hC1).le
    _ = ((C + 1)⁻¹ * C) * (G t).inner x v v := by ring
    _ ≤ 1 * (G t).inner x v v :=
      mul_le_mul_of_nonneg_right hratio hGt
    _ = (G t).inner x v v := one_mul _

end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/QuadraticBounds/TimeSlab.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/Basic.lean ======
section

open DifferentialGeometry.Geometry.Curvature


set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {Time : Type*}

structure MetricConnectionFamily (Time : Type*) where
  metric : Time -> SmoothRiemannianMetric I M
  connection : Time -> CovariantDerivative I E (TangentSpace I : M -> Type _)
  metricCompatible : forall t : Time,
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) (connection t)
      (metric t)

structure MetricConnectionFamilyOn (D : RealTimeInterval) where
  metric : Real -> SmoothRiemannianMetric I M
  connection : Real -> CovariantDerivative I E (TangentSpace I : M -> Type _)
  metricCompatible : forall t : RealTimeInterval.FlowTime D,
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (connection (t : Real)) (metric (t : Real))

namespace MetricConnectionFamily

def restrict
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (D : RealTimeInterval) :
    MetricConnectionFamilyOn (I := I) (M := M) D where
  metric := G.metric
  connection := G.connection
  metricCompatible := fun t => G.metricCompatible (t : Real)

@[simp] theorem restrict_metric
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (D : RealTimeInterval) (t : Real) :
    (G.restrict D).metric t = G.metric t := by
  rfl

@[simp] theorem restrict_connection
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (D : RealTimeInterval) (t : Real) :
    (G.restrict D).connection t = G.connection t := by
  rfl

end MetricConnectionFamily

namespace MetricConnectionFamilyOn


def toFlowTimeFamily
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) :
    MetricConnectionFamily (I := I) (M := M) (RealTimeInterval.FlowTime D) where
  metric := fun t => G.metric (t : Real)
  connection := fun t => G.connection (t : Real)
  metricCompatible := fun t => G.metricCompatible t


def toRegularTimeFamily
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D) :
    MetricConnectionFamily (I := I) (M := M) (RealTimeInterval.RegularTime D) where
  metric := fun t => G.metric (t : Real)
  connection := fun t => G.connection (t : Real)
  metricCompatible := fun t => G.metricCompatible (RealTimeInterval.regularToFlow t)


def metricAt
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    SmoothRiemannianMetric I M :=
  G.metric (t : Real)


def connectionAt
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    CovariantDerivative I E (TangentSpace I : M -> Type _) :=
  G.connection (t : Real)

@[simp] theorem metricAt_eq
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    G.metricAt t = G.metric (t : Real) := by
  rfl

@[simp] theorem connectionAt_eq
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    G.connectionAt t = G.connection (t : Real) := by
  rfl


theorem metricCompatibleAt
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.FlowTime D) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) (G.connectionAt t)
      (G.metricAt t) := by
  exact G.metricCompatible t


theorem metricCompatibleAt_regular
    {D : RealTimeInterval}
    (G : MetricConnectionFamilyOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) :
    DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (G.connection (t : Real)) (G.metric (t : Real)) := by
  exact G.metricCompatible (RealTimeInterval.regularToFlow t)

end MetricConnectionFamilyOn

section IntervalSmoothness

variable [FiniteDimensional Real E]

def tensor0SFamilyContinuousOnSet
    (s : Nat) (K : Set Real)
    (A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    Prop :=
  Continuous (fun q : {t : Real // t ∈ K} × M =>
    TotalSpace.mk' (Tensor0SModel s Real E)
      (E := fun x : M => Tensor0SSpace s I x) q.2 (A q.1.1 q.2))

abbrev SmoothTwoTensorFamily : Type _ :=
  Real -> Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞)) 2

structure SmoothTwoTensorFamilyOnSet
    (K : Set Real) (A : SmoothTwoTensorFamily (I := I) (M := M)) : Prop where
  coeff :
    ∀ (x : M) (X Y : TangentSpace I x),
      ContDiffOn Real ⊤
        (fun t : Real => A t x (fun i : Fin 2 => if i = 0 then X else Y)) K
  tensor_cont :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => A t x)

namespace tensor0SFamilyContinuousOnSet


theorem mono
    {s : Nat} {K L : Set Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s L A)
    (hKL : K ⊆ L) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A := by
  unfold tensor0SFamilyContinuousOnSet at hA ⊢
  let incl : {t : Real // t ∈ K} × M -> {t : Real // t ∈ L} × M :=
    fun q => (⟨q.1.1, hKL q.1.2⟩, q.2)
  have htime : Continuous (fun q : {t : Real // t ∈ K} × M =>
      (⟨q.1.1, hKL q.1.2⟩ : {t : Real // t ∈ L})) := by
    exact ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
  have hincl : Continuous incl := by
    dsimp [incl]
    exact htime.prodMk continuous_snd
  exact hA.comp hincl


theorem comp_time
    {s : Nat} {K L : Set Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s L A)
    {φ : Real -> Real} (hφ : Continuous φ) (hmaps : Set.MapsTo φ K L) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K
      (fun t x => A (φ t) x) := by
  unfold tensor0SFamilyContinuousOnSet at hA ⊢
  let pull : {t : Real // t ∈ K} × M -> {t : Real // t ∈ L} × M :=
    fun q => (⟨φ q.1.1, hmaps q.1.2⟩, q.2)
  have htime : Continuous (fun q : {t : Real // t ∈ K} × M =>
      (⟨φ q.1.1, hmaps q.1.2⟩ : {t : Real // t ∈ L})) := by
    exact ((hφ.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  have hpull : Continuous pull := by
    dsimp [pull]
    exact htime.prodMk continuous_snd
  exact hA.comp hpull

theorem of_union_closedOpen
    {s : Nat} {a c b : Real} (hac : a < c)
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (h1 : tensor0SFamilyContinuousOnSet (I := I) (M := M) s (Set.Ico a c) A)
    (h2 : tensor0SFamilyContinuousOnSet (I := I) (M := M) s (Set.Ioo a b) A) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s (Set.Ico a b) A := by
  unfold tensor0SFamilyContinuousOnSet at h1 h2 ⊢
  rw [continuous_iff_continuousAt]
  rintro q
  rcases lt_or_ge (q.1.1 : Real) c with hlt | hge
  · have hopen : IsOpen {q' : {t : Real // t ∈ Set.Ico a b} × M | (q'.1.1 : Real) < c} :=
      isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const
    have hcont : ContinuousOn
        (fun q' : {t : Real // t ∈ Set.Ico a b} × M =>
          TotalSpace.mk' (Tensor0SModel s Real E)
            (E := fun x : M => Tensor0SSpace s I x) q'.2 (A q'.1.1 q'.2))
        {q' : {t : Real // t ∈ Set.Ico a b} × M | (q'.1.1 : Real) < c} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine h1.comp (f := fun w : {q' : {t : Real // t ∈ Set.Ico a b} × M //
          (q'.1.1 : Real) < c} =>
          (⟨w.1.1.1, Set.mem_Ico.mpr ⟨(Set.mem_Ico.mp w.1.1.2).1, w.2⟩⟩, w.1.2)) ?_
      exact (((continuous_subtype_val.comp continuous_fst).comp
        continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact hcont.continuousAt (hopen.mem_nhds hlt)
  · have hopen : IsOpen {q' : {t : Real // t ∈ Set.Ico a b} × M | a < (q'.1.1 : Real)} :=
      isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)
    have hcont : ContinuousOn
        (fun q' : {t : Real // t ∈ Set.Ico a b} × M =>
          TotalSpace.mk' (Tensor0SModel s Real E)
            (E := fun x : M => Tensor0SSpace s I x) q'.2 (A q'.1.1 q'.2))
        {q' : {t : Real // t ∈ Set.Ico a b} × M | a < (q'.1.1 : Real)} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine h2.comp (f := fun w : {q' : {t : Real // t ∈ Set.Ico a b} × M //
          a < (q'.1.1 : Real)} =>
          (⟨w.1.1.1, Set.mem_Ioo.mpr ⟨w.2, (Set.mem_Ico.mp w.1.1.2).2⟩⟩, w.1.2)) ?_
      exact (((continuous_subtype_val.comp continuous_fst).comp
        continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact hcont.continuousAt (hopen.mem_nhds (lt_of_lt_of_le hac hge))

theorem congr
    {s : Nat} {K : Set Real}
    {A B : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A)
    (hAB : ∀ t ∈ K, ∀ x : M, A t x = B t x) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K B := by
  unfold tensor0SFamilyContinuousOnSet at hA ⊢
  refine hA.congr (fun q => ?_)
  rw [hAB q.1.1 q.1.2 q.2]


theorem const_smul
    {s : Nat} {K : Set Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (c : Real)
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K
      (fun t x => c • A t x) := by
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) s
  unfold tensor0SFamilyContinuousOnSet at hA ⊢
  rw [continuous_iff_continuousAt] at hA ⊢
  intro q
  have hAq := hA q
  rw [FiberBundle.continuousAt_totalSpace] at hAq ⊢
  refine ⟨hAq.1, ?_⟩
  set e := trivializationAt (Tensor0SModel s Real E)
    (fun x => Tensor0SSpace s I x) q.2 with he
  have hbase : ∀ᶠ x in nhds q, x.2 ∈ e.baseSet :=
    continuousAt_snd (e.open_baseSet.mem_nhds (by
      rw [he]
      exact mem_baseSet_trivializationAt _ _ q.2))
  refine (hAq.2.const_smul c).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with x hx
  exact (e.linear Real hx).map_smul c (A x.1.1 x.2)


theorem add
    {s : Nat} {K : Set Real}
    {A B : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A)
    (hB : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K B) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K
      (fun t x => A t x + B t x) := by
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) s
  unfold tensor0SFamilyContinuousOnSet at hA hB ⊢
  rw [continuous_iff_continuousAt] at hA hB ⊢
  intro q
  have hAq := hA q
  have hBq := hB q
  rw [FiberBundle.continuousAt_totalSpace] at hAq hBq ⊢
  refine ⟨hAq.1, ?_⟩
  set e := trivializationAt (Tensor0SModel s Real E)
    (fun x => Tensor0SSpace s I x) q.2 with he
  have hbase : ∀ᶠ x in nhds q, x.2 ∈ e.baseSet :=
    continuousAt_snd (e.open_baseSet.mem_nhds (by
      rw [he]
      exact mem_baseSet_trivializationAt _ _ q.2))
  refine (hAq.2.add hBq.2).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with x hx
  exact (e.linear Real hx).map_add (A x.1.1 x.2) (B x.1.1 x.2)

theorem smul
    {s : Nat} {K : Set Real}
    {f : Real -> M -> Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hf : Continuous (fun q : {t : Real // t ∈ K} × M => f q.1.1 q.2))
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) s K
      (fun t x => f t x • A t x) := by
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) s
  unfold tensor0SFamilyContinuousOnSet at hA ⊢
  rw [continuous_iff_continuousAt] at hA ⊢
  intro q
  have hAq := hA q
  have hfq : ContinuousAt (fun q : {t : Real // t ∈ K} × M => f q.1.1 q.2) q :=
    hf.continuousAt
  rw [FiberBundle.continuousAt_totalSpace] at hAq ⊢
  refine ⟨hAq.1, ?_⟩
  set e := trivializationAt (Tensor0SModel s Real E)
    (fun x => Tensor0SSpace s I x) q.2 with he
  have hbase : ∀ᶠ x in nhds q, x.2 ∈ e.baseSet :=
    continuousAt_snd (e.open_baseSet.mem_nhds (by
      rw [he]
      exact mem_baseSet_trivializationAt _ _ q.2))
  refine (hfq.smul hAq.2).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with x hx
  exact (e.linear Real hx).map_smul (f x.1.1 x.2) (A x.1.1 x.2)

theorem tangentBundle
    {s : Nat} {K : Set Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A) :
    Continuous (fun q : {t : Real // t ∈ K} × TangentBundle I M =>
      TotalSpace.mk' (Tensor0SModel s Real E)
        (E := fun x : M => Tensor0SSpace s I x) q.2.proj
        (A q.1.1 q.2.proj)) := by
  unfold tensor0SFamilyContinuousOnSet at hA
  let pull : {t : Real // t ∈ K} × TangentBundle I M -> {t : Real // t ∈ K} × M :=
    fun q => (q.1, q.2.proj)
  have hpull : Continuous pull := by
    dsimp [pull]
    exact continuous_fst.prodMk
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd)
  exact hA.comp hpull

theorem eval_continuous
    {s : Nat} {K : Set Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A)
    {P : Type*} [TopologicalSpace P]
    {τ : P -> Real} {b : P -> M}
    (hτ : Continuous τ) (hτK : ∀ p : P, τ p ∈ K)
    (hb : Continuous b)
    {v : Fin s -> (p : P) -> TangentSpace I (b p)}
    (hv : ∀ i : Fin s, Continuous (fun p : P =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b p) (v i p))) :
    Continuous (fun p : P => A (τ p) (b p) (fun i : Fin s => v i p)) := by
  let T : (p : P) -> Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) s (b p) :=
    fun p => A (τ p) (b p)
  have hT : Continuous (fun p : P =>
      TotalSpace.mk' (Tensor0SModel s Real E)
        (E := fun x : M => Tensor0SSpace s I x) (b p) (T p)) := by
    unfold tensor0SFamilyContinuousOnSet at hA
    let pull : P -> {t : Real // t ∈ K} × M :=
      fun p => (⟨τ p, hτK p⟩, b p)
    have hpull : Continuous pull := by
      dsimp [pull]
      exact ((hτ.subtype_mk _).prodMk hb)
    let h : Continuous (fun p : P =>
        TotalSpace.mk' (Tensor0SModel s Real E)
          (E := fun x : M => Tensor0SSpace s I x) (b p) (T p)) := hA.comp hpull
    exact h
  have hEval := TensorMultilinear.continuous_section_apply_base
    (𝕜 := Real) (I := I) (M := M) (P := P) (n := s)
    b hb T hT v hv
  let h : Continuous (fun p : P => A (τ p) (b p) (fun i : Fin s => v i p)) := hEval
  exact h

end tensor0SFamilyContinuousOnSet

theorem tensor0SFamily_quadCont
    {K : Set Real}
    {A : (t : Real) -> (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K A) :
    Continuous (fun q : {t : Real // t ∈ K} × TangentBundle I M =>
      quad02 (I := I) (M := M) (A q.1.1 q.2.proj) q.2.2) := by
  let P := {t : Real // t ∈ K} × TangentBundle I M
  let b : P -> M := fun q => q.2.proj
  let T : (q : P) -> Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (b q) :=
    fun q => A q.1.1 (b q)
  let v : Fin 2 -> (q : P) -> TangentSpace I (b q) :=
    fun _ q => q.2.2
  have hb : Continuous b := by
    dsimp [b]
    exact (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd
  have hT : Continuous (fun q : P =>
      TotalSpace.mk' (Tensor0SModel 2 Real E)
        (E := fun x : M => Tensor0SSpace 2 I x) (b q) (T q)) := by
    simpa [P, b, T] using
      tensor0SFamilyContinuousOnSet.tangentBundle (I := I) (M := M) hA
  have hv : ∀ i : Fin 2, Continuous (fun q : P =>
      TotalSpace.mk' E (E := fun x : M => TangentSpace I x) (b q) (v i q)) := by
    intro i
    simpa [P, b, v] using (continuous_snd :
      Continuous (fun q : P => (q.2 : TangentBundle I M)))
  have hEval := TensorMultilinear.continuous_section_apply_base
    (𝕜 := Real) (I := I) (M := M) (P := P) (n := 2)
    b hb T hT v hv
  let h : Continuous (fun q : {t : Real // t ∈ K} × TangentBundle I M =>
      quad02 (I := I) (M := M) (A q.1.1 q.2.proj) q.2.2) := hEval
  exact h

structure MetricFamilySmoothOn
    (D : RealTimeInterval)
    (g_fam : ℝ → SmoothRiemannianMetric I M) : Prop where
  coeff :
    forall (x : M) (X Y : TangentSpace I x),
    ContDiffOn Real ∞ (fun t : Real => (g_fam t).inner x X Y) D.regular
  coeff_cont :
    forall (x : M) (X Y : TangentSpace I x),
    ContinuousOn (fun t : Real => (g_fam t).inner x X Y) D.carrier
  metricTensor_cont :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 D.carrier
      (fun t x => metricTensorField (I := I) (g_fam t) x)
  frameCompSmooth :
    forall {Idx : Type} [Fintype Idx]
      (frame : Idx -> (x : M) -> TangentSpace I x) {u : Set M},
      IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u ->
      forall i j : Idx,
        ContMDiffOn (𝓘(Real, Real).prod I) 𝓘(Real, Real) ∞
          (fun p : Real × M =>
            (g_fam p.1).inner p.2 (frame i p.2) (frame j p.2))
          (D.regular ×ˢ u)


theorem metric_smooth_coeff_of_metricFamilySmoothOn
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (x : M) (X Y : TangentSpace I x) :
    ContDiffOn Real ∞ (fun t : Real => (g_fam t).inner x X Y) D.regular :=
  hG.coeff x X Y


theorem metric_coeff_cont_of_metricFamilySmoothOn
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (x : M) (X Y : TangentSpace I x) :
    ContinuousOn (fun t : Real => (g_fam t).inner x X Y) D.carrier :=
  hG.coeff_cont x X Y


theorem metricTensor_cont_of_metricFamilySmoothOn
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 D.carrier
      (fun t x => metricTensorField (I := I) (g_fam t) x) :=
  hG.metricTensor_cont


theorem metricTensor_cont_restrict_of_metricFamilySmoothOn
    {D : RealTimeInterval} {K : Set Real}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (hK : K ⊆ D.carrier) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x => metricTensorField (I := I) (g_fam t) x) :=
  tensor0SFamilyContinuousOnSet.mono (I := I) (M := M)
    hG.metricTensor_cont hK


theorem metricTensor_tangentBundle_cont_of_metricFamilySmoothOn
    {D : RealTimeInterval} {K : Set Real}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (hK : K ⊆ D.carrier) :
    Continuous (fun q : {t : Real // t ∈ K} × TangentBundle I M =>
      TotalSpace.mk' (Tensor0SModel 2 Real E)
        (E := fun x : M => Tensor0SSpace 2 I x) q.2.proj
        (metricTensorField (I := I) (g_fam q.1.1) q.2.proj)) :=
  tensor0SFamilyContinuousOnSet.tangentBundle (I := I) (M := M)
    (metricTensor_cont_restrict_of_metricFamilySmoothOn (I := I) (M := M)
      g_fam hG hK)

theorem metricTimeBundleQuad_cont_of_metricFamilySmoothOn
    {D : RealTimeInterval} {K : Set Real}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (hK : K ⊆ D.carrier) :
    Continuous
      (metricTimeBundleQuad (I := I) (M := M) g_fam K) := by
  have hquad :=
    tensor0SFamily_quadCont (I := I) (M := M)
      (metricTensor_cont_restrict_of_metricFamilySmoothOn (I := I) (M := M)
        g_fam hG hK)
  let h : Continuous
      (metricTimeBundleQuad (I := I) (M := M) g_fam K) := hquad
  exact h


noncomputable def metricCoeff
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (x : M) (X Y : TangentSpace I x) : Real -> Real :=
  fun t => (g_fam t).inner x X Y

omit [FiniteDimensional ℝ E] in
@[simp] theorem metricCoeff_eq
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (x : M) (X Y : TangentSpace I x) (t : Real) :
    metricCoeff g_fam x X Y t = (g_fam t).inner x X Y := by
  rfl

end IntervalSmoothness

end DifferentialGeometry.Geometry.Curvature
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/Basic.lean ======
