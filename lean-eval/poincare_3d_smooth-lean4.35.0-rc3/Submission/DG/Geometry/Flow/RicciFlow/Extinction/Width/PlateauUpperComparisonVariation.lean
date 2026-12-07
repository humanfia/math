-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskAreaMetricVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/DiskAreaMetricFirstVariation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonAttainment.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonIntegrability.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.MinimalSurface.Variation.DiskFirstVariation
import Submission.DG.Geometry.Metric.Family.Pullback
import Submission.DG.Topology.StandardModel
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.DiffeomorphismTransport
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonReduction
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskAreaMetricVariation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [hBoundary : I.Boundaryless]

omit [T2Space Q] hBoundary in
theorem riemannianAreaDensity_pullbackMetricCross
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (U : ℂ → A) (z : ℂ) :
    riemannianAreaDensity (Diffeomorph.pullbackMetricCross g Ψ) U z =
      riemannianAreaDensity g (fun w => Ψ (U w)) z := by
  by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  · have hd : mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z =
        (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
      mfderiv_comp z (Ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
    have hv (c : ℂ) : (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) c) =
        (mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z) c := by
      rw [hd]
      rfl
    simp only [riemannianAreaDensity, tangentTwoJacobian,
      Diffeomorph.pullbackMetricCross_inner, hv]
  · have hU' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z := by
      intro h
      refine hU ?_
      have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Ψ.symm (Ψ (U w))) z :=
        (Ψ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp z h
      have heq : (fun w => Ψ.symm (Ψ (U w))) = U :=
        funext fun w => Ψ.symm_apply_apply (U w)
      rwa [heq] at hcomp
    rw [riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU,
      riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU']

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] hBoundary in
private theorem diskMapPartial_comp_diffeomorphCross
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A]
    (φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (U : ℂ → Q) (z v : ℂ)
    (hU : MDifferentiableAt 𝓘(ℝ, ℂ) I U z) :
    diskMapPartial (E := E) (M := A) (fun w => φ (U w)) z v =
      mfderiv I 𝓘(ℝ, E) (φ : Q → A) (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) := by
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => φ (U w)) z v =
    (mfderiv I 𝓘(ℝ, E) (φ : Q → A) (U z)) ((mfderiv 𝓘(ℝ, ℂ) I U z) v)
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, E) (φ (U z)) => L v)
    (mfderiv_comp z (φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU)

omit [T2Space Q] hBoundary in
private theorem inner_pullbackMetricCross_comp_diffeomorphCross
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : SmoothRiemannianMetric I Q) (x : Q)
    (a b : TangentSpace 𝓘(ℝ, E) (φ x)) :
    (Diffeomorph.pullbackMetricCross g φ.symm).inner (φ x) a b =
      g.inner x (mfderiv 𝓘(ℝ, E) I (φ.symm : A → Q) (φ x) a)
        (mfderiv 𝓘(ℝ, E) I (φ.symm : A → Q) (φ x) b) := by
  rw [Diffeomorph.pullbackMetricCross_inner, φ.symm_apply_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] hBoundary in
private theorem mfderiv_symm_apply_mfderiv_apply
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A]
    (φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (p : Q) (X : TangentSpace I p) :
    mfderiv 𝓘(ℝ, E) I (φ.symm : A → Q) (φ p) (mfderiv I 𝓘(ℝ, E) (φ : Q → A) p X) = X := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, E) (φ : Q → A) p :=
    φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) I (φ.symm : A → Q) (φ p) :=
    φ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hid : (fun y => φ.symm (φ y)) = id := funext fun y => φ.symm_apply_apply y
  have hcomp := mfderiv_comp (I := I) (I' := 𝓘(ℝ, E)) (I'' := I)
    (f := (φ : Q → A)) (g := (φ.symm : A → Q)) p h2 h1
  simp only [Function.comp_def] at hcomp
  rw [hid, mfderiv_id] at hcomp
  exact (congrArg (fun (L : TangentSpace I p →L[ℝ] TangentSpace I p) => L X) hcomp).symm

variable {D : RealTimeInterval} {t₀ : ℝ}

omit [T2Space Q] hBoundary in
theorem hasDerivAt_integral_riemannianAreaDensity_metricFamily
    (c : Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {g : ℝ → SmoothRiemannianMetric I Q} {hG : MetricFamilySmoothOn D g}
    (ht₀ : D.regular ∈ 𝓝 t₀)
    {U : ℂ → Q} {s : Set ℂ} (hs : IsOpen s) (hU : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U s)
    (hDs : Metric.closedBall (0 : ℂ) 1 ⊆ s) :
    let K : ℂ → ℝ := fun z =>
      ((deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))) t₀) +
        (deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) t₀)) / 2
    (∀ z ∈ Metric.closedBall (0 : ℂ) 1,
        (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 ∧
        (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
          (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
            (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) →
    IntegrableOn K (Metric.closedBall (0 : ℂ) 1) ∧
      HasDerivAt (fun t : ℝ => ∫ z in Metric.closedBall (0 : ℂ) 1,
          riemannianAreaDensity (g t) U z)
        (∫ z in Metric.closedBall (0 : ℂ) 1, K z) t₀ := by
  intro K hconf
  let φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    fun t => Diffeomorph.pullbackMetricCross (g t) φ.symm
  let U' : ℂ → c.Q := fun z => φ (U z)
  have hg' : MetricFamilySmoothOn D g' :=
    MetricFamilySmoothOn.of_pullback hG g' (fun x => φ.symm x) φ.symm.contMDiff
      (fun t x v w => Diffeomorph.pullbackMetricCross_inner (g t) φ.symm x v w)
  have hU'sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U' s :=
    φ.contMDiff.comp_contMDiffOn hU
  let u' : C(Metric.closedBall (0 : ℂ) 1, c.Q) :=
    ⟨fun z => U' (z : ℂ), (hU'sm.mono hDs).continuousOn.domRestrict⟩
  have hExt : SmoothDiskExtension (u := u') U' := ⟨fun _ => rfl, s, hs, hDs, hU'sm⟩
  have hconf' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (g' t₀) U' z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hconf z hz
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℂ) I U z :=
      ((hU z (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).mdifferentiableAt (by simp)
    have hpair (v w : ℂ) : (g' t₀).inner (U' z) (diskMapPartial U' z v) (diskMapPartial U' z w) =
        (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) (mfderiv 𝓘(ℝ, ℂ) I U z w) := by
      have hv : diskMapPartial U' z v =
          mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) :=
        diskMapPartial_comp_diffeomorphCross φ U z v hdiff
      have hw : diskMapPartial U' z w =
          mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) (U z) (mfderiv 𝓘(ℝ, ℂ) I U z w) :=
        diskMapPartial_comp_diffeomorphCross φ U z w hdiff
      rw [hv, hw, inner_pullbackMetricCross_comp_diffeomorphCross φ (g t₀) (U z)]
      rw [mfderiv_symm_apply_mfderiv_apply φ (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v),
        mfderiv_symm_apply_mfderiv_apply φ (U z) (mfderiv 𝓘(ℝ, ℂ) I U z w)]
    have h1' := hpair 1 Complex.I
    have h2' := hpair 1 1
    have h3' := hpair Complex.I Complex.I
    rw [diskMapPartial, diskMapPartial] at h1'
    exact ⟨h1'.trans h1, (h2'.trans h2).trans h3'.symm⟩
  obtain ⟨hint', hderiv'⟩ :=
    SmoothDiskExtension.hasDerivAt_area_metric (u := u') (U := U') hExt hg' ht₀ hconf'
  have hpoint : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      diskMapMetricVariationDensity g' t₀ U' z = K z := by
    intro z hz
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℂ) I U z :=
      ((hU z (hDs hz)).contMDiffAt (hs.mem_nhds (hDs hz))).mdifferentiableAt (by simp)
    have hpair (r : ℝ) (v w : ℂ) : (g' r).inner (U' z) (diskMapPartial U' z v)
        (diskMapPartial U' z w) =
        (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) (mfderiv 𝓘(ℝ, ℂ) I U z w) := by
      have hv : diskMapPartial U' z v =
          mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v) :=
        diskMapPartial_comp_diffeomorphCross φ U z v hdiff
      have hw : diskMapPartial U' z w =
          mfderiv I 𝓘(ℝ, E) (φ : Q → c.Q) (U z) (mfderiv 𝓘(ℝ, ℂ) I U z w) :=
        diskMapPartial_comp_diffeomorphCross φ U z w hdiff
      rw [hv, hw, inner_pullbackMetricCross_comp_diffeomorphCross φ (g r) (U z)]
      rw [mfderiv_symm_apply_mfderiv_apply φ (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v),
        mfderiv_symm_apply_mfderiv_apply φ (U z) (mfderiv 𝓘(ℝ, ℂ) I U z w)]
    have h1 : (fun r : ℝ => (g' r).inner (U' z) (diskMapPartial U' z 1) (diskMapPartial U' z 1)) =
        (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))) := funext fun r => hpair r 1 1
    have h2 : (fun r : ℝ => (g' r).inner (U' z) (diskMapPartial U' z Complex.I)
        (diskMapPartial U' z Complex.I)) =
        (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) := funext fun r => hpair r Complex.I Complex.I
    rw [diskMapMetricVariationDensity, h1, h2]
  have hInt : IntegrableOn K (Metric.closedBall (0 : ℂ) 1) := by
    refine hint'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hpoint z hz
  refine ⟨hInt, ?_⟩
  have hfun : (fun t : ℝ => ∫ z in Metric.closedBall (0 : ℂ) 1,
      riemannianAreaDensity (g t) U z) =
      (fun t : ℝ => riemannianDiskArea (g' t) u') := by
    funext t
    rw [riemannianDiskArea_eq_of_extension (g' t) u' U' hExt.1, riemannianArea]
    refine setIntegral_congr_fun measurableSet_closedBall fun z _ => ?_
    rw [riemannianAreaDensity_pullbackMetricCross (g t) φ.symm U' z]
    congr 1
    funext w
    simp only [U']
    exact (φ.symm_apply_apply (U w)).symm
  have hIntEq : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity g' t₀ U' z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1, K z := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact hpoint z hz
  rw [hIntEq, ← hfun] at hderiv'
  exact hderiv'


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Variation/DiskAreaMetricVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/DiskAreaMetricFirstVariation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [hBoundary : I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] hBoundary in
private theorem SmoothDisk.differential_eq_mfderiv_extension
    (u : SmoothDisk (I := I) (Q := Q)) {U : ℂ → Q} {N : Set ℂ}
    (hN : IsOpen N) (hDN : Metric.closedBall (0 : ℂ) 1 ⊆ N)
    (hUN : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U N) (heq : ∀ z : Disk, U z = u.map z)
    (z : Disk) (v : ℂ) :
    (u.differential z v : E) = (mfderiv 𝓘(ℝ, ℂ) I U (z : ℂ) v : E) := by
  have hcongr : EqOn (diskExtension (⇑u.map)) U (Metric.closedBall (0 : ℂ) 1) := by
    intro y hy
    rw [diskExtension_coe u.map ⟨y, hy⟩]
    exact (heq ⟨y, hy⟩).symm
  have h1 : mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension (⇑u.map))
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) =
      mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) (z : ℂ) :=
    mfderivWithin_congr_of_mem hcongr z.property
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) I U (z : ℂ) :=
    (hUN.contMDiffAt (hN.mem_nhds (hDN z.property))).mdifferentiableAt (by simp)
  have h2 : mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) (z : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) I U (z : ℂ) :=
    hmd.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
      (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
  change mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension (⇑u.map))
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v = mfderiv 𝓘(ℝ, ℂ) I U (z : ℂ) v
  exact congrArg (fun (L : ℂ →L[ℝ] E) => L v) (h1.trans h2)

omit [FiniteDimensional ℝ E] [T2Space Q] hBoundary in
private theorem diskArea_eq_integral_riemannianAreaDensity_extension
    (g : SmoothRiemannianMetric I Q) (u : Disk → Q) :
    diskArea g u = ∫ z in Metric.closedBall (0 : ℂ) 1,
      DifferentialGeometry.Geometry.riemannianAreaDensity g (diskExtension u) z := by
  simp only [diskArea, diskJacobian]
  refine integral_congr_ae ?_
  filter_upwards [DifferentialGeometry.Geometry.ae_disk_interior] with z hz
  exact parametricJacobian_eq_riemannianAreaDensity_of_mem_nhds g (diskExtension u)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)

theorem SmoothDisk.hasDerivAt_diskArea_metricFamily
    [CompactSpace Q]
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    (u : SmoothDisk (I := I) (Q := Q)) (g : ℝ → SmoothRiemannianMetric I Q)
    (J : Set ℝ) {D : RealTimeInterval} {t₀ : ℝ}
    {hG : MetricFamilySmoothOn D g} (ht₀ : D.regular ∈ 𝓝 t₀)
    (hJ : J ∈ 𝓝 t₀) (hconf : u.IsConformal (g t₀)) :
    IntegrableOn (diskExtension (u.metricVariationDensity g J t₀)) (Metric.closedBall (0 : ℂ) 1) ∧
      HasDerivAt (fun t : ℝ => diskArea (g t) u.map)
        ((1 / 2) * ∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity g J t₀) z) t₀ := by
  obtain ⟨U, heq, N, hN, hDN, hUN⟩ :=
    SmoothDisk.exists_smoothExtension (I := I) (Q := Q) (hne := ⟨u.map diskCenter⟩) u
  let K : ℂ → ℝ := fun z =>
    ((deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))) t₀) +
      (deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) t₀)) / 2
  have hconfU : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 ∧
        (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
          (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
            (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) := by
    intro z hz
    have hd (v : ℂ) : u.differential ⟨z, hz⟩ v = mfderiv 𝓘(ℝ, ℂ) I U z v :=
      SmoothDisk.differential_eq_mfderiv_extension u hN hDN hUN heq ⟨z, hz⟩ v
    obtain ⟨h1, h2⟩ := hconf ⟨z, hz⟩
    have key (v w : ℂ) : (g t₀).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v)
        (mfderiv 𝓘(ℝ, ℂ) I U z w) =
        (g t₀).inner (u.map ⟨z, hz⟩) (u.differential ⟨z, hz⟩ v)
          (u.differential ⟨z, hz⟩ w) := by
      rw [heq ⟨z, hz⟩]
      exact congrArg₂ (fun p q => (g t₀).inner (u.map ⟨z, hz⟩) p q) (hd v).symm (hd w).symm
    exact ⟨(key 1 Complex.I).trans h1, (key 1 1).trans (h2.trans (key Complex.I Complex.I).symm)⟩
  obtain ⟨hKint, hKderiv⟩ :=
    DifferentialGeometry.Geometry.hasDerivAt_integral_riemannianAreaDensity_metricFamily
      (I := I) (Q := Q) (D := D) (t₀ := t₀) (g := g) (hG := hG) c ht₀ hN hUN hDN hconfU
  have hKint' : IntegrableOn K (Metric.closedBall (0 : ℂ) 1) := by
    simpa only [K] using hKint
  have hKderiv' : HasDerivAt (fun t : ℝ => ∫ z in Metric.closedBall (0 : ℂ) 1,
      DifferentialGeometry.Geometry.riemannianAreaDensity (g t) U z)
      (∫ z in Metric.closedBall (0 : ℂ) 1, K z) t₀ := by
    simpa only [K] using hKderiv
  have hdens : ∀ᵐ z ∂volume.restrict (Metric.closedBall (0 : ℂ) 1),
      diskExtension (u.metricVariationDensity g J t₀) z = 2 * K z := by
    filter_upwards [DifferentialGeometry.Geometry.ae_disk_interior] with z hz
    have hzcb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
    have hzdiff (v : ℂ) : u.differential ⟨z, hzcb⟩ v = mfderiv 𝓘(ℝ, ℂ) I U z v :=
      SmoothDisk.differential_eq_mfderiv_extension u hN hDN hUN heq ⟨z, hzcb⟩ v
    have hpt : U z = u.map ⟨z, hzcb⟩ := heq ⟨z, hzcb⟩
    have hD (v : ℂ) : deriv (fun r : ℝ => (g r).inner (u.map ⟨z, hzcb⟩)
          (u.differential ⟨z, hzcb⟩ v) (u.differential ⟨z, hzcb⟩ v)) t₀ =
        deriv (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z v)
          (mfderiv 𝓘(ℝ, ℂ) I U z v)) t₀ := by
      refine congrArg (fun f : ℝ → ℝ => deriv f t₀) (funext fun r => ?_)
      rw [hzdiff v, ← hpt]
    rw [show diskExtension (u.metricVariationDensity g J t₀) z =
        u.metricVariationDensity g J t₀ ⟨z, hzcb⟩ from dite_eq_left hzcb,
      SmoothDisk.metricVariationDensity]
    split_ifs with hpos
    · rw [derivWithin_of_mem_nhds hJ, derivWithin_of_mem_nhds hJ, hD 1, hD Complex.I]
      simp only [K]
      ring
    · have hzero1 : u.differential ⟨z, hzcb⟩ 1 = 0 := by
        by_contra hne
        exact absurd ((g t₀).pos (u.map ⟨z, hzcb⟩) (u.differential ⟨z, hzcb⟩ 1) hne)
          (not_lt.mpr (not_lt.mp hpos))
      have hzeroI : u.differential ⟨z, hzcb⟩ Complex.I = 0 := by
        by_contra hne
        have hp := (g t₀).pos (u.map ⟨z, hzcb⟩) (u.differential ⟨z, hzcb⟩ Complex.I) hne
        rw [← (hconf ⟨z, hzcb⟩).2] at hp
        exact absurd hp (not_lt.mpr (not_lt.mp hpos))
      have hz1 : mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ) = 0 := by rw [← hzdiff 1]; exact hzero1
      have hzI : mfderiv 𝓘(ℝ, ℂ) I U z Complex.I = 0 := by
        rw [← hzdiff Complex.I]; exact hzeroI
      have hf1 : (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))) = fun _ : ℝ => 0 := by
        funext r
        rw [hz1]
        simp
      have hfI : (fun r : ℝ => (g r).inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)) = fun _ : ℝ => 0 := by
        funext r
        rw [hzI]
        simp
      simp only [K]
      rw [hf1, hfI]
      simp
  have hdensEq : (fun z : ℂ => diskExtension (u.metricVariationDensity g J t₀) z) =ᵐ[
      volume.restrict (Metric.closedBall (0 : ℂ) 1)] fun z => 2 * K z := hdens
  have hInt : IntegrableOn (diskExtension (u.metricVariationDensity g J t₀))
      (Metric.closedBall (0 : ℂ) 1) :=
    (hKint'.const_mul 2).congr hdensEq.symm
  have hArea : ∀ t : ℝ, diskArea (g t) u.map = ∫ z in Metric.closedBall (0 : ℂ) 1,
      DifferentialGeometry.Geometry.riemannianAreaDensity (g t) U z := by
    intro t
    rw [diskArea_eq_integral_riemannianAreaDensity_extension (g t) u.map]
    refine integral_congr_ae ?_
    filter_upwards [DifferentialGeometry.Geometry.ae_disk_interior] with z hz
    refine DifferentialGeometry.Geometry.riemannianAreaDensity_congr (g t) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    rw [diskExtension_coe u.map ⟨w, Metric.ball_subset_closedBall hw⟩]
    exact (heq ⟨w, Metric.ball_subset_closedBall hw⟩).symm
  have hIntEq : (∫ z in Metric.closedBall (0 : ℂ) 1,
      diskExtension (u.metricVariationDensity g J t₀) z) = 2 * ∫ z in Metric.closedBall (0 : ℂ) 1, K z := by
    rw [integral_congr_ae hdensEq, integral_const_mul]
  have hV : (∫ z in Metric.closedBall (0 : ℂ) 1, K z) =
      (1 / 2) * ∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity g J t₀) z := by
    rw [hIntEq]
    ring
  refine ⟨hInt, ?_⟩
  rw [show (fun t : ℝ => diskArea (g t) u.map) = fun t : ℝ =>
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        DifferentialGeometry.Geometry.riemannianAreaDensity (g t) U z from funext hArea, ← hV]
  exact hKderiv'

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [T2Space Q] [I.Boundaryless]

theorem SmoothDisk.hasDerivAt_diskArea_metricFamily_of_uniqueDiffWithinAt
    [CompactSpace Q]
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    (u : SmoothDisk (I := I) (Q := Q)) (g : ℝ → SmoothRiemannianMetric I Q)
    (J : Set ℝ) {D : RealTimeInterval} {t₀ : ℝ}
    {hG : MetricFamilySmoothOn D g} (ht₀ : D.regular ∈ 𝓝 t₀)
    (hJ : UniqueDiffWithinAt ℝ J t₀) (hconf : u.IsConformal (g t₀)) :
    IntegrableOn (diskExtension (u.metricVariationDensity g J t₀)) (Metric.closedBall (0 : ℂ) 1) ∧
      HasDerivAt (fun t : ℝ => diskArea (g t) u.map)
        ((1 / 2) * ∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity g J t₀) z) t₀ := by
  have he : u.metricVariationDensity g J t₀ = u.metricVariationDensity g univ t₀ := by
    funext z
    have hdiff (v : ℂ) : DifferentiableAt ℝ (fun t =>
        (g t).inner (u.map z) (u.differential z v) (u.differential z v)) t₀ :=
      ((hG.coeff (u.map z) (u.differential z v) (u.differential z v)).contDiffAt ht₀).differentiableAt (by simp)
    simp only [SmoothDisk.metricVariationDensity]
    split_ifs
    · rw [(hdiff 1).hasDerivAt.hasDerivWithinAt.derivWithin hJ,
        (hdiff Complex.I).hasDerivAt.hasDerivWithinAt.derivWithin hJ,
        derivWithin_univ, derivWithin_univ]
    · rfl
  rw [he]
  exact SmoothDisk.hasDerivAt_diskArea_metricFamily (hG := hG) c u g univ ht₀ univ_mem hconf

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/DiskAreaMetricFirstVariation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonAttainment.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

section SmoothDiskTrace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]

omit [IsManifold 𝓘(ℝ, F) ∞ N] in
theorem contMDiff_of_exists_smoothDisk_trace
    (u : SmoothDisk (I := 𝓘(ℝ, F)) (Q := N)) (γ : ContinuousFreeLoop N)
    (htrace : ∀ θ, u.map (diskBoundary θ) = γ θ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (fun t : ℝ => γ (t : Surgery.Topology.Circle)) := by
  have h := (SmoothDisk.diskSmoothUpToBoundary u).trace
  exact h.congr (fun t => (htrace (t : Surgery.Topology.Circle)).symm)

end SmoothDiskTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_le_of_minimizingSmoothDisk_of_density
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (u : SmoothDisk (I := I) (Q := Q))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g v.map)
    (hdensity : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map))) :
    ∀ v : DiskCompetitor g γ.toContinuousLoop, diskArea g u.map ≤ diskArea g v.1.map := by
  intro v
  obtain ⟨w, htracew, hlim⟩ := hdensity v
  exact ge_of_tendsto' hlim (fun j => hmin (w j) (htracew j))

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      diskArea g u.map ≤ diskArea g v.1.map) :
    diskArea g u.map = leastArea g γ.toContinuousLoop hctr (γ.isLipschitz g) := by
  apply le_antisymm
  · apply le_csInf (competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
    rintro _ ⟨v, rfl⟩
    exact hmin v
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ theta, ulip.map (diskBoundary theta) = γ (σ.map theta) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
    have hle := leastArea_le_competitor g γ.toContinuousLoop hctr (γ.isLipschitz g) v
    simpa only [hv, hulip] using hle

omit hSigma in
theorem exists_diskCompetitor_diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      diskArea g u.map ≤ diskArea g v.1.map) :
    ∃ w : DiskCompetitor g γ.toContinuousLoop,
      diskArea g w.1.map = leastArea g γ.toContinuousLoop hctr (γ.isLipschitz g) := by
  have hA := diskArea_eq_leastArea_of_minimizingDiskCompetitor g γ hγ hctr u σ htrace hmin
  obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
  have htracelip : ∀ theta, ulip.map (diskBoundary theta) = γ (σ.map theta) := by
    simpa only [hulip] using htrace
  obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
  exact ⟨v, by rw [hv, hulip]; exact hA⟩

omit hSigma in
theorem diskArea_eq_leastArea_of_minimizingSmoothDisk_of_density
    (g : SmoothRiemannianMetric I Q) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = γ (σ.map theta))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = γ theta) →
        diskArea g u.map ≤ diskArea g v.map)
    (hdensity : ∀ v : DiskCompetitor g γ.toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = γ theta) ∧
          Tendsto (fun j => diskArea g (w j).map) atTop (𝓝 (diskArea g v.1.map))) :
    diskArea g u.map = leastArea g γ.toContinuousLoop hctr (γ.isLipschitz g) :=
  diskArea_eq_leastArea_of_minimizingDiskCompetitor g γ hγ hctr u σ htrace
    (diskArea_le_of_minimizingSmoothDisk_of_density g γ u hmin hdensity)

omit [FiniteDimensional ℝ E] hT2 hCompact hBoundary hSigma in
theorem diskArea_const_le_diskCompetitor (g : SmoothRiemannianMetric I Q) (q : Q)
    (v : DiskCompetitor g (constantLoops q)) :
    diskArea g (⇑(SmoothDisk.const (I := I) (Q := Q) q).map) ≤ diskArea g v.1.map := by
  rw [show (⇑(SmoothDisk.const (I := I) (Q := Q) q).map : Disk → Q) = (fun _ : Disk => q)
    from rfl, diskArea_const]
  exact diskArea_nonneg g v.1.map

variable {D : RealTimeInterval} {a b : ℝ}

omit hSigma in
theorem transportedArea_at_base_eq_loopFamilyLeastArea_of_minimizingDiskCompetitor
    (W : SmoothMetricWindow (I := I) (M := Q) D a b) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hctr : IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) =
      (gamma t₀).toContinuousLoop (sigma.map theta))
    (hmin : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞) (hid : ∀ q, Phi t₀ q = q) :
    loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
      u.transportedArea W.family.metric Phi t₀ := by
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift (gamma t₀).toContinuousLoop) := by
    have h := CurveMap.space_slice_contMDiffOn
      (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t₀ ht₀Icc
    rwa [contMDiffOn_univ] at h
  let γt : RegularLoop I Q :=
    regularLoopSlice (fun v => (gamma v).toContinuousLoop) hgamma t₀ ht₀Icc
  have hatt := diskArea_eq_leastArea_of_minimizingDiskCompetitor
    (g := W.family.metric t₀) (γ := γt) hγtsmooth hctr u sigma htrace hmin
  have htrans : u.transportedArea W.family.metric Phi t₀ =
      diskArea (W.family.metric t₀) u.map := by
    rw [SmoothDisk.transportedArea]
    congr 1
    funext z
    exact hid (u.map z)
  rw [htrans, loopFamilyLeastArea_eq (W.family.metric) (fun v => (gamma v).toContinuousLoop) t₀
    hctr (γt.isLipschitz (W.family.metric t₀))]
  exact hatt.symm

omit hSigma in
theorem rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_and_transportedAreaDeriv
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (hintDensity : IntegrableOn
      (diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀))
      (Metric.closedBall (0 : ℂ) 1))
    (hintFlux : IntervalIntegrable
      (u.boundaryFluxDensity (W.family.metric t₀)
        (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1)
    (hderiv : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
      ((1 / 2 : ℝ) *
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
      (Icc a b) t₀) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  let _ := hemb
  let _ := himm
  let _ := hconformal
  let _ := hharmonic
  let _ := hPhi
  dsimp only
  refine ⟨hintDensity, hintFlux, ?_, ?_, hderiv, ?_⟩
  · intro t ht
    exact loopFamilyLeastArea_transportedArea_le W t₀ gamma hgamma u sigma htrace Phi
      (fun t ht theta => hboundary t ht theta) t ht
  · exact transportedArea_at_base_eq_loopFamilyLeastArea_of_minimizingDiskCompetitor W t₀ ht₀
      gamma hgamma hctr u sigma htrace hmin Phi hid
  · refine slope_le_add_of_derivWithin_of_upper_contact ht₀ hderiv ?_ ?_
    · intro t ht
      exact loopFamilyLeastArea_transportedArea_le W t₀ gamma hgamma u sigma htrace Phi
        (fun t ht theta => hboundary t ht theta) t ht
    · exact transportedArea_at_base_eq_loopFamilyLeastArea_of_minimizingDiskCompetitor W t₀ ht₀
        gamma hgamma hctr u sigma htrace hmin Phi hid

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonAttainment.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonIntegrability.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem derivWithin_Icc_eq_deriv_of_mem_Ico {F : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico a b) (hd : DifferentiableAt ℝ F t₀) :
    derivWithin F (Icc a b) t₀ = deriv F t₀ := by
  have hset : Icc a b = Ici a ∩ Iic b := by
    ext x
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [hset]
  rw [derivWithin_inter (s := Set.Ici a) (t := Set.Iic b) (Iic_mem_nhds ht₀.2)]
  by_cases h : a < t₀
  · exact derivWithin_of_mem_nhds (Ici_mem_nhds h)
  · have hta : t₀ = a := le_antisymm (not_lt.mp h) ht₀.1
    have hd' : DifferentiableAt ℝ F a := hta ▸ hd
    rw [hta]
    exact hd'.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici a)

variable [hT2 : T2Space Q] [hCompact : CompactSpace Q] [hSigma : SigmaCompactSpace Q]
  [hBoundary : I.Boundaryless]

omit hSigma in
theorem SmoothDisk.integrableOn_diskExtension_metricVariationDensity
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {D : RealTimeInterval} {a b t₀ : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (ht₀ : t₀ ∈ Ico a b) (u : SmoothDisk (I := I) (Q := Q))
    (hconf : u.IsConformal (W.family.metric t₀)) :
    IntegrableOn (diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀))
      (Metric.closedBall (0 : ℂ) 1) := by
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1, ht₀.2.le⟩)
  have hInt : IntegrableOn
      (diskExtension (u.metricVariationDensity W.family.metric D.regular t₀))
      (Metric.closedBall (0 : ℂ) 1) :=
    (SmoothDisk.hasDerivAt_diskArea_metricFamily (I := I) (Q := Q) (hG := W.smooth)
      c u W.family.metric D.regular hreg hreg hconf).1
  have hdiff₁ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z (1 : ℂ))
        (u.differential z (1 : ℂ))) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z (1 : ℂ)) (u.differential z (1 : ℂ))).contDiffAt
      hreg).differentiableAt (by simp)
  have hdiff₂ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z Complex.I)
        (u.differential z Complex.I)) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)).contDiffAt
      hreg).differentiableAt (by simp)
  have hdens (z : Disk) : u.metricVariationDensity W.family.metric D.regular t₀ z =
      u.metricVariationDensity W.family.metric (Icc a b) t₀ z := by
    simp only [SmoothDisk.metricVariationDensity]
    split_ifs with hpos
    · rw [derivWithin_of_mem_nhds hreg, derivWithin_of_mem_nhds hreg,
        derivWithin_Icc_eq_deriv_of_mem_Ico ht₀ (hdiff₁ z),
        derivWithin_Icc_eq_deriv_of_mem_Ico ht₀ (hdiff₂ z)]
    · rfl
  refine hInt.congr_fun ?_ measurableSet_closedBall
  intro z hz
  rw [show diskExtension (u.metricVariationDensity W.family.metric D.regular t₀) z =
      u.metricVariationDensity W.family.metric D.regular t₀ ⟨z, hz⟩ from dite_eq_left hz,
    show diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z =
      u.metricVariationDensity W.family.metric (Icc a b) t₀ ⟨z, hz⟩ from dite_eq_left hz]
  exact hdens ⟨z, hz⟩

omit hSigma in
theorem rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_and_boundaryFlux
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta)
    (hintFlux : IntervalIntegrable
      (u.boundaryFluxDensity (W.family.metric t₀)
        (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1)
    (hderiv : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
      ((1 / 2 : ℝ) *
        (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
      (Icc a b) t₀) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon :=
  rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_and_transportedAreaDeriv
    W t₀ ht₀ gamma hgamma hemb himm hctr u sigma htrace hconformal hharmonic hmin Phi hPhi hid
    hboundary (SmoothDisk.integrableOn_diskExtension_metricVariationDensity c W ht₀ u hconformal)
    hintFlux hderiv

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonIntegrability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonVariation.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q] [hSigma : SigmaCompactSpace Q]
  [hBoundary : I.Boundaryless]

variable {g : ℝ → SmoothRiemannianMetric I Q} {D : RealTimeInterval}
  {hG : MetricFamilySmoothOn D g} {t₀ : ℝ}

omit hSigma in
theorem SmoothDisk.hasDerivAt_transportedArea_isotopy_flux
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    (hG : MetricFamilySmoothOn D g)
    (ht₀ : D.regular ∈ 𝓝 t₀)
    (u : SmoothDisk (I := I) (Q := Q))
    (hconf : u.IsConformal (g t₀)) (hharm : u.IsHarmonic (g t₀))
    {T : Set ℝ} (hT : IsOpen T) (hT₀ : t₀ ∈ T)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ T))
    (hid : ∀ q, Phi t₀ q = q) :
    IntegrableOn (diskExtension (u.metricVariationDensity g T t₀))
        (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (g t₀) (u.isotopyVelocity Phi T t₀ hid))
        volume 0 1 ∧
      HasDerivAt (u.transportedArea g Phi)
        ((1 / 2 : ℝ) *
          (∫ z in Metric.closedBall (0 : ℂ) 1,
            diskExtension (u.metricVariationDensity g T t₀) z) -
          u.boundaryFlux (g t₀) (u.isotopyVelocity Phi T t₀ hid)) t₀ := by
  obtain ⟨hintDensity, hderivMetric⟩ :=
    SmoothDisk.hasDerivAt_diskArea_metricFamily (I := I) (Q := Q) (hG := hG) c u g T ht₀
      (hT.mem_nhds hT₀) hconf
  obtain ⟨U, hUeq, N, hN, hDN, hUN⟩ :=
    SmoothDisk.exists_smoothExtension (I := I) (Q := Q) (hne := ⟨u.map diskCenter⟩) u
  let φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    fun t => DifferentialGeometry.Diffeomorph.pullbackMetricCross (g t) φ.symm
  have hg' : MetricFamilySmoothOn D g' :=
    MetricFamilySmoothOn.of_pullback hG g' (fun x => φ.symm x) φ.symm.contMDiff
      (fun t x v w => DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner (g t) φ.symm x v w)
  let U' : ℂ → c.Q := fun z => φ (U z)
  have hU'sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U' N := φ.contMDiff.comp_contMDiffOn hUN
  let u' : C(Metric.closedBall (0 : ℂ) 1, c.Q) :=
    ⟨fun z => U' (z : ℂ), (hU'sm.mono hDN).continuousOn.domRestrict⟩
  have hExt' : Geometry.SmoothDiskExtension (E := E) u' U' := ⟨fun _ => rfl, N, hN, hDN, hU'sm⟩
  have hu'eq : ∀ z : Disk, U' (z : ℂ) = (SmoothDisk.compDiffeomorph φ u).map z := by
    intro z
    simp only [U', SmoothDisk.comp_diffeomorph_map]
    rw [hUeq z]
  have hw : Geometry.SmoothDiskExtension (E := E) (SmoothDisk.compDiffeomorph φ u).map U' :=
    ⟨fun z => (hu'eq z).symm ▸ rfl, N, hN, hDN, hU'sm⟩
  have hwconf : (SmoothDisk.compDiffeomorph φ u).IsConformal (g' t₀) :=
    SmoothDisk.isConformal_comp_diffeomorph φ (g t₀) u hconf
  have hconf' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (g' t₀) U' z :=
    (SmoothDisk.isConformal_iff_diskMapConformalAt (SmoothDisk.compDiffeomorph φ u)
      (g' t₀) hw).mp hwconf
  have hwharm : (SmoothDisk.compDiffeomorph φ u).IsHarmonic (g' t₀) :=
    SmoothDisk.isHarmonic_comp_diffeomorph φ (g t₀) u hharm
  have hharm' : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension (g' t₀) U' z = 0 := by
    intro z hz
    have h1 : (diskMapTension (g' t₀) (diskExtension (SmoothDisk.compDiffeomorph φ u).map) z : E)
        = 0 :=
      SmoothDisk.diskMapTension_eq_zero_of_isHarmonic_interior
        (SmoothDisk.compDiffeomorph φ u) (g' t₀) hwharm hz
    have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
    have hgerm : (diskExtension (SmoothDisk.compDiffeomorph φ u).map) =ᶠ[𝓝 z] U' := by
      filter_upwards [hmem] with w hw'
      rw [diskExtension_coe _ ⟨w, hw'⟩]
      exact (hu'eq ⟨w, hw'⟩).symm
    rw [← diskMapTension_congr_of_eventuallyEq (g' t₀) hgerm]
    exact h1
  let Φ' : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) c.Q c.Q ∞ :=
    fun t => (φ.symm.trans (Phi t)).trans φ
  have hΦ'id : Φ' t₀ = Diffeomorph.refl 𝓘(ℝ, E) c.Q ∞ := by
    ext y
    simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply]
    rw [hid (φ.symm y), φ.apply_symm_apply]
    rfl
  have hΦ'sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × c.Q => Φ' p.1 p.2) (T ×ˢ univ) := by
    intro p hp
    have hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × c.Q => (φ.symm q.2, q.1)) p := by
      rw [contMDiffAt_prod_iff]
      exact ⟨φ.symm.contMDiff.contMDiffAt.comp p contMDiffAt_snd, contMDiffAt_fst⟩
    have hx : (φ.symm p.2, p.1) ∈ (univ : Set Q) ×ˢ T := ⟨trivial, hp.1⟩
    have hbase : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun q : Q × ℝ => Phi q.2 q.1)
        (φ.symm p.2, p.1) :=
      hPhi.contMDiffAt ((isOpen_univ.prod hT).mem_nhds hx)
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun q : ℝ × c.Q => Phi q.1 (φ.symm q.2)) p :=
      hbase.comp p hψ
    exact (φ.contMDiff.contMDiffAt.comp p h1).contMDiffWithinAt
  obtain ⟨hintDens', hintFlux', hderiv'⟩ :=
    SmoothDiskExtension.hasDerivAt_area_isotopy_flux (u := u') (U := U') hExt' hg' ht₀
      hT hT₀ hΦ'sm hΦ'id hconf' hharm'
  let b' : ℝ → ℝ := fun θ =>
    (g' t₀).inner (U' (circleMap 0 1 θ))
      (show TangentSpace 𝓘(ℝ, E) (U' (circleMap 0 1 θ)) from
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ' r (U' (circleMap 0 1 θ))) t₀ 1)
      (diskMapInwardConormal (g' t₀) U' (circleMap 0 1 θ)) *
      Real.sqrt (diskMapConformalCoefficient (g' t₀) U' (circleMap 0 1 θ))
  have hfl : IntervalIntegrable b' volume (-Real.pi) Real.pi := hintFlux'
  have hLHS : (fun t => riemannianDiskArea (g' t)
        ((⟨Φ' t, (Φ' t).contMDiff.continuous⟩ : C(c.Q, c.Q)).comp u')) =
      u.transportedArea g Phi := by
    funext t
    rw [SmoothDisk.transportedArea]
    have h1 : (⇑((⟨Φ' t, (Φ' t).contMDiff.continuous⟩ : C(c.Q, c.Q)).comp u') : Disk → c.Q) =
        fun z : Disk => Φ' t (U' z) := by
      funext z
      rfl
    have h2 : ∀ z : Disk, φ.symm (Φ' t (U' (z : ℂ))) = Phi t (u.map z) := by
      intro z
      have hs : φ.symm (U' (z : ℂ)) = u.map z := by
        change φ.symm (φ (U (z : ℂ))) = u.map z
        rw [φ.symm_apply_apply, hUeq z]
      have hΦ : Φ' t (U' (z : ℂ)) = φ (Phi t (u.map z)) := by
        simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply, hs]
      rw [hΦ, φ.symm_apply_apply]
    rw [h1, ← diskArea_eq_riemannianDiskArea (g' t) (fun z : Disk => Φ' t (U' (z : ℂ))),
      diskArea_pullbackMetricCross (g t) φ.symm (fun z : Disk => Φ' t (U' (z : ℂ)))]
    rw [show (fun z : Disk => φ.symm (Φ' t (U' (z : ℂ)))) =
      (fun z : Disk => Phi t (u.map z)) from funext h2]
  have hfunFix : (fun t => riemannianDiskArea (g' t) (⇑u')) = fun t => diskArea (g t) u.map := by
    funext t
    have h1 : (⇑u' : Disk → c.Q) = fun z : Disk => φ (u.map z) := by
      funext z
      change U' (z : ℂ) = φ (u.map z)
      rw [show U' (z : ℂ) = φ (U (z : ℂ)) from rfl, hUeq z]
    rw [h1, ← diskArea_eq_riemannianDiskArea (g' t) (fun z : Disk => φ (u.map z)),
      diskArea_pullbackMetricCross (g t) φ.symm (fun z : Disk => φ (u.map z))]
    rw [show (fun z : Disk => φ.symm (φ (u.map z))) = (fun z : Disk => u.map z) from by
      funext z
      rw [φ.symm_apply_apply]]
  have hDensInt : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity g' t₀ U' z) =
      (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity g T t₀) z) := by
    have ha : HasDerivAt (fun t => riemannianDiskArea (g' t) (⇑u'))
        (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity g' t₀ U' z) t₀ :=
      (SmoothDiskExtension.hasDerivAt_area_metric (u := u') (U := U') hExt' hg' ht₀ hconf').2
    have hb : HasDerivAt (fun t => riemannianDiskArea (g' t) (⇑u'))
        ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity g T t₀) z)) t₀ := by
      rw [hfunFix]
      exact hderivMetric
    exact ha.unique hb
  have hfluxPt : ∀ x : ℝ, b' (2 * Real.pi * x) * (2 * Real.pi) =
      u.boundaryFluxDensity (g t₀) (u.isotopyVelocity Phi T t₀ hid) x := by
    intro x
    set z : Disk := diskBoundary (x : Surgery.Topology.Circle) with hzdef
    set ζ : ℂ := circleMap 0 1 (2 * Real.pi * x) with hζdef
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [hζdef]
      exact circleMap_mem_closedBall 0 (by norm_num) _
    have hz : (z : ℂ) = ζ := by
      rw [hzdef, hζdef]
      have h := diskBoundary_angle (2 * Real.pi * x)
      rwa [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at h
    have hconfz := hconf' ζ hmem
    have hUi : U' ζ = φ (u.map z) := by
      rw [← hz]
      change φ (U (z : ℂ)) = φ (u.map z)
      exact congrArg φ (hUeq z)
    have hinward : diskMapInwardConormal (g' t₀) U' ζ =
        (mfderiv I 𝓘(ℝ, E) (⇑φ) (u.map z)) (u.inwardConormal (g t₀) z) := by
      rw [← hz]
      exact (SmoothDisk.inwardConormal_eq_diskMapInwardConormal (E := E) (Q := c.Q)
          (SmoothDisk.compDiffeomorph φ u) (g' t₀) hw z).symm.trans
        (SmoothDisk.inwardConormal_comp_diffeomorph (E := E) (A := c.Q) φ (g t₀) u z)
    have hspeed : u.boundarySpeed (g t₀) x =
        Real.sqrt (diskMapConformalCoefficient (g' t₀) U' ζ) * (2 * Real.pi) := by
      rw [← SmoothDisk.boundarySpeed_comp_diffeomorph (E := E) (A := c.Q) φ (g t₀) u x]
      rw [mul_comm]
      exact SmoothDisk.boundarySpeed_eq_diskMapConformalCoefficient (E := E) (Q := c.Q)
        (SmoothDisk.compDiffeomorph φ u) (g' t₀) hw x hconfz
    have hV : (u.isotopyVelocity Phi T t₀ hid) z =
        mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ 1 := by
      change mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) T t₀ 1 = _
      rw [mfderivWithin_of_mem_nhds (hT.mem_nhds hT₀)]
    have hpair : (g' t₀).inner (U' ζ)
          (show TangentSpace 𝓘(ℝ, E) (U' ζ) from
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => Φ' r (U' ζ)) t₀ 1)
          (diskMapInwardConormal (g' t₀) U' ζ) =
        (g t₀).inner (u.map z) ((u.isotopyVelocity Phi T t₀ hid) z)
          (u.inwardConormal (g t₀) z) := by
      change (DifferentialGeometry.Diffeomorph.pullbackMetricCross (g t₀) φ.symm).inner (U' ζ)
          (show TangentSpace 𝓘(ℝ, E) (U' ζ) from
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => Φ' r (U' ζ)) t₀ 1)
          (diskMapInwardConormal (g' t₀) U' ζ) = _
      rw [hUi, hinward]
      have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ := by
        have hbase : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
            (u.map z, t₀) :=
          hPhi.contMDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hT₀⟩)
        exact (hbase.mdifferentiableAt (by simp)).comp t₀
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I) (I'' := 𝓘(ℝ, E)) t₀
        (f := fun r : ℝ => Phi r (u.map z)) (g := (⇑φ : Q → c.Q))
        (φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hdiff
      rw [show (Phi t₀) (u.map z) = u.map z from hid (u.map z)] at hcomp
      have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            ((⇑φ : Q → c.Q) ∘ (fun r : ℝ => Phi r (u.map z))) t₀ 1 =
          mfderiv I 𝓘(ℝ, E) (⇑φ) (u.map z)
            (mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ 1) :=
        congrArg (fun L => L 1) hcomp
      have hfun : (fun r : ℝ => Φ' r (φ (u.map z))) =
          (⇑φ : Q → c.Q) ∘ (fun r : ℝ => Phi r (u.map z)) := by
        funext r
        simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply, φ.symm_apply_apply]
      have hvel : (show TangentSpace 𝓘(ℝ, E) (φ (u.map z)) from
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => Φ' r (φ (u.map z))) t₀ 1) =
          mfderiv I 𝓘(ℝ, E) (⇑φ) (u.map z)
            (mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ 1) := by
        rw [hfun]
        exact hchain
      rw [hvel, DifferentialGeometry.Diffeomorph.inner_pullbackMetricCross_comp (g t₀) φ
        (u.map z) (mfderiv 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ 1)
        (u.inwardConormal (g t₀) z)]
      rw [hV]
    dsimp only [b']
    rw [hpair, SmoothDisk.boundaryFluxDensity, hspeed]
    ring
  have hper : Function.Periodic b' (2 * Real.pi) := by
    intro θ
    simp only [b']
    rw [periodic_circleMap 0 1 θ]
  have hFluxInt : (∫ θ in -Real.pi..Real.pi, b' θ) =
      u.boundaryFlux (g t₀) (u.isotopyVelocity Phi T t₀ hid) := by
    rw [SmoothDisk.boundaryFlux]
    have hshift : (∫ θ in -Real.pi..Real.pi, b' θ) = ∫ θ in (0 : ℝ)..2 * Real.pi, b' θ := by
      have h := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      simpa only [h1, h2] using h
    have hscale : (∫ x in (0 : ℝ)..1, b' (2 * Real.pi * x) * (2 * Real.pi)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, b' θ := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_comp_mul_left (b') (by positivity : (2 * Real.pi) ≠ 0)]
      simp only [mul_zero, mul_one, smul_eq_mul]
      have h2pi : ((2 * Real.pi)⁻¹ *
          ∫ (x : ℝ) in (0 : ℝ)..2 * Real.pi, b' x) * (2 * Real.pi) =
          ∫ (x : ℝ) in (0 : ℝ)..2 * Real.pi, b' x := by
        field_simp
      rw [h2pi]
    rw [hshift, ← hscale]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    exact hfluxPt x
  have hFluxHint : IntervalIntegrable
      (u.boundaryFluxDensity (g t₀) (u.isotopyVelocity Phi T t₀ hid)) volume 0 1 := by
    have hper1 : Function.Periodic (fun x : ℝ => b' (2 * Real.pi * x)) 1 := by
      intro x
      have h := hper (2 * Real.pi * x)
      simpa only [mul_add, mul_one] using h
    have h3 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume
        (-Real.pi / (2 * Real.pi)) (Real.pi / (2 * Real.pi)) :=
      hfl.comp_mul_left (c := 2 * Real.pi)
    have h2 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume (-1 / 2) (1 / 2) := by
      have hp : -Real.pi / (2 * Real.pi) = (-1 / 2 : ℝ) := by
        field_simp
      have hq : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
        field_simp
      rwa [hp, hq] at h3
    have h2' : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume (-1 / 2) (-1 / 2 + 1) := by
      have he : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
      rw [he]
      exact h2
    have h4 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume (0 : ℝ) 1 := by
      have h := (hper1.intervalIntegrable_iff (t₁ := (-1 / 2 : ℝ)) (t₂ := 0)).mp h2'
      simpa using h
    have h6 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x) * (2 * Real.pi)) volume 0 1 :=
      h4.mul_const _
    refine h6.congr (fun x _ => ?_)
    exact hfluxPt x
  rw [hLHS] at hderiv'
  rw [hDensInt, hFluxInt] at hderiv'
  exact ⟨hintDensity, hFluxHint, hderiv'⟩



omit hSigma in
theorem rfs_plateau_upper_comparison_of_minimizingDiskCompetitor
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  have ht₀Ico : t₀ ∈ Ico a b := ⟨ht₀.1.le, ht₀.2⟩
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1.le, ht₀.2.le⟩)
  have hφIoo : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Ioo a b) :=
    hPhi.mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  obtain ⟨hIntIoo, hFluxIoo, hDerivIoo⟩ :=
    SmoothDisk.hasDerivAt_transportedArea_isotopy_flux c W.smooth hreg u hconformal hharmonic
      isOpen_Ioo ht₀ Phi hφIoo hid
  have hvel : u.isotopyVelocity Phi (Icc a b) t₀ hid =
      u.isotopyVelocity Phi (Ioo a b) t₀ hid := by
    funext z
    change mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1 =
      mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Ioo a b) t₀ 1
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds_iff.mpr ⟨ht₀.1, ht₀.2⟩),
      mfderivWithin_of_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)]
  have hdiff₁ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z (1 : ℂ))
        (u.differential z (1 : ℂ))) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z (1 : ℂ)) (u.differential z (1 : ℂ))).contDiffAt
      hreg).differentiableAt (by simp)
  have hdiff₂ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z Complex.I)
        (u.differential z Complex.I)) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)).contDiffAt
      hreg).differentiableAt (by simp)
  have hdensInt : (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity W.family.metric (Ioo a b) t₀) z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z := by
    refine setIntegral_congr_fun measurableSet_closedBall (fun z hz => ?_)
    rw [show diskExtension (u.metricVariationDensity W.family.metric (Ioo a b) t₀) z =
        u.metricVariationDensity W.family.metric (Ioo a b) t₀ ⟨z, hz⟩ from dite_eq_left hz,
      show diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z =
        u.metricVariationDensity W.family.metric (Icc a b) t₀ ⟨z, hz⟩ from dite_eq_left hz]
    simp only [SmoothDisk.metricVariationDensity]
    split_ifs with hpos
    · rw [derivWithin_of_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2),
        derivWithin_of_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2),
        derivWithin_Icc_eq_deriv_of_mem_Ico ht₀Ico (hdiff₁ ⟨z, hz⟩),
        derivWithin_Icc_eq_deriv_of_mem_Ico ht₀Ico (hdiff₂ ⟨z, hz⟩)]
    · rfl
  refine rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_and_transportedAreaDeriv
    W t₀ ht₀Ico gamma hgamma hemb himm hctr u sigma htrace hconformal hharmonic hmin Phi hPhi hid
    hboundary (SmoothDisk.integrableOn_diskExtension_metricVariationDensity c W ht₀Ico u hconformal)
    ?_ ?_
  · rw [hvel]
    exact hFluxIoo
  · have hb : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
        ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity W.family.metric (Ioo a b) t₀) z) -
          u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Ioo a b) t₀ hid))
        (Icc a b) t₀ := hDerivIoo.hasDerivWithinAt
    convert hb using 1
    rw [hdensInt, hvel]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q] [hSigma : SigmaCompactSpace Q]
  [hBoundary : I.Boundaryless]

variable {g : ℝ → SmoothRiemannianMetric I Q} {D : RealTimeInterval}
  {hG : MetricFamilySmoothOn D g} {t₀ : ℝ}

omit hSigma in
theorem SmoothDisk.hasDerivWithinAt_transportedArea_isotopy_flux_on_Icc
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    (hG : MetricFamilySmoothOn D g)
    (u : SmoothDisk (I := I) (Q := Q))
    (hconf : u.IsConformal (g t₀)) (hharm : u.IsHarmonic (g t₀))
    {a b : ℝ} (hT₀ : t₀ ∈ Ico a b) (hreg : Icc a b ⊆ D.regular)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ (Icc a b)))
    (hid : ∀ q, Phi t₀ q = q) :
    IntegrableOn (diskExtension (u.metricVariationDensity g (Icc a b) t₀))
        (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (g t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
        volume 0 1 ∧
      HasDerivWithinAt (u.transportedArea g Phi)
        ((1 / 2 : ℝ) *
          (∫ z in Metric.closedBall (0 : ℂ) 1,
            diskExtension (u.metricVariationDensity g (Icc a b) t₀) z) -
          u.boundaryFlux (g t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid)) (Icc a b) t₀ := by
  have hab : a < b := lt_of_le_of_lt hT₀.1 hT₀.2
  have ht₀ : D.regular ∈ 𝓝 t₀ := D.regular_isOpen.mem_nhds (hreg ⟨hT₀.1, hT₀.2.le⟩)
  obtain ⟨hintDensity, hderivMetric⟩ :=
    SmoothDisk.hasDerivAt_diskArea_metricFamily_of_uniqueDiffWithinAt (I := I) (Q := Q) (hG := hG) c u g (Icc a b) ht₀
      (uniqueDiffOn_Icc hab t₀ ⟨hT₀.1, hT₀.2.le⟩) hconf
  obtain ⟨U, hUeq, N, hN, hDN, hUN⟩ :=
    SmoothDisk.exists_smoothExtension (I := I) (Q := Q) (hne := ⟨u.map diskCenter⟩) u
  let φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    fun t => DifferentialGeometry.Diffeomorph.pullbackMetricCross (g t) φ.symm
  have hg' : MetricFamilySmoothOn D g' :=
    MetricFamilySmoothOn.of_pullback hG g' (fun x => φ.symm x) φ.symm.contMDiff
      (fun t x v w => DifferentialGeometry.Diffeomorph.pullbackMetricCross_inner (g t) φ.symm x v w)
  let U' : ℂ → c.Q := fun z => φ (U z)
  have hU'sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U' N := φ.contMDiff.comp_contMDiffOn hUN
  let u' : C(Metric.closedBall (0 : ℂ) 1, c.Q) :=
    ⟨fun z => U' (z : ℂ), (hU'sm.mono hDN).continuousOn.domRestrict⟩
  have hExt' : Geometry.SmoothDiskExtension (E := E) u' U' := ⟨fun _ => rfl, N, hN, hDN, hU'sm⟩
  have hu'eq : ∀ z : Disk, U' (z : ℂ) = (SmoothDisk.compDiffeomorph φ u).map z := by
    intro z
    simp only [U', SmoothDisk.comp_diffeomorph_map]
    rw [hUeq z]
  have hw : Geometry.SmoothDiskExtension (E := E) (SmoothDisk.compDiffeomorph φ u).map U' :=
    ⟨fun z => (hu'eq z).symm ▸ rfl, N, hN, hDN, hU'sm⟩
  have hwconf : (SmoothDisk.compDiffeomorph φ u).IsConformal (g' t₀) :=
    SmoothDisk.isConformal_comp_diffeomorph φ (g t₀) u hconf
  have hconf' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt (g' t₀) U' z :=
    (SmoothDisk.isConformal_iff_diskMapConformalAt (SmoothDisk.compDiffeomorph φ u)
      (g' t₀) hw).mp hwconf
  have hwharm : (SmoothDisk.compDiffeomorph φ u).IsHarmonic (g' t₀) :=
    SmoothDisk.isHarmonic_comp_diffeomorph φ (g t₀) u hharm
  have hharm' : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension (g' t₀) U' z = 0 := by
    intro z hz
    have h1 : (diskMapTension (g' t₀) (diskExtension (SmoothDisk.compDiffeomorph φ u).map) z : E)
        = 0 :=
      SmoothDisk.diskMapTension_eq_zero_of_isHarmonic_interior
        (SmoothDisk.compDiffeomorph φ u) (g' t₀) hwharm hz
    have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
    have hgerm : (diskExtension (SmoothDisk.compDiffeomorph φ u).map) =ᶠ[𝓝 z] U' := by
      filter_upwards [hmem] with w hw'
      rw [diskExtension_coe _ ⟨w, hw'⟩]
      exact (hu'eq ⟨w, hw'⟩).symm
    rw [← diskMapTension_congr_of_eventuallyEq (g' t₀) hgerm]
    exact h1
  let Φ' : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) c.Q c.Q ∞ :=
    fun t => (φ.symm.trans (Phi t)).trans φ
  have hΦ'id : Φ' t₀ = Diffeomorph.refl 𝓘(ℝ, E) c.Q ∞ := by
    ext y
    simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply]
    rw [hid (φ.symm y), φ.apply_symm_apply]
    rfl
  have hΦ'sm : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × c.Q => Φ' p.1 p.2) ((Icc a b) ×ˢ univ) := by
    intro p hp
    have hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × c.Q => (φ.symm q.2, q.1)) p := by
      rw [contMDiffAt_prod_iff]
      exact ⟨φ.symm.contMDiff.contMDiffAt.comp p contMDiffAt_snd, contMDiffAt_fst⟩
    have hx : (φ.symm p.2, p.1) ∈ (univ : Set Q) ×ˢ (Icc a b) := ⟨trivial, hp.1⟩
    have hbase := hPhi _ hx
    have h1 : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun q : ℝ × c.Q => Phi q.1 (φ.symm q.2)) (Icc a b ×ˢ univ) p :=
      hbase.comp (f := fun q : ℝ × c.Q => (φ.symm q.2, q.1)) p
        (hψ.contMDiffWithinAt (s := Icc a b ×ˢ univ))
        (show MapsTo (fun q : ℝ × c.Q => (φ.symm q.2, q.1))
          (Icc a b ×ˢ univ) (univ ×ˢ Icc a b) from fun q hq => ⟨trivial, hq.1⟩)
    exact φ.contMDiff.contMDiffAt.comp_contMDiffWithinAt p h1
  obtain ⟨hintDens', hintFlux', hderiv'⟩ :=
    SmoothDiskExtension.hasDerivWithinAt_area_isotopy_flux_on_Icc (u := u') (U := U') hExt' hg' hT₀ hreg hΦ'sm hΦ'id hconf' hharm'
  let b' : ℝ → ℝ := fun θ =>
    (g' t₀).inner (U' (circleMap 0 1 θ))
      (show TangentSpace 𝓘(ℝ, E) (U' (circleMap 0 1 θ)) from
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => Φ' r (U' (circleMap 0 1 θ))) (Icc a b) t₀ 1)
      (diskMapInwardConormal (g' t₀) U' (circleMap 0 1 θ)) *
      Real.sqrt (diskMapConformalCoefficient (g' t₀) U' (circleMap 0 1 θ))
  have hfl : IntervalIntegrable b' volume (-Real.pi) Real.pi := hintFlux'
  have hLHS : (fun t => riemannianDiskArea (g' t)
        ((⟨Φ' t, (Φ' t).contMDiff.continuous⟩ : C(c.Q, c.Q)).comp u')) =
      u.transportedArea g Phi := by
    funext t
    rw [SmoothDisk.transportedArea]
    have h1 : (⇑((⟨Φ' t, (Φ' t).contMDiff.continuous⟩ : C(c.Q, c.Q)).comp u') : Disk → c.Q) =
        fun z : Disk => Φ' t (U' z) := by
      funext z
      rfl
    have h2 : ∀ z : Disk, φ.symm (Φ' t (U' (z : ℂ))) = Phi t (u.map z) := by
      intro z
      have hs : φ.symm (U' (z : ℂ)) = u.map z := by
        change φ.symm (φ (U (z : ℂ))) = u.map z
        rw [φ.symm_apply_apply, hUeq z]
      have hΦ : Φ' t (U' (z : ℂ)) = φ (Phi t (u.map z)) := by
        simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply, hs]
      rw [hΦ, φ.symm_apply_apply]
    rw [h1, ← diskArea_eq_riemannianDiskArea (g' t) (fun z : Disk => Φ' t (U' (z : ℂ))),
      diskArea_pullbackMetricCross (g t) φ.symm (fun z : Disk => Φ' t (U' (z : ℂ)))]
    rw [show (fun z : Disk => φ.symm (Φ' t (U' (z : ℂ)))) =
      (fun z : Disk => Phi t (u.map z)) from funext h2]
  have hfunFix : (fun t => riemannianDiskArea (g' t) (⇑u')) = fun t => diskArea (g t) u.map := by
    funext t
    have h1 : (⇑u' : Disk → c.Q) = fun z : Disk => φ (u.map z) := by
      funext z
      change U' (z : ℂ) = φ (u.map z)
      rw [show U' (z : ℂ) = φ (U (z : ℂ)) from rfl, hUeq z]
    rw [h1, ← diskArea_eq_riemannianDiskArea (g' t) (fun z : Disk => φ (u.map z)),
      diskArea_pullbackMetricCross (g t) φ.symm (fun z : Disk => φ (u.map z))]
    rw [show (fun z : Disk => φ.symm (φ (u.map z))) = (fun z : Disk => u.map z) from by
      funext z
      rw [φ.symm_apply_apply]]
  have hDensInt : (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity g' t₀ U' z) =
      (1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity g (Icc a b) t₀) z) := by
    have ha : HasDerivAt (fun t => riemannianDiskArea (g' t) (⇑u'))
        (∫ z in Metric.closedBall (0 : ℂ) 1, diskMapMetricVariationDensity g' t₀ U' z) t₀ :=
      (SmoothDiskExtension.hasDerivAt_area_metric (u := u') (U := U') hExt' hg' ht₀ hconf').2
    have hb : HasDerivAt (fun t => riemannianDiskArea (g' t) (⇑u'))
        ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity g (Icc a b) t₀) z)) t₀ := by
      rw [hfunFix]
      exact hderivMetric
    exact ha.unique hb
  have hfluxPt : ∀ x : ℝ, b' (2 * Real.pi * x) * (2 * Real.pi) =
      u.boundaryFluxDensity (g t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid) x := by
    intro x
    set z : Disk := diskBoundary (x : Surgery.Topology.Circle) with hzdef
    set ζ : ℂ := circleMap 0 1 (2 * Real.pi * x) with hζdef
    have hmem : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [hζdef]
      exact circleMap_mem_closedBall 0 (by norm_num) _
    have hz : (z : ℂ) = ζ := by
      rw [hzdef, hζdef]
      have h := diskBoundary_angle (2 * Real.pi * x)
      rwa [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at h
    have hconfz := hconf' ζ hmem
    have hUi : U' ζ = φ (u.map z) := by
      rw [← hz]
      change φ (U (z : ℂ)) = φ (u.map z)
      exact congrArg φ (hUeq z)
    have hinward : diskMapInwardConormal (g' t₀) U' ζ =
        (mfderiv I 𝓘(ℝ, E) (⇑φ) (u.map z)) (u.inwardConormal (g t₀) z) := by
      rw [← hz]
      exact (SmoothDisk.inwardConormal_eq_diskMapInwardConormal (E := E) (Q := c.Q)
          (SmoothDisk.compDiffeomorph φ u) (g' t₀) hw z).symm.trans
        (SmoothDisk.inwardConormal_comp_diffeomorph (E := E) (A := c.Q) φ (g t₀) u z)
    have hspeed : u.boundarySpeed (g t₀) x =
        Real.sqrt (diskMapConformalCoefficient (g' t₀) U' ζ) * (2 * Real.pi) := by
      rw [← SmoothDisk.boundarySpeed_comp_diffeomorph (E := E) (A := c.Q) φ (g t₀) u x]
      rw [mul_comm]
      exact SmoothDisk.boundarySpeed_eq_diskMapConformalCoefficient (E := E) (Q := c.Q)
        (SmoothDisk.compDiffeomorph φ u) (g' t₀) hw x hconfz
    have hV : (u.isotopyVelocity Phi (Icc a b) t₀ hid) z =
        mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1 := rfl
    have hpair : (g' t₀).inner (U' ζ)
          (show TangentSpace 𝓘(ℝ, E) (U' ζ) from
            mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => Φ' r (U' ζ)) (Icc a b) t₀ 1)
          (diskMapInwardConormal (g' t₀) U' ζ) =
        (g t₀).inner (u.map z) ((u.isotopyVelocity Phi (Icc a b) t₀ hid) z)
          (u.inwardConormal (g t₀) z) := by
      change (DifferentialGeometry.Diffeomorph.pullbackMetricCross (g t₀) φ.symm).inner (U' ζ)
          (show TangentSpace 𝓘(ℝ, E) (U' ζ) from
            mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => Φ' r (U' ζ)) (Icc a b) t₀ 1)
          (diskMapInwardConormal (g' t₀) U' ζ) = _
      rw [hUi, hinward]
      have hdiff : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I
          (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ := by
        have hbase := hPhi (u.map z, t₀) ⟨trivial, hT₀.1, hT₀.2.le⟩
        exact ((hbase.comp t₀
          (contMDiffWithinAt_const.prodMk contMDiffWithinAt_id)
          (fun r hr => ⟨trivial, hr⟩)).mdifferentiableWithinAt (by simp))
      have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := I)
        (I'' := 𝓘(ℝ, E)) t₀
        (f := fun r : ℝ => Phi r (u.map z)) (g := (⇑φ : Q → c.Q))
        (φ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hdiff
        (uniqueDiffOn_Icc hab t₀ ⟨hT₀.1, hT₀.2.le⟩).uniqueMDiffWithinAt
      rw [show (Phi t₀) (u.map z) = u.map z from hid (u.map z)] at hcomp
      have hchain : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            ((⇑φ : Q → c.Q) ∘ (fun r : ℝ => Phi r (u.map z))) (Icc a b) t₀ 1 =
          mfderiv I 𝓘(ℝ, E) (⇑φ) (u.map z)
            (mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1) :=
        congrArg (fun L => L 1) hcomp
      have hfun : (fun r : ℝ => Φ' r (φ (u.map z))) =
          (⇑φ : Q → c.Q) ∘ (fun r : ℝ => Phi r (u.map z)) := by
        funext r
        simp only [Φ', Diffeomorph.coe_trans, Function.comp_apply, φ.symm_apply_apply]
      have hvel : (show TangentSpace 𝓘(ℝ, E) (φ (u.map z)) from
            mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => Φ' r (φ (u.map z))) (Icc a b) t₀ 1) =
          mfderiv I 𝓘(ℝ, E) (⇑φ) (u.map z)
            (mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1) := by
        rw [hfun]
        exact hchain
      rw [hvel, DifferentialGeometry.Diffeomorph.inner_pullbackMetricCross_comp (g t₀) φ
        (u.map z) (mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1)
        (u.inwardConormal (g t₀) z)]
      rw [hV]
    dsimp only [b']
    rw [hpair, SmoothDisk.boundaryFluxDensity, hspeed]
    ring
  have hper : Function.Periodic b' (2 * Real.pi) := by
    intro θ
    simp only [b']
    rw [periodic_circleMap 0 1 θ]
  have hFluxInt : (∫ θ in -Real.pi..Real.pi, b' θ) =
      u.boundaryFlux (g t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid) := by
    rw [SmoothDisk.boundaryFlux]
    have hshift : (∫ θ in -Real.pi..Real.pi, b' θ) = ∫ θ in (0 : ℝ)..2 * Real.pi, b' θ := by
      have h := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      simpa only [h1, h2] using h
    have hscale : (∫ x in (0 : ℝ)..1, b' (2 * Real.pi * x) * (2 * Real.pi)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi, b' θ := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_comp_mul_left (b') (by positivity : (2 * Real.pi) ≠ 0)]
      simp only [mul_zero, mul_one, smul_eq_mul]
      have h2pi : ((2 * Real.pi)⁻¹ *
          ∫ (x : ℝ) in (0 : ℝ)..2 * Real.pi, b' x) * (2 * Real.pi) =
          ∫ (x : ℝ) in (0 : ℝ)..2 * Real.pi, b' x := by
        field_simp
      rw [h2pi]
    rw [hshift, ← hscale]
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    exact hfluxPt x
  have hFluxHint : IntervalIntegrable
      (u.boundaryFluxDensity (g t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1 := by
    have hper1 : Function.Periodic (fun x : ℝ => b' (2 * Real.pi * x)) 1 := by
      intro x
      have h := hper (2 * Real.pi * x)
      simpa only [mul_add, mul_one] using h
    have h3 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume
        (-Real.pi / (2 * Real.pi)) (Real.pi / (2 * Real.pi)) :=
      hfl.comp_mul_left (c := 2 * Real.pi)
    have h2 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume (-1 / 2) (1 / 2) := by
      have hp : -Real.pi / (2 * Real.pi) = (-1 / 2 : ℝ) := by
        field_simp
      have hq : Real.pi / (2 * Real.pi) = (1 / 2 : ℝ) := by
        field_simp
      rwa [hp, hq] at h3
    have h2' : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume (-1 / 2) (-1 / 2 + 1) := by
      have he : (-1 / 2 + 1 : ℝ) = 1 / 2 := by norm_num
      rw [he]
      exact h2
    have h4 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x)) volume (0 : ℝ) 1 := by
      have h := (hper1.intervalIntegrable_iff (t₁ := (-1 / 2 : ℝ)) (t₂ := 0)).mp h2'
      simpa using h
    have h6 : IntervalIntegrable (fun x : ℝ => b' (2 * Real.pi * x) * (2 * Real.pi)) volume 0 1 :=
      h4.mul_const _
    refine h6.congr (fun x _ => ?_)
    exact hfluxPt x
  rw [hLHS] at hderiv'
  rw [hDensInt, hFluxInt] at hderiv'
  exact ⟨hintDensity, hFluxHint, hderiv'⟩



end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonVariation.lean ======
