-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/Area/ManifoldLipschitz.lean, DifferentialGeometry/Geometry/Measure/Area/ManifoldRademacherSource.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Measure.Area.ManifoldEuclidean
import Submission.DG.Geometry.Metric.InfinitesimalDistance
import Submission.DG.Bundle.FiberBundleHausdorff
import Mathlib.Geometry.Manifold.BumpFunction
import Submission.DG.Geometry.Metric.SmoothLipschitz

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/ManifoldLipschitz.lean ======
section












noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] in
theorem continuous_of_riemannian_lipschitz {X : Type*} [PseudoEMetricSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : X → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    Continuous u := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hl : LipschitzWith C u := hu
  exact hl.continuous

set_option backward.isDefEq.respectTransparency false in

theorem sqrt_metric_mfderiv_le [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    {z : ℂ} (hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z) (w : ℂ) :
    Real.sqrt (g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z w)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z w)) ≤ C * ‖w‖ := by
  let : NeZero (Module.finrank ℝ ℂ) := ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := ℂ))⟩
  have h := metric_differential_le_of_edist_le (standardEuclideanMetric ℂ) g
    (u := id) (v := u) mdifferentiableAt_id hd (fun y => by
      simpa only [id_eq, riemannianEDistOf_standardEuclideanMetric] using hu z y) w
  have hs : Real.sqrt ((standardEuclideanMetric ℂ).inner z
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z w)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z w)) = ‖w‖ := by
    rw [mfderiv_id]
    change Real.sqrt (inner ℝ w w) = ‖w‖
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  exact h.trans_eq (congrArg (fun r : ℝ => (C : ℝ) * r) hs)

set_option backward.isDefEq.respectTransparency false in


theorem riemannianAreaDensity_le_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (z : ℂ) : riemannianAreaDensity g u z ≤ (C : ℝ) ^ 2 := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := (Module.finrank_zero_iff).mp hdim
    let : Subsingleton (TangentSpace 𝓘(ℝ, E) (u z)) := ‹Subsingleton E›
    have hzero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z = 0 := by ext; exact Subsingleton.elim _ _
    simp only [riemannianAreaDensity, hzero, zero_apply,
      tangentTwoJacobian, map_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero,
      Real.sqrt_zero]
    exact sq_nonneg _
  · let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
    by_cases hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) u z
    · have h₁ := sqrt_metric_mfderiv_le g hu hd (1 : ℂ)
      have hI := sqrt_metric_mfderiv_le g hu hd Complex.I
      simp only [norm_one, Complex.norm_I, mul_one] at h₁ hI
      exact (tangentTwoJacobian_le g _ _).trans
        ((mul_le_mul h₁ hI (Real.sqrt_nonneg _) C.coe_nonneg).trans_eq (pow_two _).symm)
    · rw [riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt g hd]
      exact sq_nonneg _

theorem integrableOn_riemannianAreaDensity_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (s : Set ℂ) [IsFiniteMeasure (volume.restrict s)] :
    IntegrableOn (riemannianAreaDensity g u) s := by
  have hm := measurable_riemannianAreaDensity g (continuous_of_riemannian_lipschitz g hu)
  apply Integrable.mono' (integrable_const ((C : ℝ) ^ 2)) hm.aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (riemannianAreaDensity_nonneg g u z)]
    exact riemannianAreaDensity_le_of_lipschitz g hu z)

omit [FiniteDimensional ℝ E] [T3Space M] in
theorem diskExtension_riemannian_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (x y : ℂ) : riemannianEDistOf g (diskExtension u x) (diskExtension u y) ≤
      (C : ℝ≥0∞) * edist x y := by
  apply (hu (diskRetraction x) (diskRetraction y)).trans
  have hd : edist (diskRetraction x) (diskRetraction y) ≤ edist x y := by
    simpa only [ENNReal.coe_one, one_mul] using diskRetraction_lipschitz x y
  gcongr

local instance : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
  isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne


theorem integrable_riemannianDiskAreaDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    IntegrableOn (riemannianAreaDensity g (diskExtension u)) (Metric.closedBall 0 1) :=
  integrableOn_riemannianAreaDensity_of_lipschitz g (diskExtension_riemannian_lipschitz g hu) _

theorem riemannianArea_le_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (s : Set ℂ) [IsFiniteMeasure (volume.restrict s)] :
    riemannianArea g u s ≤ (C : ℝ) ^ 2 * volume.real s := by
  have hi := integral_mono (integrableOn_riemannianAreaDensity_of_lipschitz g hu s)
    (integrable_const ((C : ℝ) ^ 2)) (riemannianAreaDensity_le_of_lipschitz g hu)
  simpa only [integral_const, Measure.restrict_apply_univ, smul_eq_mul, mul_comm,
    Measure.real, riemannianArea] using hi

theorem riemannianDiskArea_le_of_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : closedDisk → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    riemannianDiskArea g u ≤ (C : ℝ) ^ 2 * volume.real (Metric.closedBall (0 : ℂ) 1) :=
  riemannianArea_le_of_lipschitz g (diskExtension_riemannian_lipschitz g hu) _

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/ManifoldLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/ManifoldRademacherSource.lean ======
section













noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [Measure.IsAddHaarMeasure μ]

theorem exists_open_ae_mdifferentiableAt_of_metric_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : V → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    (z : V) : ∃ U : Set V, IsOpen U ∧ z ∈ U ∧
      ∀ᵐ w ∂μ, w ∈ U → MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) u w := by
  classical
  have huc := continuous_of_riemannian_lipschitz g hu
  let χ : SmoothBumpFunction 𝓘(ℝ, E) (u z) := Classical.choice inferInstance
  let F : M → E := fun p => χ p • (chartAt E (u z)) p
  have hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F := χ.contMDiff_smul contMDiffOn_chart
  have hFc : HasCompactSupport F := χ.hasCompactSupport.smul_right
  obtain ⟨L, _, hL⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport
    g (hF.of_le (by simp)) hFc
  have hcomp : LipschitzWith (L * C) (F ∘ u) := by
    intro x y
    apply (hL (u x) (u y)).trans
    calc
      (L : ℝ≥0∞) * riemannianEDistOf g (u x) (u y) ≤
          (L : ℝ≥0∞) * ((C : ℝ≥0∞) * edist x y) := by gcongr; exact hu x y
      _ = (↑(L * C) : ℝ≥0∞) * edist x y := by simp only [ENNReal.coe_mul, mul_assoc]
  have hlocal : ∀ᶠ w in 𝓝 z,
      χ (u w) = 1 ∧ u w ∈ (chartAt E (u z)).source :=
    (huc.continuousAt.eventually χ.eventuallyEq_one).and
      (huc.continuousAt ((chartAt E (u z)).open_source.mem_nhds (mem_chart_source E (u z))))
  obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hlocal
  refine ⟨U, hUopen, hzU, ?_⟩
  filter_upwards [hcomp.ae_differentiableAt] with w hw
  intro hwU
  have heq : ((chartAt E (u z)) ∘ u) =ᶠ[𝓝 w] (F ∘ u) := by
    filter_upwards [hUopen.mem_nhds hwU] with y hy
    simp only [Function.comp_apply, F, (hUsub hy).1, one_smul]
  have hchart := hw.congr_of_eventuallyEq heq
  have hi := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E))
    (ChartedSpace.chart_mem_atlas (u z)) ((chartAt E (u z)).map_source (hUsub hwU).2)
  have hh := hi.comp w hchart.mdifferentiableAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [hUopen.mem_nhds hwU] with y hy
  exact ((chartAt E (u z)).left_inv (hUsub hy).2).symm



theorem ae_mdifferentiableAt_of_metric_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : V → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    ∀ᵐ z ∂μ, MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) u z := by
  classical
  choose U hUopen hzU hd using exists_open_ae_mdifferentiableAt_of_metric_lipschitz (μ := μ) g hu
  have hcover : (univ : Set V) ⊆ ⋃ z, U z := by
    intro z _
    exact mem_iUnion.mpr ⟨z, hzU z⟩
  obtain ⟨r, hr, hrc⟩ := isLindelof_univ.elim_countable_subcover U hUopen hcover
  let : Countable r := hr.to_subtype
  have ha : ∀ᵐ z ∂μ, ∀ i : r, z ∈ U i → MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) u z :=
    (ae_all_iff).mpr (fun i => hd i)
  filter_upwards [ha] with z hz
  obtain ⟨i, hir, hzi⟩ := mem_iUnion₂.mp (hrc (mem_univ z))
  exact hz ⟨i, hir⟩ hzi

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/ManifoldRademacherSource.lean ======
