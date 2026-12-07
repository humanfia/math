-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Chart/ChartPullbackLp.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/H1Energy.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletChartPullback.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakChartPullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth
import Mathlib.MeasureTheory.Function.L2Space
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletH1Compl
import Submission.DG.Analysis.Integration.Measure.Chart.MeasureComparison
import Submission.DG.Geometry.Operator.WithBoundary.GradientContinuity
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import Submission.DG.Tensor.Coordinates.PartialDerivative
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletLocalSobolev

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/ChartPullbackLp.lean ======
section



noncomputable section

open MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold

namespace DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Integral.Measure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel _
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ E)) → ℝ)

theorem measurable_chartPullback (α : M) {f : EuStd → ℝ} (hf : Measurable f) :
    Measurable (chartPullback I α f) := by
  classical
  let s := (chartAt H α).source
  let coord := s.piecewise (fun x => toEuclidean (E := E) (extChartAt I α x)) (fun _ => 0)
  have hs : MeasurableSet s := (chartAt H α).open_source.measurableSet
  have hc : ContinuousOn (fun x : M => toEuclidean (E := E) (extChartAt I α x)) s := by
    apply (toEuclidean (E := E)).continuous.comp_continuousOn
    simpa only [s, extChartAt_source] using continuousOn_extChartAt (I := I) α
  have hm : Measurable coord := hc.measurable_piecewise continuousOn_const hs
  have heq : chartPullback I α f = s.indicator (f ∘ coord) := by
    funext x
    by_cases hx : x ∈ s
    · simp [chartPullback, s, coord, hx]
    · simp [chartPullback, s, coord, hx]
  rw [heq]
  exact (hf.comp hm).indicator hs

theorem chartPushedRaw_chartPullback (α : M) {f : EuStd → ℝ}
    (hfs : tsupport f ⊆ chartTargetEuclid (I := I) α) :
    chartPushedRaw I α (chartPullback I α f) = f := by
  funext z
  by_cases hz : z ∈ chartTargetEuclid (I := I) α
  · rw [chartPushedRaw_apply_of_mem α _ hz]
    have hy : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
      rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M) α] at hz
      exact hz
    have hx := (extChartAt I α).map_target hy
    rw [extChartAt_source] at hx
    rw [chartPullback_apply_of_mem α f hx, (extChartAt I α).right_inv hy]
    exact congrArg f ((toEuclidean (E := E)).apply_symm_apply z)
  · rw [chartPushedRaw_apply_of_notMem α _ hz]
    exact (image_eq_zero_of_notMem_tsupport fun hs => hz (hfs hs)).symm

theorem ae_chartInverse_eq_of_chartPullback
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (α : M) {Ω : Set EuStd}
    (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ chartTargetEuclid (I := I) α)
    {v : M → ℝ} {f : EuStd → ℝ}
    (hv : v =ᵐ[riemannianVolumeMeasure (I := I) (M := M) q] chartPullback I α f) :
    (fun z => v ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)))
      =ᵐ[volume.restrict Ω] f := by
  have h := ae_chartInverse_of_ae q α hΩ hΩc hΩs hv
  filter_upwards [h, ae_restrict_mem hΩ] with z hz hzΩ
  rw [hz]
  have hy : (toEuclidean (E := E)).symm z ∈ (extChartAt I α).target := by
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M) α] at hΩs
    exact hΩs (subset_closure hzΩ)
  have hx := (extChartAt I α).map_target hy
  rw [extChartAt_source] at hx
  rw [chartPullback_apply_of_mem α f hx, (extChartAt I α).right_inv hy,
    ContinuousLinearEquiv.apply_symm_apply]

theorem exists_eLpNorm_chartPullback_le
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (α : M) {K : Set EuStd}
    (hK : IsCompact K) (hKs : K ⊆ chartTargetEuclid (I := I) α)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ (⊤ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuStd → ℝ), Measurable f → tsupport f ⊆ K →
      eLpNorm (chartPullback I α f) p (riemannianVolumeMeasure (I := I) (M := M) q) ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKe
  · refine ⟨1, zero_lt_one, ?_⟩
    intro f _ hfs
    have hf : f = 0 := by
      funext z
      exact image_eq_zero_of_notMem_tsupport fun hz => by simpa [hKe] using hfs hz
    rw [hf, show (0 : EuStd → ℝ) = (fun _ => 0) from rfl, chartPullback_zero_fun]
    simp
  let e := toEuclidean (E := E)
  let L := e.symm '' K
  have hL : IsCompact L := hK.image e.symm.continuous
  have hLs : L ⊆ (extChartAt I α).target := by
    rintro _ ⟨z, hz, rfl⟩
    have h := hKs hz
    rw [chartTargetEuclid_eq_preimage_symm (I := I) (M := M) α] at h
    exact h
  obtain ⟨C, hC, hbound⟩ := eLpNorm_riemannianMeasure_le_const_mul_eLpNorm_chartPushedRaw_uniform
    q α hL (hKe.image e.symm) hLs hp hpt
  refine ⟨C, hC, ?_⟩
  intro f hfm hfK
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hfK
  have hfs := hfK.trans hKs
  have hs : tsupport (chartPullback I α f) ⊆ (chartAt H α).source := by
    intro x hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := tsupport_chartPullback_subset α hfc hfs hx
    have hy : e.symm z ∈ (extChartAt I α).target := hLs ⟨z, hfK hz, rfl⟩
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  have himage : extChartAt I α '' tsupport (chartPullback I α f) ⊆ L := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := tsupport_chartPullback_subset α hfc hfs hx
    have hy : e.symm z ∈ (extChartAt I α).target := hLs ⟨z, hfK hz, rfl⟩
    rw [(extChartAt I α).right_inv hy]
    exact ⟨z, hfK hz, rfl⟩
  have hb := hbound (measurable_chartPullback α hfm) hs himage
  rw [chartPushedRaw_chartPullback α hfs] at hb
  exact hb.trans (mul_le_mul' le_rfl (eLpNorm_mono_measure f Measure.restrict_le_self))

theorem chartPullback_ae_eq_of_ae_eq
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (α : M)
    {f g : EuStd → ℝ} (hfg : f =ᵐ[volume] g) :
    chartPullback I α f =ᵐ[riemannianVolumeMeasure (I := I) (M := M) q] chartPullback I α g := by
  obtain ⟨S, hSae, hS, hSfg⟩ := hfg.exists_measurable_mem
  have hchart := ae_chart_of_volume q α hS hSae
  have hs : MeasurableSet (chartAt H α).source := (chartAt H α).open_source.measurableSet
  have hres : chartPullback I α f =ᵐ[
      (riemannianVolumeMeasure (I := I) (M := M) q).restrict (chartAt H α).source]
      chartPullback I α g := by
    rw [volume_restrict_eq q α]
    filter_upwards [ae_restrict_of_ae hchart, ae_restrict_mem hs] with x hx hxs
    rw [chartPullback_apply_of_mem α f hxs, chartPullback_apply_of_mem α g hxs]
    exact hSfg _ (hx hxs)
  have h := (ae_restrict_iff' hs).mp hres
  filter_upwards [h] with x hx
  by_cases hxs : x ∈ (chartAt H α).source
  · exact hx hxs
  · rw [chartPullback_apply_of_notMem α f hxs, chartPullback_apply_of_notMem α g hxs]

theorem integral_mul_chartPullback_eq_integral_euclidean
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (α : M) {u : M → ℝ} (hu : Measurable u)
    {f : EuStd → ℝ} (hf : Measurable f)
    (hfs : Function.support f ⊆ chartTargetEuclid (I := I) α) :
    (∫ x, u x * chartPullback I α f x ∂(riemannianVolumeMeasure (I := I) (M := M) q)) =
      ∫ z, chartDensity (I := I) q α ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) *
        u ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) * f z := by
  let e := toEuclidean (E := E)
  have he : MeasurePreserving e (modelHaar (E := E)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := E)⟩
  rw [integral_eq_integral_chartDensity_of_support_in_chart (I := I) q α
    (f := fun x => u x * chartPullback I α f x)
    (hu.mul (measurable_chartPullback α hf)) (fun x hx => by
      rw [chartPullback_apply_of_notMem α f hx, mul_zero])]
  have hpoint {y : E} (hy : y ∈ (extChartAt I α).target) :
      chartPullback I α f ((extChartAt I α).symm y) = f (e y) := by
    have hs := (extChartAt I α).map_target hy
    rw [extChartAt_source] at hs
    rw [chartPullback_apply_of_mem α f hs, (extChartAt I α).right_inv hy]
  calc
    _ = ∫ y in (extChartAt I α).target,
        chartDensity (I := I) q α ((extChartAt I α).symm y) * u ((extChartAt I α).symm y) * f (e y)
        ∂(modelHaar (E := E)) := by
      apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
      intro y hy
      dsimp only
      rw [hpoint hy, mul_assoc]
    _ = ∫ z in e '' (extChartAt I α).target,
        chartDensity (I := I) q α ((extChartAt I α).symm (e.symm z)) *
          u ((extChartAt I α).symm (e.symm z)) * f z := by
      rw [he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
      rw [Function.notMem_support.mp (fun hs => hz (hfs hs)), mul_zero])

end DifferentialGeometry.Analysis.Sobolev.Chart
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/ChartPullbackLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/H1Energy.lean ======
section



noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

private theorem integral_sq_eq_eLpNorm_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ^ 2 ∂μ) = (eLpNorm f 2 μ).toReal ^ 2 := by
  calc
    (∫ x, f x ^ 2 ∂μ) = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp [hx]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := rfl
    _ = ‖hf.toLp f‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = (eLpNorm f 2 μ).toReal ^ 2 := by rw [Lp.norm_toLp]

theorem integral_smooth_h1_energy_le_wkpNorm_sq
    {d : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfW : MemWkp 1 2 f Ω) :
    (∫ x in K, f x ^ 2 +
      ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) ≤
        (iteratedWeakSobolevNorm 1 2 f Ω).toReal ^ 2 := by
  classical
  have hf1 := MemWkp.one_iff_memW1p.mp hfW
  let D := fun i : Fin d => fun x => fderiv ℝ f x (EuclideanSpace.single i 1)
  have hD : ∀ i, MemLp (D i) 2 (volume.restrict Ω) := fun i =>
    (chosenWeakPartialOrZero_memLp_of_mem hf1 i).ae_eq
      (chosenWeakPartial_smooth_ae_eq (by norm_num) hΩ hf hf1 i)
  have hDf : ∀ i, eLpNorm (D i) 2 (volume.restrict Ω) =
      eLpNorm (chosenWeakPartialOrZero 2 i f Ω) 2 (volume.restrict Ω) := fun i =>
    (eLpNorm_congr_ae
      (chosenWeakPartial_smooth_ae_eq (by norm_num) hΩ hf hf1 i)).symm
  have hW : (iteratedWeakSobolevNorm 1 2 f Ω).toReal =
      (eLpNorm f 2 (volume.restrict Ω)).toReal +
        ∑ i, (eLpNorm (D i) 2 (volume.restrict Ω)).toReal := by
    rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial 0 2 Ω f]
    simp only [wkpNorm_zero, ← hDf]
    rw [ENNReal.toReal_add hf1.1.eLpNorm_lt_top.ne (ENNReal.sum_ne_top.mpr fun i _ => (hD i).eLpNorm_lt_top.ne),
      ENNReal.toReal_sum]
    exact fun i _ => (hD i).eLpNorm_lt_top.ne
  have hI : Integrable (fun x => f x ^ 2 + ∑ i, D i x ^ 2) (volume.restrict Ω) :=
    hf1.1.integrable_sq.add (integrable_finsetSum _ fun i _ => (hD i).integrable_sq)
  have hmono := integral_mono_measure (Measure.restrict_mono_set volume hKΩ)
    (Filter.Eventually.of_forall fun x =>
      add_nonneg (sq_nonneg (f x)) (Finset.sum_nonneg fun i _ => sq_nonneg (D i x))) hI
  refine hmono.trans ?_
  rw [integral_add hf1.1.integrable_sq (integrable_finsetSum _ fun i _ => (hD i).integrable_sq),
    integral_finsetSum _ fun i _ => (hD i).integrable_sq, integral_sq_eq_eLpNorm_sq hf1.1]
  simp only [integral_sq_eq_eLpNorm_sq (hD _)]
  rw [hW]
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (fun i _ => ENNReal.toReal_nonneg
      (a := eLpNorm (D i) 2 (volume.restrict Ω)))
  have hf0 : 0 ≤ (eLpNorm f 2 (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ ∑ i, (eLpNorm (D i) 2 (volume.restrict Ω)).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  nlinarith

theorem integral_smooth_h1_energy_le_wkpNorm_sq_of_tsupport_subset
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (K : Set (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ Ω) :
    (∫ x in K, f x ^ 2 +
      ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) ≤
        (iteratedWeakSobolevNorm 1 2 f Ω).toReal ^ 2 := by
  have hfW := MemWkp_of_smooth_compactSupport hΩ hf hfc hfs (by norm_num : (1 : ℝ≥0∞) ≤ 2) 1
  have hfu := hfW.extend_zero (by norm_num) hΩ isOpen_univ (subset_univ _) hfs hfc
  have h := integral_smooth_h1_energy_le_wkpNorm_sq isOpen_univ (subset_univ K) hf hfu
  rwa [wkpNorm_extend_zero (by norm_num) hΩ isOpen_univ (subset_univ _) hfW hfs hfc] at h

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/H1Energy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletChartPullback.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Operator.WithBoundary
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)

private local instance : MeasurableSpace EuN := borel _
private local instance : BorelSpace EuN := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem norm_sq_smoothScalarDirichlet_eq_integral_chart
    {q : SmoothRiemannianMetric I_hs M} (α : M) (v : SmoothScalarDirichlet q)
    (hv : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source) :
    ‖v‖ ^ 2 = ∫ y in interior (extChartAt I_hs α).target,
      chartDensityOnE (I := I_hs) q α y *
        ((scalarOnE (I := I_hs) α v.toFun y) ^ 2 +
          ∑ i, ∑ j, chartInvGramOnE (I := I_hs) q α i j y *
            partialDeriv (E := EuN) j (scalarOnE (I := I_hs) α v.toFun) y *
            partialDeriv (E := EuN) i (scalarOnE (I := I_hs) α v.toFun) y)
        ∂modelHaar := by
  let F : M → ℝ := fun x => (v.toFun x) ^ 2 +
    q.inner x (gradFun q v.toFun x) (gradFun q v.toFun x)
  have hF : Continuous F :=
    (v.smooth.continuous.pow 2).add (continuous_g_inner_gradFun_gradFun q v.smooth v.smooth)
  have hFzero (x : M) (hx : x ∉ tsupport v.toFun) : F x = 0 := by
    have hgrad : gradFun q v.toFun x = 0 :=
      Function.notMem_support.mp (fun h => hx (support_gradFun_subset q v.toFun h))
    simp only [F, image_eq_zero_of_notMem_tsupport hx, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, hgrad, map_zero, add_zero]
  calc
    ‖v‖ ^ 2 = ∫ x, F x ∂riemannianVolumeMeasure (I := I_hs) (M := M) q := by
      rw [v.norm_sq_eq_inner_self, interiorSmoothScalarH1Inner_def,
        ← integral_add (v.integrable_mul v) (v.integrable_inner_grad v)]
      apply integral_congr_ae
      filter_upwards with x
      change v.toFun x * v.toFun x + q.inner x (gradFun q v.toFun x)
        (gradFun q v.toFun x) = F x
      simp only [F, pow_two]
    _ = ∫ y in (extChartAt I_hs α).target,
        chartDensity q α ((extChartAt I_hs α).symm y) * F ((extChartAt I_hs α).symm y)
          ∂modelHaar :=
      Sobolev.Chart.integral_eq_integral_chartDensity_of_support_in_chart q α hF.measurable
        (fun x hx => hFzero x (fun h => hx (hv h)))
    _ = ∫ y in interior (extChartAt I_hs α).target,
        chartDensity q α ((extChartAt I_hs α).symm y) * F ((extChartAt I_hs α).symm y)
          ∂modelHaar := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_extChartAt_target (I := I_hs) α) interior_subset
      intro y hy
      have hnot : (extChartAt I_hs α).symm y ∉ tsupport v.toFun := by
        intro hys
        have hsrc := (extChartAt I_hs α).map_target hy.1
        rw [extChartAt_source_eq_chartAt_source (I := I_hs)] at hsrc
        have hi := extChartAt_mem_interior_target_of_isInteriorPoint (I := I_hs) α hsrc
          (v.interior_support hys)
        rw [(extChartAt I_hs α).right_inv hy.1] at hi
        exact hy.2 hi
      rw [hFzero _ hnot, mul_zero]
    _ = _ := by
      apply setIntegral_congr_fun isOpen_interior.measurableSet
      intro y hy
      have hsrc := (extChartAt I_hs α).map_target (interior_subset hy)
      rw [extChartAt_source_eq_chartAt_source (I := I_hs)] at hsrc
      have hxint : extChartAt I_hs α ((extChartAt I_hs α).symm y) ∈
          interior (extChartAt I_hs α).target := by
        rwa [(extChartAt I_hs α).right_inv (interior_subset hy)]
      dsimp only [F]
      rw [grad_norm_sq_chart_of_mem_interior q α (v.smooth.mdifferentiable (by simp) _) hsrc hxint,
        (extChartAt I_hs α).right_inv (interior_subset hy)]
      rfl

theorem exists_norm_sq_smoothScalarDirichlet_le_integral_chart
    (q : SmoothRiemannianMetric I_hs M) (α : M) {K : Set EuN}
    (hK : IsCompact K) (hKs : K ⊆ interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SmoothScalarDirichlet q,
      tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source →
      (∀ x ∈ tsupport v.toFun, extChartAt I_hs α x ∈ K) →
      ‖v‖ ^ 2 ≤ C * ∫ y in K,
        (scalarOnE (I := I_hs) α v.toFun y) ^ 2 +
          ∑ k, (partialDeriv (E := EuN) k (scalarOnE (I := I_hs) α v.toFun) y) ^ 2
        ∂modelHaar := by
  classical
  let ρ : EuN → ℝ := chartDensityOnE (I := I_hs) q α
  let A : EuN → ℝ := fun y => chartInvGramMatrixL1Sum (I := I_hs) (M := M) q α
    ((extChartAt I_hs α).symm y)
  have hρ : ContinuousOn ρ K := (chartDensityOnE_contDiffOn q α).continuousOn.mono
    (hKs.trans interior_subset)
  have hA : ContinuousOn A K := by
    unfold A chartInvGramMatrixL1Sum
    apply continuousOn_finsetSum
    intro ij _
    exact ((chartInvGramOnE_contDiffOn q α ij.1 ij.2).continuousOn.abs).mono
      (hKs.trans interior_subset)
  obtain ⟨c, hc⟩ := (hK.image_of_continuousOn (hρ.mul (continuousOn_const.add hA))).bddAbove
  refine ⟨max 0 c, le_max_left _ _, ?_⟩
  intro v hv hvK
  let s : EuN → ℝ := scalarOnE (I := I_hs) α v.toFun
  let P : EuN → ℝ := fun y => ∑ k, (partialDeriv (E := EuN) k s y) ^ 2
  let Q : EuN → ℝ := fun y => (s y) ^ 2 + P y
  let F : EuN → ℝ := fun y => ρ y * ((s y) ^ 2 +
    q.inner ((extChartAt I_hs α).symm y)
      (gradFun q v.toFun ((extChartAt I_hs α).symm y))
      (gradFun q v.toFun ((extChartAt I_hs α).symm y)))
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) s (interior (extChartAt I_hs α).target) :=
    (scalarOnE_contDiffOn α v.smooth).mono interior_subset
  have hP : ContinuousOn P K := by
    apply continuousOn_finsetSum
    intro k _
    exact (((hs.continuousOn_fderiv_of_isOpen isOpen_interior (by simp)).clm_apply
      continuousOn_const).pow 2).mono hKs
  have hQ : ContinuousOn Q K := (hs.continuousOn.mono hKs |>.pow 2).add hP
  have hF : ContinuousOn F K := by
    apply hρ.mul
    apply (hs.continuousOn.mono hKs |>.pow 2).add
    exact (continuous_g_inner_gradFun_gradFun q v.smooth v.smooth).continuousOn.comp
      ((continuousOn_extChartAt_symm α).mono (hKs.trans interior_subset)) (mapsTo_univ _ _)
  have hchart : ‖v‖ ^ 2 = ∫ y in K, F y ∂modelHaar := by
    rw [norm_sq_smoothScalarDirichlet_eq_integral_chart α v hv]
    have heq : (∫ y in interior (extChartAt I_hs α).target,
        chartDensityOnE (I := I_hs) q α y *
          ((scalarOnE (I := I_hs) α v.toFun y) ^ 2 +
            ∑ i, ∑ j, chartInvGramOnE (I := I_hs) q α i j y *
              partialDeriv (E := EuN) j (scalarOnE (I := I_hs) α v.toFun) y *
              partialDeriv (E := EuN) i (scalarOnE (I := I_hs) α v.toFun) y) ∂modelHaar) =
        ∫ y in interior (extChartAt I_hs α).target, F y ∂modelHaar := by
      apply setIntegral_congr_fun isOpen_interior.measurableSet
      intro y hy
      have hsrc := (extChartAt I_hs α).map_target (interior_subset hy)
      rw [extChartAt_source_eq_chartAt_source (I := I_hs)] at hsrc
      have hxint : extChartAt I_hs α ((extChartAt I_hs α).symm y) ∈
          interior (extChartAt I_hs α).target := by
        rwa [(extChartAt I_hs α).right_inv (interior_subset hy)]
      dsimp only [F, ρ, s]
      rw [grad_norm_sq_chart_of_mem_interior q α (v.smooth.mdifferentiable (by simp) _) hsrc hxint,
        (extChartAt I_hs α).right_inv (interior_subset hy)]
      rfl
    rw [heq]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_interior.measurableSet hKs
    intro y hy
    have hnot : (extChartAt I_hs α).symm y ∉ tsupport v.toFun := by
      intro hsupp
      apply hy.2
      have h := hvK _ hsupp
      rwa [(extChartAt I_hs α).right_inv (interior_subset hy.1)] at h
    have hgrad : gradFun q v.toFun ((extChartAt I_hs α).symm y) = 0 :=
      Function.notMem_support.mp (fun h => hnot (support_gradFun_subset q v.toFun h))
    simp only [F, s, scalarOnE, image_eq_zero_of_notMem_tsupport hnot, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hgrad, map_zero, add_zero, mul_zero]
  rw [hchart, ← integral_const_mul]
  apply setIntegral_mono_on (hF.integrableOn_compact hK) (hQ.integrableOn_compact hK |>.const_mul _)
    hK.measurableSet
  intro y hy
  have hyint := hKs hy
  have hsrc := (extChartAt I_hs α).map_target (interior_subset hyint)
  rw [extChartAt_source_eq_chartAt_source (I := I_hs)] at hsrc
  have hxint : extChartAt I_hs α ((extChartAt I_hs α).symm y) ∈
      interior (extChartAt I_hs α).target := by
    rwa [(extChartAt I_hs α).right_inv (interior_subset hyint)]
  have hg := g_inner_gradFun_le_chartInvGramMatrix_l1Sum_mul_sum_sq_partials_of_mem_interior
    q α (v.smooth.mdifferentiable (by simp) _) hsrc hxint
  rw [(extChartAt I_hs α).right_inv (interior_subset hyint)] at hg
  have hρnonneg : 0 ≤ ρ y := by
    apply le_of_lt
    apply chartDensity_pos q α
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hAnonneg : 0 ≤ A y := Finset.sum_nonneg (fun ij _ => abs_nonneg _)
  have hPnonneg : 0 ≤ P y := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hQnonneg : 0 ≤ Q y := add_nonneg (sq_nonneg _) hPnonneg
  have hC : ρ y * (1 + A y) ≤ max 0 c :=
    (hc ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  calc
    F y ≤ ρ y * ((s y) ^ 2 + A y * P y) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right hg _) hρnonneg
    _ ≤ ρ y * ((1 + A y) * Q y) := by
      apply mul_le_mul_of_nonneg_left _ hρnonneg
      dsimp only [Q]
      nlinarith [mul_nonneg hAnonneg (sq_nonneg (s y))]
    _ = (ρ y * (1 + A y)) * Q y := by ring
    _ ≤ max 0 c * Q y := mul_le_mul_of_nonneg_right hC hQnonneg

end

section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Tensor.Coordinates

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuN := borel _
private local instance : BorelSpace EuN := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

def smoothScalarDirichletChartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {ψ : EuStd → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    SmoothScalarDirichlet q :=
  ⟨chartPullback I_hs α ψ,
    chartPullback_contMDiff α hψ hψc (hψs.trans (image_mono interior_subset)),
    tsupport_chartPullback_subset_interior α hψc hψs⟩

omit [T2Space M] [CompactSpace M] [IsManifold I_hs ∞ M] in
private theorem scalarOnE_chartPullback_eq
    (α : M) (ψ : EuStd → ℝ) {y : EuN} (hy : y ∈ (extChartAt I_hs α).target) :
    scalarOnE (I := I_hs) α (chartPullback I_hs α ψ) y = ψ (toEuclidean (E := EuN) y) := by
  have hsrc := (extChartAt I_hs α).map_target hy
  rw [extChartAt_source] at hsrc
  rw [scalarOnE, chartPullback_apply_of_mem α ψ hsrc, (extChartAt I_hs α).right_inv hy]

omit [T2Space M] [CompactSpace M] [IsManifold I_hs ∞ M] in
private theorem partialDeriv_scalarOnE_chartPullback
    (α : M) (ψ : EuStd → ℝ) {y : EuN} (hy : y ∈ interior (extChartAt I_hs α).target)
    (i : Fin (Module.finrank ℝ EuN)) :
    partialDeriv (E := EuN) i (scalarOnE (I := I_hs) α (chartPullback I_hs α ψ)) y =
      fderiv ℝ ψ (toEuclidean (E := EuN) y) (EuclideanSpace.single i 1) := by
  have heq : scalarOnE (I := I_hs) α (chartPullback I_hs α ψ) =ᶠ[𝓝 y]
      ψ ∘ toEuclidean (E := EuN) := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    exact scalarOnE_chartPullback_eq α ψ (interior_subset hz)
  rw [partialDeriv, heq.fderiv_eq, (toEuclidean (E := EuN)).comp_right_fderiv,
    ContinuousLinearMap.comp_apply, chartModelBasis_apply]
  simp

theorem exists_norm_sq_smoothScalarDirichletChartPullback_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {K : Set EuStd}
    (hK : IsCompact K)
    (hKs : K ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : EuStd → ℝ)
      (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
      (hψK : tsupport ψ ⊆ K),
      ‖smoothScalarDirichletChartPullback q α hψ hψc (hψK.trans hKs)‖ ^ 2 ≤
        C * ∫ z in K, (ψ z) ^ 2 +
          ∑ k, (fderiv ℝ ψ z (EuclideanSpace.single k 1)) ^ 2 := by
  classical
  let e := toEuclidean (E := EuN)
  let L := e.symm '' K
  have hL : IsCompact L := hK.image e.symm.continuous
  have hLs : L ⊆ interior (extChartAt I_hs α).target := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hKs hz
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy
  obtain ⟨C, hC, hbound⟩ := exists_norm_sq_smoothScalarDirichlet_le_integral_chart q α hL hLs
  refine ⟨C, hC, ?_⟩
  intro ψ hψ hψc hψK
  let v := smoothScalarDirichletChartPullback q α hψ hψc (hψK.trans hKs)
  have hs := (hψK.trans hKs).trans (image_mono interior_subset)
  have hvs : tsupport v.toFun ⊆ (chartAt (EuclideanHalfSpace n) α).source := by
    intro x hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := tsupport_chartPullback_subset α hψc hs hx
    have hy : e.symm z ∈ (extChartAt I_hs α).target :=
      interior_subset (hLs ⟨z, hψK hz, rfl⟩)
    simpa only [extChartAt_source] using (extChartAt I_hs α).map_target hy
  have hvL : ∀ x ∈ tsupport v.toFun, extChartAt I_hs α x ∈ L := by
    intro x hx
    obtain ⟨y, ⟨z, hz, rfl⟩, rfl⟩ := tsupport_chartPullback_subset α hψc hs hx
    have hy : e.symm z ∈ (extChartAt I_hs α).target :=
      interior_subset (hLs ⟨z, hψK hz, rfl⟩)
    rw [(extChartAt I_hs α).right_inv hy]
    exact ⟨z, hψK hz, rfl⟩
  have hi := hbound v hvs hvL
  have he : MeasurePreserving e (modelHaar (E := EuN)) volume :=
    ⟨e.continuous.measurable, map_toEuclidean_modelHaar_eq_volume (E := EuN)⟩
  have himage : e '' L = K := by
    ext z
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz
    · intro hz
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩
  have heq : (∫ y in L, (scalarOnE (I := I_hs) α v.toFun y) ^ 2 +
      ∑ k, (partialDeriv (E := EuN) k (scalarOnE (I := I_hs) α v.toFun) y) ^ 2 ∂modelHaar) =
      ∫ z in K, (ψ z) ^ 2 + ∑ k, (fderiv ℝ ψ z (EuclideanSpace.single k 1)) ^ 2 := by
    rw [← himage, he.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
    apply setIntegral_congr_fun hL.measurableSet
    intro y hy
    change (scalarOnE (I := I_hs) α (chartPullback I_hs α ψ) y) ^ 2 +
        ∑ k, (partialDeriv (E := EuN) k (scalarOnE (I := I_hs) α (chartPullback I_hs α ψ)) y) ^ 2 = _
    rw [scalarOnE_chartPullback_eq α ψ (interior_subset (hLs hy))]
    simp only [partialDeriv_scalarOnE_chartPullback α ψ (hLs hy)]
    rfl
  exact heq ▸ hi

end

section

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

omit [CompactSpace M] in
theorem smoothScalarDirichletChartPullback_add
    (q : SmoothRiemannianMetric I_hs M) (α : M) {f g : EuStd → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    smoothScalarDirichletChartPullback q α (hf.add hg) (hfc.add hgc)
      ((tsupport_add f g).trans (union_subset hfs hgs)) =
      smoothScalarDirichletChartPullback q α hf hfc hfs +
        smoothScalarDirichletChartPullback q α hg hgc hgs := by
  apply InteriorSmoothScalar.ext
  exact chartPullback_add α f g

omit [CompactSpace M] in
theorem smoothScalarDirichletChartPullback_smul
    (q : SmoothRiemannianMetric I_hs M) (α : M) (c : ℝ) {f : EuStd → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    smoothScalarDirichletChartPullback q α (contDiff_const.mul hf) hfc.mul_left
      ((tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hfs) =
      c • smoothScalarDirichletChartPullback q α hf hfc hfs := by
  apply InteriorSmoothScalar.ext
  exact chartPullback_const_smul α c f

theorem exists_norm_smoothScalarDirichletChartPullback_le_wkpNorm
    (q : SmoothRiemannianMetric I_hs M) (α : M) {K : Set EuStd}
    (hK : IsCompact K)
    (hKs : K ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Set EuStd}, IsOpen Ω → ∀ (f : EuStd → ℝ)
      (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
      (hfK : tsupport f ⊆ K), tsupport f ⊆ Ω →
      ‖smoothScalarDirichletChartPullback q α hf hfc (hfK.trans hKs)‖ ≤
        C * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_sq_smoothScalarDirichletChartPullback_le q α hK hKs
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, ?_⟩
  intro Ω hΩ f hf hfc hfK hfs
  have hI := integral_smooth_h1_energy_le_wkpNorm_sq_of_tsupport_subset hΩ K hf hfc hfs
  have h := (hbound f hf hfc hfK).trans (mul_le_mul_of_nonneg_left hI hC)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) ENNReal.toReal_nonneg)).mp
  simpa only [mul_pow, Real.sq_sqrt hC] using h

end

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletChartPullback.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakChartPullback.lean ======
section


noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure

private theorem wkpNorm_sub_comm {d k : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemWkp k p f Ω) (hg : MemWkp k p g Ω) :
    iteratedWeakSobolevNorm k p (fun x => f x - g x) Ω =
      iteratedWeakSobolevNorm k p (fun x => g x - f x) Ω := by
  simpa only [neg_one_mul, neg_sub, enorm_neg, enorm_one, one_mul] using
    wkpNorm_const_smul hp hΩ (hg.sub hp hΩ hf) (-1)

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

omit [CompactSpace M] in
private theorem smoothScalarDirichletChartPullback_sub
    (q : SmoothRiemannianMetric I_hs M) (α : M) {f g : EuStd → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    smoothScalarDirichletChartPullback q α (hf.sub hg) (hfc.sub hgc)
      ((tsupport_sub f g).trans (union_subset hfs hgs)) =
      smoothScalarDirichletChartPullback q α hf hfc hfs -
        smoothScalarDirichletChartPullback q α hg hgc hgs := by
  apply InteriorSmoothScalar.ext
  funext x
  change chartPullback I_hs α (fun z => f z - g z) x =
    chartPullback I_hs α f x - chartPullback I_hs α g x
  simp only [chartPullback]
  split_ifs <;> simp

private theorem cauchySeq_smoothScalarDirichletChartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω)
    (φ : ℕ → EuStd → ℝ) (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
    (hφc : ∀ j, HasCompactSupport (φ j)) (hφs : ∀ j, tsupport (φ j) ⊆ Ω)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 ≤ ε j) (hεt : Tendsto ε atTop (𝓝 0))
    (herr : ∀ j, iteratedWeakSobolevNorm 1 2 (fun x => f x - φ j x) Ω ≤ ENNReal.ofReal (ε j)) :
    CauchySeq (fun j => smoothToH1ComplDirichlet q
      (smoothScalarDirichletChartPullback q α (hφ j) (hφc j)
        ((hφs j).trans (subset_closure.trans hΩs)))) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_smoothScalarDirichletChartPullback_le_wkpNorm q α hΩc hΩs
  let v := fun j => smoothScalarDirichletChartPullback q α (hφ j) (hφc j)
    ((hφs j).trans (subset_closure.trans hΩs))
  have hφW : ∀ j, MemWkp 1 2 (φ j) Ω := fun j =>
    MemWkp_of_smooth_compactSupport hΩ (hφ j) (hφc j) (hφs j) (by norm_num) 1
  have hdist (j k : ℕ) : dist (smoothToH1ComplDirichlet q (v j))
      (smoothToH1ComplDirichlet q (v k)) ≤ C * (ε j + ε k) := by
    have hs : tsupport (fun x => φ j x - φ k x) ⊆ Ω :=
      (tsupport_sub _ _).trans (union_subset (hφs j) (hφs k))
    have hb := hbound hΩ _ ((hφ j).sub (hφ k)) ((hφc j).sub (hφc k))
      (hs.trans subset_closure) hs
    have hdiff : iteratedWeakSobolevNorm 1 2 (fun x => φ j x - φ k x) Ω ≤
        ENNReal.ofReal (ε j + ε k) := by
      have ht := wkpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ
        ((hφW j).sub (by norm_num) hΩ hf) (hf.sub (by norm_num) hΩ (hφW k))
      simp only [sub_add_sub_cancel] at ht
      rw [wkpNorm_sub_comm (by norm_num) hΩ (hφW j) hf] at ht
      exact ht.trans ((add_le_add (herr j) (herr k)).trans_eq (ENNReal.ofReal_add (hε j) (hε k)).symm)
    have hr := ENNReal.toReal_mono (by simp : ENNReal.ofReal (ε j + ε k) ≠ (⊤ : ℝ≥0∞)) hdiff
    rw [ENNReal.toReal_ofReal (add_nonneg (hε j) (hε k))] at hr
    have hb' : ‖v j - v k‖ ≤ C * (ε j + ε k) := by
      rw [← smoothScalarDirichletChartPullback_sub]
      exact hb.trans (mul_le_mul_of_nonneg_left hr hC)
    rw [dist_eq_norm, ← map_sub]
    change ‖((v j - v k : SmoothScalarDirichlet q) :
      UniformSpace.Completion (SmoothScalarDirichlet q))‖ ≤ _
    rwa [UniformSpace.Completion.norm_coe]
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  have ht : Tendsto (fun j => C * (ε j + ε j)) atTop (𝓝 0) := by
    simpa only [zero_add, mul_zero] using (hεt.add hεt).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨N, ?_⟩
  intro j hj k hk
  have hj' := hN j hj
  have hk' := hN k hk
  exact (hdist j k).trans_lt (by nlinarith)

private theorem exists_h1ComplDirichlet_chartPullback_of_measurable
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuStd → ℝ), Measurable f → MemWkp 1 2 f Ω →
      tsupport f ⊆ Ω → ∃ w : H1ComplDirichlet q,
        (H1ComplDirichletToLp q w : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
          chartPullback I_hs α f ∧
        ‖w‖ ≤ C * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_norm_smoothScalarDirichletChartPullback_le_wkpNorm q α hΩc hΩs
  obtain ⟨D, hD, hLp⟩ := exists_eLpNorm_chartPullback_le q α hΩc
    (hΩs.trans (image_mono interior_subset)) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro f hfm hf hfs
  have hfc : HasCompactSupport f := hΩc.of_isClosed_subset (isClosed_tsupport _) (hfs.trans subset_closure)
  let ε := fun j : ℕ => (1 : ℝ) / (j + 1)
  have hε : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφc hφs herr using fun j =>
    hf.exists_smooth_compactSupport_approx hΩ 1 2 (by norm_num) (by norm_num) hfc hfs (ε j) (hε j)
  let v := fun j => smoothScalarDirichletChartPullback q α (hφ j) (hφc j)
    ((hφs j).trans (subset_closure.trans hΩs))
  have hφW : ∀ j, MemWkp 1 2 (φ j) Ω := fun j =>
    MemWkp_of_smooth_compactSupport hΩ (hφ j) (hφc j) (hφs j) (by norm_num) 1
  have hcauchy := cauchySeq_smoothScalarDirichletChartPullback q α hΩ hΩc hΩs hf
    φ hφ hφc hφs (fun j => (hε j).le) hεt herr
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfLp : MemLp f 2 volume := by
    change eLpNorm f 2 volume < ⊤
    rw [← eLpNorm_restrict_eq_of_support_subset hfm.aestronglyMeasurable
      ((subset_tsupport f).trans hfs)]
    exact hf.memLp
  have hpb : MemLp (chartPullback I_hs α f) 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q) := by
    change eLpNorm (chartPullback I_hs α f) 2
        (riemannianVolumeMeasure (I := I_hs) (M := M) q) < ⊤
    exact (hLp f hfm (hfs.trans subset_closure)).trans_lt
      (ENNReal.mul_lt_top (by simp) hfLp)
  let F := hpb.toLp (chartPullback I_hs α f)
  have hLpt : Tendsto (fun j => smoothToLpDirichlet q (v j)) atTop (𝓝 F) := by
    apply Metric.tendsto_atTop.mpr
    intro δ hδ
    have ht : Tendsto (fun j => D * ε j) atTop (𝓝 0) := by
      simpa only [mul_zero] using hεt.const_mul D
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
    refine ⟨N, ?_⟩
    intro j hj
    have hdiffs : tsupport (fun x => f x - φ j x) ⊆ Ω :=
      (tsupport_sub _ _).trans (union_subset hfs (hφs j))
    have hdiff := hLp (fun x => f x - φ j x) (hfm.sub (hφ j).continuous.measurable)
      (hdiffs.trans subset_closure)
    have hE : eLpNorm (fun x => f x - φ j x) 2 volume ≤ ENNReal.ofReal (ε j) := by
      change eLpNorm (f - φ j) 2 volume ≤ ENNReal.ofReal (ε j)
      rw [← eLpNorm_restrict_eq_of_support_subset
        (hfm.sub (hφ j).continuous.measurable).aestronglyMeasurable
        ((subset_tsupport _).trans hdiffs)]
      exact (eLpNorm_le_wkpNorm 1 2 Ω _).trans (herr j)
    have hEt := hdiff.trans (mul_le_mul' le_rfl hE)
    have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) hEt
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_ofReal (hε j).le] at hR
    have heq : chartPullback I_hs α (fun x => f x - φ j x) =
        chartPullback I_hs α f - (v j).toFun := by
      funext x
      change chartPullback I_hs α (fun z => f z - φ j z) x =
        chartPullback I_hs α f x - chartPullback I_hs α (φ j) x
      simp only [chartPullback]
      split_ifs <;> simp
    have hdist : dist (smoothToLpDirichlet q (v j)) F ≤ D * ε j := by
      rw [dist_comm, dist_eq_norm]
      change ‖hpb.toLp (chartPullback I_hs α f) - (v j).memLp_two.toLp (v j).toFun‖ ≤ _
      rw [← MemLp.toLp_sub, Lp.norm_toLp, ← heq]
      exact hR
    exact hdist.trans_lt (hN j hj)
  have hweq : H1ComplDirichletToLp q w = F := by
    apply tendsto_nhds_unique _ hLpt
    simpa only [Function.comp_def, H1ComplDirichletToLp_smoothToH1ComplDirichlet] using
      (H1ComplDirichletToLp q).continuous.tendsto w |>.comp hw
  refine ⟨w, ?_, ?_⟩
  · rw [hweq]
    exact hpb.coeFn_toLp
  · have hn (j : ℕ) : ‖smoothToH1ComplDirichlet q (v j)‖ ≤
        C * ((iteratedWeakSobolevNorm 1 2 f Ω).toReal + ε j) := by
      have ht := wkpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ hf
        ((hφW j).sub (by norm_num) hΩ hf)
      simp only [add_sub_cancel] at ht
      rw [wkpNorm_sub_comm (by norm_num) hΩ (hφW j) hf] at ht
      have he := ht.trans (add_le_add le_rfl (herr j))
      have hr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(wkpNorm_lt_top_of_memWkp hf).ne, by simp⟩) he
      rw [ENNReal.toReal_add (wkpNorm_lt_top_of_memWkp hf).ne (by simp),
        ENNReal.toReal_ofReal (hε j).le] at hr
      have hb := hbound hΩ (φ j) (hφ j) (hφc j) ((hφs j).trans subset_closure) (hφs j)
      change ‖((v j : SmoothScalarDirichlet q) : UniformSpace.Completion (SmoothScalarDirichlet q))‖ ≤ _
      rw [UniformSpace.Completion.norm_coe]
      exact hb.trans (mul_le_mul_of_nonneg_left hr hC)
    have hright : Tendsto (fun j => C * ((iteratedWeakSobolevNorm 1 2 f Ω).toReal + ε j))
        atTop (𝓝 (C * (iteratedWeakSobolevNorm 1 2 f Ω).toReal)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add hεt).const_mul C
    exact le_of_tendsto_of_tendsto' (continuous_norm.tendsto w |>.comp hw) hright hn

theorem exists_h1ComplDirichlet_chartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuStd → ℝ), MemWkp 1 2 f Ω →
      tsupport f ⊆ Ω → ∃ w : H1ComplDirichlet q,
        (H1ComplDirichletToLp q w : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
          chartPullback I_hs α f ∧
        ‖w‖ ≤ C * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_h1ComplDirichlet_chartPullback_of_measurable q α hΩ hΩc hΩs
  refine ⟨C, hC, ?_⟩
  intro f hf hfs
  let g := (tsupport f).indicator (hf.memLp.aestronglyMeasurable.mk f)
  have hgm : Measurable g :=
    hf.memLp.aestronglyMeasurable.measurable_mk.indicator
      (isClosed_tsupport f).measurableSet
  have hgsub : tsupport g ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro x hx
    by_contra hxs
    exact hx (indicator_of_notMem hxs _)
  have hgs := hgsub.trans hfs
  have hfgΩ : f =ᵐ[volume.restrict Ω] g := by
    filter_upwards [hf.memLp.aestronglyMeasurable.ae_eq_mk] with x hx
    by_cases hxs : x ∈ tsupport f
    · simpa only [g, indicator_of_mem hxs] using hx
    · change f x = (tsupport f).indicator (hf.memLp.aestronglyMeasurable.mk f) x
      rw [indicator_of_notMem hxs]
      exact image_eq_zero_of_notMem_tsupport hxs
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hfgΩ] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact hx hxΩ
    · rw [image_eq_zero_of_notMem_tsupport (fun hs => hxΩ (hfs hs)),
        image_eq_zero_of_notMem_tsupport (fun hs => hxΩ (hgs hs))]
  have hg : MemWkp 1 2 g Ω := (MemWkp_congr_ae (by norm_num) hΩ hfgΩ).mp hf
  obtain ⟨w, hw, hn⟩ := hbound g hgm hg hgs
  refine ⟨w, hw.trans (chartPullback_ae_eq_of_ae_eq q α hfg).symm, ?_⟩
  rw [wkpNorm_congr_ae (by norm_num) hΩ hfgΩ]
  exact hn

def h1ComplDirichletChartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω) : H1ComplDirichlet q :=
  ((exists_h1ComplDirichlet_chartPullback q α hΩ hΩc hΩs).choose_spec.2 f hf hfs).choose

theorem h1ComplDirichletChartPullback_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω) :
    (H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs) : M → ℝ)
      =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q] chartPullback I_hs α f :=
  ((exists_h1ComplDirichlet_chartPullback q α hΩ hΩc hΩs).choose_spec.2 f hf hfs).choose_spec.1

theorem exists_norm_h1ComplDirichletChartPullback_le_wkpNorm
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuStd → ℝ) (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω),
      ‖h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs‖ ≤
        C * (iteratedWeakSobolevNorm 1 2 f Ω).toReal := by
  let h := exists_h1ComplDirichlet_chartPullback q α hΩ hΩc hΩs
  exact ⟨h.choose, h.choose_spec.1, fun f hf hfs => (h.choose_spec.2 f hf hfs).choose_spec.2⟩

theorem eq_h1ComplDirichletChartPullback_of_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω)
    {w : H1ComplDirichlet q}
    (hw : (H1ComplDirichletToLp q w : M → ℝ)
      =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q] chartPullback I_hs α f) :
    w = h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs := by
  apply H1ComplDirichletToLp_injective q
  apply Lp.ext
  exact hw.trans (h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs).symm

theorem h1ComplDirichletChartPullback_add
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f g : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω)
    (hg : MemWkp 1 2 g Ω) (hgs : tsupport g ⊆ Ω) :
    h1ComplDirichletChartPullback q α hΩ hΩc hΩs (hf.add (by norm_num) hΩ hg)
      ((tsupport_add f g).trans (union_subset hfs hgs)) =
      h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs +
        h1ComplDirichletChartPullback q α hΩ hΩc hΩs hg hgs := by
  symm
  apply eq_h1ComplDirichletChartPullback_of_coeFn
  rw [map_add]
  filter_upwards [Lp.coeFn_add
    (H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs))
    (H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hg hgs)),
    h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs,
    h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hg hgs] with x hx hfx hgx
  rw [hx, Pi.add_apply, hfx, hgx, chartPullback_add]

theorem h1ComplDirichletChartPullback_sub
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f g : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω)
    (hg : MemWkp 1 2 g Ω) (hgs : tsupport g ⊆ Ω) :
    h1ComplDirichletChartPullback q α hΩ hΩc hΩs (hf.sub (by norm_num) hΩ hg)
      ((tsupport_sub f g).trans (union_subset hfs hgs)) =
      h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs -
        h1ComplDirichletChartPullback q α hΩ hΩc hΩs hg hgs := by
  symm
  apply eq_h1ComplDirichletChartPullback_of_coeFn
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub
    (H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs))
    (H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hg hgs)),
    h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs,
    h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hg hgs] with x hx hfx hgx
  rw [hx, Pi.sub_apply, hfx, hgx]
  simp only [chartPullback]
  split_ifs <;> simp

theorem h1ComplDirichletChartPullback_smul
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (c : ℝ) {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω) :
    h1ComplDirichletChartPullback q α hΩ hΩc hΩs (hf.const_smul (by norm_num) hΩ c)
      ((tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hfs) =
      c • h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs := by
  symm
  apply eq_h1ComplDirichletChartPullback_of_coeFn
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c
    (H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs)),
    h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs] with x hx hfx
  rw [hx, Pi.smul_apply, hfx, chartPullback_const_smul]
  rfl

theorem h1ComplDirichletChartPullback_eq_smoothToH1ComplDirichlet
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    h1ComplDirichletChartPullback q α hΩ hΩc hΩs
      (MemWkp_of_smooth_compactSupport hΩ hf hfc hfs (by norm_num) 1) hfs =
      smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α hf hfc
        (hfs.trans (subset_closure.trans hΩs))) := by
  symm
  apply eq_h1ComplDirichletChartPullback_of_coeFn
  rw [H1ComplDirichletToLp_smoothToH1ComplDirichlet]
  exact (smoothScalarDirichletChartPullback q α hf hfc
    (hfs.trans (subset_closure.trans hΩs))).memLp_two.coeFn_toLp

theorem chartInverse_h1ComplDirichletChartPullback_coeFn
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω) :
    (fun z => H1ComplDirichletToLp q (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume.restrict Ω] f := by
  exact ae_chartInverse_eq_of_chartPullback q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset))
    (h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs)


theorem dirichletLocalWeakPartialLp_eq_ae_of_coeFn_eq_chartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : H1ComplDirichlet q) {f : EuStd → ℝ}
    (hv : (H1ComplDirichletToLp q v : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
      chartPullback I_hs α f)
    (j : Fin (Module.finrank ℝ EuN)) {g : EuStd → ℝ}
    (hg : LocallyIntegrable g (volume.restrict Ω))
    (hweak : DeGiorgi.HasWeakPartialDeriv j g f Ω) :
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v : EuStd → ℝ)
      =ᵐ[volume.restrict Ω] g := by
  have hval : (fun z => H1ComplDirichletToLp q v
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[
      volume.restrict Ω] f := by
    exact ae_chartInverse_eq_of_chartPullback q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) hv
  have hvweak : DeGiorgi.HasWeakPartialDeriv j
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v) f Ω := by
    intro ψ hψ hψc hψs
    have hw := hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v
      ψ hψ hψc hψs
    rw [← hw]
    apply integral_congr_ae
    filter_upwards [hval] with z hz
    rw [hz]
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ hvweak hweak
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hg


theorem dirichletLocalWeakPartialLp_h1ComplDirichletChartPullback_eq_ae
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω)
    (i : Fin (Module.finrank ℝ EuN)) {v : EuStd → ℝ}
    (hv : LocallyIntegrable v (volume.restrict Ω))
    (hweak : DeGiorgi.HasWeakPartialDeriv i v f Ω) :
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i
      (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs) : EuStd → ℝ)
      =ᵐ[volume.restrict Ω] v := by
  let w := h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs
  have hval := chartInverse_h1ComplDirichletChartPullback_coeFn q α hΩ hΩc hΩs hf hfs
  have hw : DeGiorgi.HasWeakPartialDeriv i
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i w) f Ω := by
    intro ψ hψ hψc hψs
    have hw := hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i w ψ hψ hψc hψs
    rw [← hw]
    apply integral_congr_ae
    filter_upwards [hval] with z hz
    rw [hz]
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ hw hweak
    (Lp.memLp _ |>.locallyIntegrable (by norm_num)) hv

theorem tendsto_h1ComplDirichletChartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {Z : Type*} {l : Filter Z} {f : Z → EuStd → ℝ} {g : EuStd → ℝ}
    (hf : ∀ z, MemWkp 1 2 (f z) Ω) (hfs : ∀ z, tsupport (f z) ⊆ Ω)
    (hg : MemWkp 1 2 g Ω) (hgs : tsupport g ⊆ Ω)
    (hfg : Tendsto (fun z => iteratedWeakSobolevNorm 1 2 (fun x => f z x - g x) Ω)
      l (𝓝 0)) :
    Tendsto (fun z => h1ComplDirichletChartPullback q α hΩ hΩc hΩs (hf z) (hfs z)) l
      (𝓝 (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hg hgs)) := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_h1ComplDirichletChartPullback_le_wkpNorm q α hΩ hΩc hΩs
  have ht : Tendsto (fun z => C * (iteratedWeakSobolevNorm 1 2
      (fun x => f z x - g x) Ω).toReal) l (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_apply] using
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hfg).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro z
  rw [← h1ComplDirichletChartPullback_sub q α hΩ hΩc hΩs (hf z) (hfs z) hg hgs]
  exact hbound _ ((hf z).sub (by norm_num) hΩ hg)
    ((tsupport_sub _ _).trans (union_subset (hfs z) hgs))

theorem exists_smooth_tendsto_h1ComplDirichletChartPullback
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {f : EuStd → ℝ} (hf : MemWkp 1 2 f Ω) (hfs : tsupport f ⊆ Ω) :
    ∃ (φ : ℕ → EuStd → ℝ) (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
      (hφc : ∀ j, HasCompactSupport (φ j)) (hφs : ∀ j, tsupport (φ j) ⊆ Ω),
      Tendsto (fun j => iteratedWeakSobolevNorm 1 2 (fun x => f x - φ j x) Ω)
        atTop (𝓝 0) ∧
      Tendsto (fun j => smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α
        (hφ j) (hφc j) ((hφs j).trans (subset_closure.trans hΩs)))) atTop
        (𝓝 (h1ComplDirichletChartPullback q α hΩ hΩc hΩs hf hfs)) := by
  have hfc : HasCompactSupport f :=
    hΩc.of_isClosed_subset (isClosed_tsupport _) (hfs.trans subset_closure)
  let ε := fun j : ℕ => (1 : ℝ) / (j + 1)
  have hε : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφc hφs herr using fun j =>
    hf.exists_smooth_compactSupport_approx hΩ 1 2 (by norm_num) (by norm_num) hfc hfs (ε j) (hε j)
  have hφW : ∀ j, MemWkp 1 2 (φ j) Ω := fun j =>
    MemWkp_of_smooth_compactSupport hΩ (hφ j) (hφc j) (hφs j) (by norm_num) 1
  have hnorm : Tendsto (fun j => iteratedWeakSobolevNorm 1 2 (fun x => f x - φ j x) Ω)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hεt)
      (fun _ => zero_le) herr
  refine ⟨φ, hφ, hφc, hφs, hnorm, ?_⟩
  have hcomm (j : ℕ) : iteratedWeakSobolevNorm 1 2 (fun x => φ j x - f x) Ω =
      iteratedWeakSobolevNorm 1 2 (fun x => f x - φ j x) Ω := by
    simpa only [neg_one_mul, neg_sub, enorm_neg, enorm_one, one_mul] using
      wkpNorm_const_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ
        (hf.sub (by norm_num) hΩ (hφW j)) (-1)
  have ht := tendsto_h1ComplDirichletChartPullback q α hΩ hΩc hΩs hφW hφs hf hfs
    (by simpa only [hcomm] using hnorm)
  have heq (j : ℕ) : h1ComplDirichletChartPullback q α hΩ hΩc hΩs (hφW j) (hφs j) =
      smoothToH1ComplDirichlet q (smoothScalarDirichletChartPullback q α
        (hφ j) (hφc j) ((hφs j).trans (subset_closure.trans hΩs))) :=
    h1ComplDirichletChartPullback_eq_smoothToH1ComplDirichlet q α hΩ hΩc hΩs
      (hφ j) (hφc j) (hφs j)
  simpa only [heq] using ht


open DifferentialGeometry.Analysis.Sobolev.Euclidean
theorem dirichletLocalWeakPartialLp_eq_ae_of_chartPullback_mul
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : H1ComplDirichlet q) {P H η : EuStd → ℝ}
    (hv : (H1ComplDirichletToLp q v : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
      chartPullback I_hs α (fun z => η z * P z))
    (hP : MemLp P 2 (volume.restrict Ω)) (hH : MemLp H 2 (volume.restrict Ω))
    (j : Fin (Module.finrank ℝ EuN))
    (hweak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ EuN) j H P Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j v : EuStd → ℝ) =ᵐ[volume.restrict Ω]
      (fun z => η z * H z + fderiv ℝ η z (EuclideanSpace.single j 1) * P z) := by
  have hP' : LocallyIntegrable P (volume.restrict Ω) := hP.locallyIntegrable (by norm_num)
  have hH' : LocallyIntegrable H (volume.restrict Ω) := hH.locallyIntegrable (by norm_num)
  have hpj : DeGiorgi.HasWeakPartialDeriv j H P Ω := hweak
  have hmul := hpj.mul_smooth hΩ hη hP' hH'
  have hloc : LocallyIntegrable
      (fun z => η z * H z + fderiv ℝ η z (EuclideanSpace.single j 1) * P z)
      (volume.restrict Ω) := by
    have hηm : MemLp η ∞ (volume.restrict Ω) :=
      (hη.continuous.memLp_of_hasCompactSupport hηc).restrict Ω
    have hdη : MemLp (fun z => fderiv ℝ η z (EuclideanSpace.single j 1)) ∞
        (volume.restrict Ω) :=
      ((hη.continuous_fderiv (by simp)).clm_apply continuous_const
        |>.memLp_of_hasCompactSupport (hηc.fderiv_apply (𝕜 := ℝ)
          (EuclideanSpace.single j 1)) : MemLp _ ∞ volume).restrict Ω
    have hG : MemLp (fun z => η z * H z + fderiv ℝ η z (EuclideanSpace.single j 1) * P z) 2 (volume.restrict Ω) :=
      (hηm.fun_mul hH).add (hdη.fun_mul hP)
    exact hG.locallyIntegrable (by norm_num)
  exact dirichletLocalWeakPartialLp_eq_ae_of_coeFn_eq_chartPullback q α hΩ hΩc hΩs v hv j hloc hmul


theorem dirichletLocalWeakPartialLp_restrict_ae
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hsub : Ω₀ ⊆ Ω) (k : Fin (Module.finrank ℝ EuN)) (u : H1ComplDirichlet q) :
    (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
      dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k u := by
  have ho := DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub
    (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u)
  have hi := hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k u
  have hLo := ((Lp.memLp (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u)).mono_measure
    (Measure.restrict_mono hsub le_rfl)).locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hLi := (Lp.memLp (dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k u)).locallyIntegrable
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀ ho hi hLo hLi

theorem dirichletLocalWeakPartialLp_eq_ae_of_chartPullback_mul_localWeakPartial
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hsub : Ω₀ ⊆ Ω) (u v : H1ComplDirichlet q)
    (k j : Fin (Module.finrank ℝ EuN)) {H η : EuStd → ℝ}
    (hv : (H1ComplDirichletToLp q v : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
      chartPullback I_hs α
        (fun z => η z * dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s k u z))
    (hH : MemLp H 2 (volume.restrict Ω₀))
    (hweak : DeGiorgi.HasWeakPartialDeriv j H
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u) Ω₀)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η) :
    (dirichletLocalWeakPartialLp q α hΩ₀ hΩ₀c hΩ₀s j v : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
      (fun z => η z * H z + fderiv ℝ η z (EuclideanSpace.single j 1) *
        dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k u z) := by
  have hgrad := dirichletLocalWeakPartialLp_restrict_ae q α hΩ hΩc hΩs hΩ₀ hΩ₀c hΩ₀s hsub k u
  have hw := hasWeakPartialDeriv_congr_ae hΩ₀ j hgrad hweak
  have heq := dirichletLocalWeakPartialLp_eq_ae_of_chartPullback_mul q α hΩ₀ hΩ₀c hΩ₀s v hv
    (Lp.memLp _) hH j hw hη hηc
  apply heq.trans
  filter_upwards [hgrad] with z hz
  exact congrArg (fun p : ℝ => η z * H z + fderiv ℝ η z (EuclideanSpace.single j 1) * p) hz.symm

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletWeakChartPullback.lean ======
