-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/ZeroExtension.lean, DifferentialGeometry/Analysis/Sobolev/Tools/CutoffDiffQuotLp.lean, DifferentialGeometry/Analysis/Sobolev/Chart/ChartDensityCutoff.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergIntegration.lean, DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/SourceBounds.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergSource.lean, DifferentialGeometry/Analysis/Sobolev/Tools/RestrictedDiffQuotLp.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergSourceIntegral.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.Holder
import Submission.DG.Analysis.Integration.Lp.Product
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.Sobolev
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletWeakChartPullback
import Submission.DG.Analysis.Sobolev.Euclidean.Density
import Submission.DG.Analysis.Calculus.ContDiff.Support
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletNirenbergOperator
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.Integration
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletSmoothMul
import Submission.DG.Analysis.Sobolev.Nirenberg.TestFunction.WeakDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/ZeroExtension.lean ======
section


noncomputable section

open Filter Set
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E 𝕜 : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
  {μ : Measure α} {p : ℝ≥0∞} {s : Set α}

def zeroExtend (hs : MeasurableSet s) (u : Lp E p (μ.restrict s)) : Lp E p μ :=
  ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp u)).toLp _

theorem coeFn_zeroExtend (hs : MeasurableSet s) (u : Lp E p (μ.restrict s)) :
    zeroExtend hs u =ᵐ[μ] s.indicator u := MemLp.coeFn_toLp _

@[simp] theorem norm_zeroExtend (hs : MeasurableSet s) (u : Lp E p (μ.restrict s)) :
    ‖zeroExtend hs u‖ = ‖u‖ := by
  rw [zeroExtend, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  rfl

theorem zeroExtend_add (hs : MeasurableSet s) (u v : Lp E p (μ.restrict s)) :
    zeroExtend hs (u + v) = zeroExtend hs u + zeroExtend hs v := by
  apply Lp.ext
  have hadd : s.indicator (fun x => (u + v) x) =ᵐ[μ] s.indicator (fun x => u x + v x) := by
    have hh := Lp.coeFn_add u v
    rw [EventuallyEq, ae_restrict_iff' hs] at hh
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ s
    · simp only [indicator_of_mem hxs, hx hxs, Pi.add_apply]
    · simp only [indicator_of_notMem hxs]
  filter_upwards [coeFn_zeroExtend hs (u + v), coeFn_zeroExtend hs u, coeFn_zeroExtend hs v,
    Lp.coeFn_add (zeroExtend hs u) (zeroExtend hs v), hadd] with x ha hu hv hvv haddx
  rw [ha, haddx, hvv, Pi.add_apply, hu, hv]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs]
  · simp only [indicator_of_notMem hxs, add_zero]

theorem zeroExtend_smul (hs : MeasurableSet s) (c : 𝕜) (u : Lp E p (μ.restrict s)) :
    zeroExtend hs (c • u) = c • zeroExtend hs u := by
  apply Lp.ext
  have hsm : s.indicator (fun x => (c • u) x) =ᵐ[μ] s.indicator (fun x => c • u x) := by
    have hh := Lp.coeFn_smul c u
    rw [EventuallyEq, ae_restrict_iff' hs] at hh
    filter_upwards [hh] with x hx
    by_cases hxs : x ∈ s
    · simp only [indicator_of_mem hxs, hx hxs, Pi.smul_apply]
    · simp only [indicator_of_notMem hxs]
  filter_upwards [coeFn_zeroExtend hs (c • u), coeFn_zeroExtend hs u,
    Lp.coeFn_smul c (zeroExtend hs u), hsm] with x ha hu hv hsmx
  rw [ha, hsmx, hv, Pi.smul_apply, hu]
  by_cases hxs : x ∈ s
  · simp only [indicator_of_mem hxs]
  · simp only [indicator_of_notMem hxs, smul_zero]

variable [Fact (1 ≤ p)]

def zeroExtendₗᵢ (hs : MeasurableSet s) : Lp E p (μ.restrict s) →ₗᵢ[𝕜] Lp E p μ where
  toFun := zeroExtend hs
  map_add' := zeroExtend_add hs
  map_smul' := zeroExtend_smul hs
  norm_map' := norm_zeroExtend hs

end MeasureTheory.Lp
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/ZeroExtension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/CutoffDiffQuotLp.lean ======
section


noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def cutoffDiffQuotLp {Ω : Set E} (hΩ : MeasurableSet Ω)
    {η : E → ℝ} (hη : MemLp η ∞ volume) (k : Fin d) (h : ℝ) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  let T := (Lp.compMeasurePreservingₗᵢ ℝ (fun x : E => x + h • EuclideanSpace.single k 1)
    (measurePreserving_add_right volume _)).toContinuousLinearMap
  let D := h⁻¹ • (T - ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure E)))
  ((ContinuousLinearMap.mul ℝ ℝ).holderL volume ∞ 2 2 (hη.toLp η)).comp
    (D.comp (Lp.zeroExtendₗᵢ (𝕜 := ℝ) hΩ).toContinuousLinearMap)

theorem cutoffDiffQuotLp_coeFn {Ω : Set E} (hΩ : MeasurableSet Ω)
    {η : E → ℝ} (hη : MemLp η ∞ volume) (k : Fin d) (h : ℝ)
    (hroom : cthickening |h| (tsupport η) ⊆ Ω) (u : Lp ℝ 2 (volume.restrict Ω)) :
    cutoffDiffQuotLp hΩ hη k h u =ᵐ[volume] fun x => η x * diffQuot k h u x := by
  let U := Lp.zeroExtend hΩ u
  let T := Lp.compMeasurePreserving (fun x : E => x + h • EuclideanSpace.single k 1)
    (measurePreserving_add_right volume _) U
  let Q := h⁻¹ • (T - U)
  have htranslate : T =ᵐ[volume] fun x => U (x + h • EuclideanSpace.single k 1) :=
    Lp.coeFn_compMeasurePreserving U (measurePreserving_add_right volume _)
  have hU := Lp.coeFn_zeroExtend hΩ u
  have hshift := (measurePreserving_add_right volume (h • EuclideanSpace.single k (1 : ℝ))).quasiMeasurePreserving.ae hU
  have hQ : Q =ᵐ[volume] fun x => h⁻¹ * (Ω.indicator u (x + h • EuclideanSpace.single k 1) - Ω.indicator u x) := by
    filter_upwards [Lp.coeFn_smul h⁻¹ (T - U), Lp.coeFn_sub T U, htranslate, hU, hshift]
      with x hs hsub ht hu hh
    rw [hs, Pi.smul_apply, hsub, Pi.sub_apply, ht, hu, hh, smul_eq_mul]
  have hholder := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hη.toLp η) Q
  change (cutoffDiffQuotLp hΩ hη k h u) =ᵐ[volume] _
  filter_upwards [hholder, hQ, hη.coeFn_toLp] with x hm hq hηx
  change (ContinuousLinearMap.mul ℝ ℝ).holder 2 (hη.toLp η) Q x = _
  rw [hm, ContinuousLinearMap.mul_apply', hηx, hq]
  by_cases hh : h = 0
  · simp [hh]
  by_cases hx : η x = 0
  · simp only [hx, zero_mul]
  have hxs : x ∈ tsupport η := subset_tsupport η hx
  have hxΩ : x ∈ Ω := hroom (self_subset_cthickening _ hxs)
  have hsΩ : x + h • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
    apply hroom
    apply closedBall_subset_cthickening hxs |h|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  rw [indicator_of_mem hxΩ, indicator_of_mem hsΩ, diffQuot_apply_of_ne k hh]
  ring


theorem integral_sq_cutoffDiffQuotLp {Ω : Set E} (hΩ : MeasurableSet Ω)
    {η : E → ℝ} (hη : MemLp η ∞ volume) (k : Fin d) (h : ℝ)
    (hroom : cthickening |h| (tsupport η) ⊆ Ω) (u : Lp ℝ 2 (volume.restrict Ω)) :
    (∫ x, (η x * diffQuot k h u x) ^ 2) = ‖cutoffDiffQuotLp hΩ hη k h u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffDiffQuotLp_coeFn hΩ hη k h hroom u] with x hx
  simp only [Real.inner_apply, hx, pow_two]

theorem integrable_integral_sq_cutoff_diffQuot_comp
    {Z Y : Type*} [MeasurableSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure Z} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {η : E → ℝ} (hη : MemLp η ∞ volume) (k : Fin d) (h : ℝ)
    (hroom : cthickening |h| (tsupport η) ⊆ Ω)
    (A : Y →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) {u : Z → Y} (hu : MemLp u 2 μ) :
    Integrable (fun t => ∫ x, (η x * diffQuot k h (A (u t)) x) ^ 2) μ := by
  let hc := (cutoffDiffQuotLp hΩ hη k h).comp A
  have hmem := hu.continuousLinearMap_comp hc
  have hi := hmem.norm.integrable_sq
  apply hi.congr
  filter_upwards [] with t
  change ‖cutoffDiffQuotLp hΩ hη k h (A (u t))‖ ^ 2 = _
  exact (integral_sq_cutoffDiffQuotLp hΩ hη k h hroom (A (u t))).symm


theorem cutoff_diffQuot_congr_ae_local {Ω : Set E} (hΩ : MeasurableSet Ω)
    (k : Fin d) (h : ℝ) (η : E → ℝ)
    (hroom : cthickening |h| (tsupport η) ⊆ Ω) {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict Ω] v) :
    (fun x => η x * diffQuot k h u x) =ᵐ[volume] fun x => η x * diffQuot k h v x := by
  have hind : Ω.indicator u =ᵐ[volume] Ω.indicator v := by
    rw [EventuallyEq, ae_restrict_iff' hΩ] at huv
    filter_upwards [huv] with x hx
    by_cases hxΩ : x ∈ Ω
    · simp only [indicator_of_mem hxΩ, hx hxΩ]
    · simp only [indicator_of_notMem hxΩ]
  have hs := (measurePreserving_add_right volume
    (h • EuclideanSpace.single k (1 : ℝ))).quasiMeasurePreserving.ae_eq_comp hind
  filter_upwards [hind, hs] with x hx hsx
  by_cases hηx : η x = 0
  · simp only [hηx, zero_mul]
  have hxs : x ∈ tsupport η := subset_tsupport η hηx
  have hxΩ : x ∈ Ω := hroom (self_subset_cthickening _ hxs)
  have hsΩ : x + h • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
    apply hroom
    apply closedBall_subset_cthickening hxs |h|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  simp only [indicator_of_mem hxΩ] at hx
  change Ω.indicator u (x + h • EuclideanSpace.single k 1) =
    Ω.indicator v (x + h • EuclideanSpace.single k 1) at hsx
  simp only [indicator_of_mem hsΩ] at hsx
  simp only [diffQuot, hx, hsx]

theorem integral_sq_cutoff_diffQuot_uncurry_compLpL
    {Z Y : Type*} [MeasurableSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure Z} {Ω : Set E} (hΩ : MeasurableSet Ω)
    (A : Y →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) (u : Lp Y 2 μ)
    (η : E → ℝ) (k : Fin d) (h : ℝ)
    (hroom : cthickening |h| (tsupport η) ⊆ Ω) :
    (∫ t, (∫ x, (η x * diffQuot k h
      (fun y => Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (A.compLpL 2 μ u) (t, y)) x)^2) ∂μ) =
      ∫ t, (∫ x, (η x * diffQuot k h (A (u t)) x)^2) ∂μ := by
  apply integral_congr_ae
  filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) A u]
    with t ht
  exact integral_congr_ae ((cutoff_diffQuot_congr_ae_local hΩ k h η hroom ht).fun_comp (· ^ 2))

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/CutoffDiffQuotLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Chart/ChartDensityCutoff.lean ======
section


noncomputable section

open MeasureTheory Set Manifold Metric
open scoped ENNReal ContDiff Manifold

namespace DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_smoothMap_mul_chartDensity_eq_one
    (q : SmoothRiemannianMetric I M) (α : M) {Ω K : Set EuStd}
    (hΩ : IsOpen Ω) (hΩs : Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    (hK : IsCompact K) (hKs : K ⊆ Ω) :
    ∃ φ : C^∞⟮I, M; ℝ⟯,
      tsupport (φ : M → ℝ) ⊆ (extChartAt I α).symm '' ((toEuclidean (E := E)).symm '' Ω) ∧
      ∀ z ∈ K, chartDensity (I := I) q α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) *
          φ ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) = 1 := by
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    exists_smooth_cutoff_with_neighborhood hK hΩ hKs
  let e := toEuclidean (E := E)
  let ρ := fun z => chartDensityOnE (I := I) q α (e.symm z)
  let ψ := fun z => χ z / ρ z
  have hy {z : EuStd} (hz : z ∈ Ω) : e.symm z ∈ (extChartAt I α).target := by
    obtain ⟨y, hy, he⟩ := hΩs hz
    subst z
    exact interior_subset (by simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hy)
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ Ω :=
    (chartDensityOnE_contDiffOn (I := I) q α).comp e.symm.contDiff.contDiffOn (fun _ hz => hy hz)
  have hρpos {z : EuStd} (hz : z ∈ Ω) : 0 < ρ z := by
    apply chartDensity_pos (I := I) q α
    rw [trivializationAt_baseSet_eq_chartAt_source, ← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I α).map_target (hy hz)
  have hψχ : tsupport ψ ⊆ tsupport χ := by
    simpa only [ψ, div_eq_mul_inv] using (tsupport_mul_subset_left (f := χ) (g := fun z => (ρ z)⁻¹))
  have hψs : tsupport ψ ⊆ Ω := hψχ.trans hχs
  have hψc : HasCompactSupport ψ := hχc.of_isClosed_subset (isClosed_tsupport _) hψχ
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    (hχ.contDiffOn.div hρ (fun _ hz => ne_of_gt (hρpos hz))).contDiff_of_tsupport_subset hΩ hψs
  let φ : C^∞⟮I, M; ℝ⟯ := ⟨chartPullback I α ψ,
    chartPullback_contMDiff α hψ hψc (hψs.trans (hΩs.trans (image_mono interior_subset)))⟩
  refine ⟨φ, (tsupport_chartPullback_subset α hψc
    (hψs.trans (hΩs.trans (image_mono interior_subset)))).trans (image_mono (image_mono hψs)), ?_⟩
  intro z hz
  have ht := hy (hKs hz)
  have hs := (extChartAt I α).map_target ht
  rw [extChartAt_source] at hs
  change ρ z * chartPullback I α ψ ((extChartAt I α).symm (e.symm z)) = 1
  rw [chartPullback_apply_of_mem α ψ hs, (extChartAt I α).right_inv ht,
    ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [ψ]
  rw [hχone z (self_subset_cthickening _ hz)]
  exact mul_one_div_cancel (ne_of_gt (hρpos (hKs hz)))

end DifferentialGeometry.Analysis.Sobolev.Chart
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Chart/ChartDensityCutoff.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergIntegration.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Integral.Measure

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

open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.Chart


theorem integral_mul_smoothMul_dirichletNirenbergTest_eq_integral_chart
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    (u : M → ℝ) (hu : Measurable u) (v : H1ComplDirichlet q) :
    let e := toEuclidean (E := EuN)
    let x := fun z => (extChartAt I_hs α).symm (e.symm z)
    (∫ y, u y *
      H1ComplDirichletToLp q (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v)) y
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) q)) =
      ∫ z, chartDensity (I := I_hs) q α (x z) * u (x z) * φ (x z) *
        nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q v (x z)) z := by
  intro e x
  let R := chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q v)
  let f := nirenbergTestFunction k h η (R : EuStd → ℝ)
  have hf : Measurable f :=
    DifferentialGeometry.Analysis.Sobolev.measurable_diffQuot k (-h)
      ((hη.continuous.measurable.pow_const 2).mul
        (DifferentialGeometry.Analysis.Sobolev.measurable_diffQuot k h (Lp.stronglyMeasurable R).measurable))
  have hfs : Function.support f ⊆ chartTargetEuclid (I := I_hs) α :=
    (subset_tsupport f).trans ((nirenbergTestFunction_tsupport_subset_cthickening k h η R).trans
      (hηs.trans (subset_closure.trans (hΩs.trans (image_mono interior_subset)))))
  have htest : f =ᵐ[volume]
      nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q v (x z)) :=
    nirenbergTestFunction_congr_ae_local hΩ.measurableSet k h η hηs
      (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q v))
  have hvalue : (H1ComplDirichletToLp q
      (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v) : M → ℝ) =ᵐ[
        riemannianVolumeMeasure (I := I_hs) (M := M) q] chartPullback I_hs α f :=
    (dirichletNirenbergTest_coeFn q α hΩ hΩc hΩs hη hηc k h hηs v).trans
      (chartPullback_ae_eq_of_ae_eq q α htest.symm)
  rw [H1ComplDirichletToLp_smoothMulH1ComplDirichlet]
  calc
    _ = ∫ y, (u y * φ y) * chartPullback I_hs α f y
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) q) := by
      apply integral_congr_ae
      filter_upwards [hvalue, smoothMulLp_apply_coeFn q φ (H1ComplDirichletToLp q
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v))] with y hy hm
      rw [hm, hy]
      ring
    _ = ∫ z, chartDensity (I := I_hs) q α (x z) * (u (x z) * φ (x z)) * f z :=
      integral_mul_chartPullback_eq_integral_euclidean q α
        (hu.mul φ.contMDiff.continuous.measurable) hf hfs
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [htest] with z hz
      rw [hz]
      ring

theorem integral_mul_dirichletNirenbergTest_eq_integral_chart
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    (u : M → ℝ) (hu : Measurable u) (v : H1ComplDirichlet q) :
    let e := toEuclidean (E := EuN)
    let x := fun z => (extChartAt I_hs α).symm (e.symm z)
    (∫ y, u y *
      H1ComplDirichletToLp q (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v) y
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) q)) =
      ∫ z, chartDensity (I := I_hs) q α (x z) * u (x z) *
        nirenbergTestFunction k h η (fun z => H1ComplDirichletToLp q v (x z)) z := by
  simpa only [smoothMulH1ComplDirichlet_one, ContinuousLinearMap.id_apply,
    ContMDiffMap.coe_one, Pi.one_apply, mul_one] using
    integral_mul_smoothMul_dirichletNirenbergTest_eq_integral_chart q α hΩ hΩc hΩs
      hη hηc 1 k h hηs u hu v

theorem integral_mul_smoothMul_dirichletNirenbergTest_eq_of_mul_chartDensity
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (φ : C^∞⟮I_hs, M; ℝ⟯) (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    (hφ : ∀ z ∈ Metric.cthickening |h| (tsupport η),
      chartDensity (I := I_hs) q α ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    (u v : H1ComplDirichlet q) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    (∫ y, H1ComplDirichletToLp q u y * H1ComplDirichletToLp q
      (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs v)) y
      ∂(riemannianVolumeMeasure (I := I_hs) (M := M) q)) =
      -∫ z, DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun z => H1ComplDirichletToLp q u (x z)) z *
        (η z ^ 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun z => H1ComplDirichletToLp q v (x z)) z) := by
  intro x
  let U := fun z => H1ComplDirichletToLp q u (x z)
  let V := fun z => H1ComplDirichletToLp q v (x z)
  let F := nirenbergTestFunction k h η V
  have hFs : tsupport F ⊆ Metric.cthickening |h| (tsupport η) :=
    nirenbergTestFunction_tsupport_subset_cthickening k h η V
  rw [integral_mul_smoothMul_dirichletNirenbergTest_eq_integral_chart q α hΩ hΩc hΩs
    hη hηc φ k h hηs (H1ComplDirichletToLp q u)
      (Lp.stronglyMeasurable _).measurable v]
  calc
    _ = ∫ z, U z * F z := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : F z = 0
      · change _ * F z = U z * F z
        rw [hz, mul_zero, mul_zero]
      · have hφz := hφ z (hFs (subset_tsupport F hz))
        change chartDensity q α (x z) * U z * φ (x z) * F z = U z * F z
        calc
          _ = (chartDensity q α (x z) * φ (x z)) * (U z * F z) := by ring
          _ = _ := by rw [hφz, one_mul]
    _ = ∫ z in Ω, U z * F z := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport (fun hs => hz (hηs (hFs hs))), mul_zero]
    _ = _ := integral_mul_nirenbergTestFunction_eq_local hΩ.measurableSet
      (memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs u).memLp
      (memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs v).memLp
      hη.continuous hηc k h hηs

theorem exists_smoothMap_integral_mul_dirichletNirenbergTest_eq
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (r : ℝ) (hηs : Metric.cthickening r (tsupport η) ⊆ Ω) :
    ∃ φ : C^∞⟮I_hs, M; ℝ⟯, ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
      (hh : |h| ≤ r) (u v : H1ComplDirichlet q),
      let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
      (∫ y, H1ComplDirichletToLp q u y * H1ComplDirichletToLp q
        (smoothMulH1ComplDirichlet q φ
          (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h
            ((Metric.cthickening_mono hh _).trans hηs) v)) y
        ∂(riemannianVolumeMeasure (I := I_hs) (M := M) q)) =
        -∫ z, DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun z => H1ComplDirichletToLp q u (x z)) z *
          (η z ^ 2 * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
            (fun z => H1ComplDirichletToLp q v (x z)) z) := by
  obtain ⟨φ, _, hφ⟩ := exists_smoothMap_mul_chartDensity_eq_one q α hΩ
    (subset_closure.trans hΩs) (hηc.cthickening (r := r)) hηs
  refine ⟨φ, ?_⟩
  intro k h hh u v
  exact integral_mul_smoothMul_dirichletNirenbergTest_eq_of_mul_chartDensity
    q α hΩ hΩc hΩs hη hηc φ k h ((Metric.cthickening_mono hh _).trans hηs)
    (fun z hz => hφ z (Metric.cthickening_mono hh _ hz)) u v

theorem dirichletNirenbergTest_symmetric_nonpos_of_mul_chartDensity
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (φ : C^∞⟮I_hs, M; ℝ⟯) (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    (hφ : ∀ z ∈ Metric.cthickening |h| (tsupport η),
      chartDensity (I := I_hs) q α ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1) :
      let L := (smoothMulH1ComplDirichlet q φ).comp
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hηs)
      let B := -(innerSL ℝ).bilinearComp (H1ComplDirichletToLp q)
        ((H1ComplDirichletToLp q).comp L)
      B.flip = B ∧ (∀ u, 0 ≤ B u u) ∧
        (∀ u v,
          let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
          B u v = ∫ z, η z ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun z => H1ComplDirichletToLp q u (x z)) z *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun z => H1ComplDirichletToLp q v (x z)) z) := by
  let L := (smoothMulH1ComplDirichlet q φ).comp
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h
      hηs)
  let B := -(innerSL ℝ).bilinearComp (H1ComplDirichletToLp q)
    ((H1ComplDirichletToLp q).comp L)
  let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
  have hpair (u v : H1ComplDirichlet q) :
      B u v = ∫ z, η z ^ 2 *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun z => H1ComplDirichletToLp q u (x z)) z *
        DifferentialGeometry.Analysis.Sobolev.diffQuot k h
          (fun z => H1ComplDirichletToLp q v (x z)) z := by
    change -inner ℝ (H1ComplDirichletToLp q u) (H1ComplDirichletToLp q (L v)) = _
    rw [L2.inner_def]
    simp only [Real.inner_apply]
    dsimp only [L, ContinuousLinearMap.comp_apply]
    rw [integral_mul_smoothMul_dirichletNirenbergTest_eq_of_mul_chartDensity
      q α hΩ hΩc hΩs hη hηc φ k h hηs hφ u v, neg_neg]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  change B.flip = B ∧ _
  refine ⟨?_, ?_, hpair⟩
  · ext u v
    change B v u = B u v
    rw [hpair, hpair]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  · intro u
    rw [hpair]
    apply integral_nonneg
    intro z
    change 0 ≤ η z ^ 2 *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun z => H1ComplDirichletToLp q u (x z)) z *
      DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (fun z => H1ComplDirichletToLp q u (x z)) z
    rw [mul_assoc, ← sq]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)


theorem exists_smoothMap_dirichletNirenbergTest_symmetric_nonpos
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (r : ℝ) (hηs : Metric.cthickening r (tsupport η) ⊆ Ω) :
    ∃ φ : C^∞⟮I_hs, M; ℝ⟯, ∀ (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
      (hh : |h| ≤ r),
      let L := (smoothMulH1ComplDirichlet q φ).comp
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h
          ((Metric.cthickening_mono hh _).trans hηs))
      let B := -(innerSL ℝ).bilinearComp (H1ComplDirichletToLp q)
        ((H1ComplDirichletToLp q).comp L)
      B.flip = B ∧ (∀ u, 0 ≤ B u u) ∧
        (∀ u v,
          let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
          B u v = ∫ z, η z ^ 2 *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun z => H1ComplDirichletToLp q u (x z)) z *
            DifferentialGeometry.Analysis.Sobolev.diffQuot k h
              (fun z => H1ComplDirichletToLp q v (x z)) z) := by
  obtain ⟨φ, _, hφ⟩ := exists_smoothMap_mul_chartDensity_eq_one q α hΩ
    (subset_closure.trans hΩs) (hηc.cthickening (r := r)) hηs
  refine ⟨φ, ?_⟩
  intro k h hh
  exact dirichletNirenbergTest_symmetric_nonpos_of_mul_chartDensity q α hΩ hΩc hΩs hη hηc
    φ k h ((Metric.cthickening_mono hh _).trans hηs)
    (fun z hz => hφ z (Metric.cthickening_mono hh _ hz))


end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergIntegration.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/SourceBounds.lean ======
section


noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction

open DifferentialGeometry.Analysis.Sobolev.NirenbergCrossBoundsNonSmooth

private theorem compact_diffQuot_integral_sq_le
    {d : ℕ} {u g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u univ)
    (hucompact : HasCompactSupport u) (h : ℝ) :
    (∫ x, (diffQuot k h u x)^2) ≤ ∫ x, (g x)^2 := by
  by_cases hh : h = 0
  · simp only [hh, diffQuot_zero_h, Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0),
      integral_zero]
    exact integral_nonneg (fun x => sq_nonneg (g x))
  let K := cthickening |h| (tsupport u)
  have hKc : IsCompact K := hucompact.isCompact.cthickening
  have hsupport : Function.support (diffQuot k h u) ⊆ K := by
    intro x hx
    by_contra hxK
    have hx0 : u x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hxu => hxK (self_subset_cthickening (tsupport u) hxu))
    have hshift : u (x + h • EuclideanSpace.single k 1) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hxu
      apply hxK
      apply closedBall_subset_cthickening hxu |h|
      rw [mem_closedBall, dist_eq_norm]
      have heq : x - (x + h • EuclideanSpace.single k 1) =
          (-h) • EuclideanSpace.single k 1 := by module
      rw [heq, norm_smul]
      simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_neg, le_refl]
    change diffQuot k h u x ≠ 0 at hx
    exact hx (by simp [diffQuot, hx0, hshift])
  have hbound := integral_sq_diffQuot_le_integral_sq_weakPartial_meas hu hg k hweak
    MeasurableSet.univ hKc.measurableSet
    (by simpa only [hKc.isClosed.closure_eq] using hKc)
    (show 0 < |h| + 1 by positivity)
    (subset_univ (cthickening (|h| + 1) (closure K))) hh
    (show |h| ≤ |h| + 1 by linarith)
  rw [Measure.restrict_univ] at hbound
  have heq : (∫ x in K, (diffQuot k h u x)^2) = ∫ x, (diffQuot k h u x)^2 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : diffQuot k h u x = 0 := by
      by_contra hn
      exact hx (hsupport hn)
    rw [hz, zero_pow (by norm_num)]
  rwa [heq] at hbound

private theorem integral_sq_nirenbergTestFunction_le
    {d : ℕ} {u g η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u univ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    (h : ℝ) :
    (∫ x, (nirenbergTestFunction k h η u x)^2) ≤
      2 * (∫ x, (η x * diffQuot k h g x)^2) +
        8 * N^2 * ∫ x in tsupport η, (diffQuot k h u x)^2 := by
  let F := fun x => (η x)^2 * diffQuot k h u x
  let G := fun x => (η x)^2 * diffQuot k h g x +
    2 * η x * fderiv ℝ η x (EuclideanSpace.single k 1) * diffQuot k h u x
  have hdqu := memLp_diffQuot_two k h hu
  have hdqg := memLp_diffQuot_two k h hg
  have hηsq := hη.pow 2
  have hηsqc : HasCompactSupport (fun x => (η x)^2) :=
    hηc.comp_left (g := fun y : ℝ => y^2) (by simp)
  have hηsqLp : MemLp (fun x => (η x)^2) ∞ volume := hηsq.continuous.memLp_of_hasCompactSupport hηsqc
  have hFLp : MemLp F 2 volume := hηsqLp.fun_mul hdqu
  have hDη := (hη.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) => EuclideanSpace.single k (1 : ℝ)))
  have hcoef : MemLp (fun x => 2 * η x * fderiv ℝ η x (EuclideanSpace.single k 1)) ∞ volume :=
    ((continuous_const.mul hη.continuous).mul hDη).memLp_of_hasCompactSupport
      ((hηc.mul_left).mul_right)
  have hGLp : MemLp G 2 volume :=
    (hηsqLp.fun_mul hdqg).add (hcoef.fun_mul hdqu)
  have hFweak : DeGiorgi.HasWeakPartialDeriv k G F univ := by
    have h0 := hasWeakPartialDeriv_cutoff_sq_mul_diffQuot k k h hη
      (by simpa only [Measure.restrict_univ] using hu.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
      (by simpa only [Measure.restrict_univ] using hg.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hweak
    have hd (x : EuclideanSpace ℝ (Fin d)) :
        fderiv ℝ (fun z => (η z)^2) x (EuclideanSpace.single k 1) =
          2 * η x * fderiv ℝ η x (EuclideanSpace.single k 1) := by
      rw [fderiv_fun_pow 2 (hη.differentiable (by simp) x)]
      simp only [smul_apply, smul_eq_mul]
      norm_num
    simpa only [hd] using h0
  have hbound := compact_diffQuot_integral_sq_le hFLp hGLp k hFweak
    hηsqc.mul_right (-h)
  change (∫ x, (nirenbergTestFunction k h η u x)^2) ≤ ∫ x, (G x)^2 at hbound
  have hηLp : MemLp η ∞ volume := hη.continuous.memLp_of_hasCompactSupport hηc
  have hmainLp : MemLp (fun x => η x * diffQuot k h g x) 2 volume := hηLp.fun_mul hdqg
  have hduLp : MemLp ((tsupport η).indicator (diffQuot k h u)) 2 volume := hdqu.indicator (isClosed_tsupport η).measurableSet.nullMeasurableSet
  have hp (x : EuclideanSpace ℝ (Fin d)) :
      (G x)^2 ≤ 2 * (η x * diffQuot k h g x)^2 +
        8 * N^2 * ((tsupport η).indicator (diffQuot k h u) x)^2 := by
    by_cases hx : x ∈ tsupport η
    · rw [indicator_of_mem hx]
      have he : (η x)^2 ≤ 1 := (sq_le_one_iff_abs_le_one (η x)).mpr (hηb x)
      have hd : (fderiv ℝ η x (EuclideanSpace.single k 1))^2 ≤ N^2 :=
        by nlinarith [abs_le.mp (hηd x)]
      have h1 := mul_le_mul_of_nonneg_right he (sq_nonneg (η x * diffQuot k h g x))
      have h2 := mul_le_mul_of_nonneg_right he (sq_nonneg (fderiv ℝ η x (EuclideanSpace.single k 1) * diffQuot k h u x))
      have h3 := mul_le_mul_of_nonneg_right hd (sq_nonneg (diffQuot k h u x))
      dsimp only [G]
      nlinarith [sq_nonneg ((η x)^2 * diffQuot k h g x -
        2 * η x * fderiv ℝ η x (EuclideanSpace.single k 1) * diffQuot k h u x)]
    · have he : η x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [G, he, hx]
  have hfinal := integral_mono_ae hGLp.integrable_sq
    ((hmainLp.integrable_sq.const_mul 2).add (hduLp.integrable_sq.const_mul (8 * N^2)))
    (Eventually.of_forall hp)
  simp only [Pi.add_apply] at hfinal
  rw [integral_add (hmainLp.integrable_sq.const_mul 2) (hduLp.integrable_sq.const_mul (8 * N^2)),
    integral_const_mul, integral_const_mul] at hfinal
  have hind : (∫ x, ((tsupport η).indicator (diffQuot k h u) x)^2) =
      ∫ x in tsupport η, (diffQuot k h u x)^2 := by
    rw [← integral_indicator (isClosed_tsupport η).measurableSet]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport η <;> simp [hx]
  rw [hind] at hfinal
  exact hbound.trans hfinal

private theorem abs_integral_mul_nirenbergTestFunction_le
    {d : ℕ} {u g η f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (hf : MemLp f 2 volume)
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u univ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) :
    |∫ x, f x * nirenbergTestFunction k h η u x| ≤
      ε * (∫ x, (η x * diffQuot k h g x)^2) +
      (2 * ε)⁻¹ * (∫ x, f x ^ 2) +
      4 * ε * N^2 * (∫ x in tsupport η, (diffQuot k h u x)^2) := by
  let v := nirenbergTestFunction k h η u
  have hηsqc : HasCompactSupport (fun x => (η x)^2) :=
    hηc.comp_left (g := fun y : ℝ => y^2) (by simp)
  have hηsqLp : MemLp (fun x => (η x)^2) ∞ volume :=
    (hη.pow 2).continuous.memLp_of_hasCompactSupport hηsqc
  have hv : MemLp v 2 volume :=
    memLp_diffQuot_two k (-h) (hηsqLp.fun_mul (memLp_diffQuot_two k h hu))
  have hp : Integrable (fun x => f x * v x) volume := hf.integrable_mul hv
  have hy : (∫ x, |f x * v x|) ≤
      (ε / 2) * (∫ x, (v x)^2) + (2 * ε)⁻¹ * (∫ x, (f x)^2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hv.integrable_sq.const_mul (ε / 2))
        (hf.integrable_sq.const_mul ((2 * ε)⁻¹))]
    apply integral_mono_ae hp.abs
      ((hv.integrable_sq.const_mul (ε / 2)).add (hf.integrable_sq.const_mul ((2 * ε)⁻¹)))
    filter_upwards [] with x
    have hpoint := two_mul_le_add_mul_sq (a := |v x|) (b := |f x|) hε
    rw [sq_abs, sq_abs] at hpoint
    have heq : ε⁻¹ = 2 * (2 * ε)⁻¹ := by
      field_simp
    rw [heq] at hpoint
    rw [abs_mul]
    simp only [Pi.add_apply]
    nlinarith only [hpoint]
  have hn := integral_sq_nirenbergTestFunction_le hu hg k hweak hη hηc hηb hηd h
  have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ ε / 2 by positivity)
  have habs : |∫ x, f x * v x| ≤ ∫ x, |f x * v x| :=
    abs_integral_le_integral_abs
  change |∫ x, f x * v x| ≤ _
  have h := habs.trans hy
  dsimp only [v] at h
  nlinarith only [h, hm]

private theorem memLp_cutoff_product_local
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u χ : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ Ω) :
    MemLp (fun x => χ x * u x) 2 volume := by
  have hm : MemLp (fun x => χ x * u x) 2 (volume.restrict Ω) :=
    ((hχ.memLp_of_hasCompactSupport hχc : MemLp χ ∞ volume).restrict Ω).fun_mul hu
  have hi := (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hm
  have heq : Ω.indicator (fun x => χ x * u x) = fun x => χ x * u x := by
    funext x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport (fun hs => hx (hχs hs)), zero_mul]
  rwa [heq] at hi

private theorem exists_lp_weak_partial_extension
    {d : ℕ} {Ω K : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u Ω) :
    ∃ v w : EuclideanSpace ℝ (Fin d) → ℝ, MemLp v 2 volume ∧ MemLp w 2 volume ∧
      DeGiorgi.HasWeakPartialDeriv k w v univ ∧ EqOn v u K ∧ EqOn w g K := by
  obtain ⟨δ, χ, hδ, _, hχ, hχc, _, hχone, hχs⟩ :=
    Euclidean.exists_smooth_cutoff_with_neighborhood hK hΩ hKΩ
  let v := fun x => χ x * u x
  let w := fun x => χ x * g x + fderiv ℝ χ x (EuclideanSpace.single k 1) * u x
  have hv : MemLp v 2 volume := memLp_cutoff_product_local hΩ hu hχ.continuous hχc hχs
  have hDχ := (hχ.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin d) => EuclideanSpace.single k (1 : ℝ)))
  have hw : MemLp w 2 volume :=
    (memLp_cutoff_product_local hΩ hg hχ.continuous hχc hχs).add
      (memLp_cutoff_product_local hΩ hu hDχ (hχc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single k 1))
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single k 1)).trans hχs))
  refine ⟨v, w, hv, hw, hasWeakPartialDeriv_mul_cutoff_univ hΩ hu hg k hweak hχ hχc hχs, ?_, ?_⟩
  · intro x hx
    simp only [v, hχone x (self_subset_cthickening K hx), one_mul]
  · intro x hx
    simp only [w, hχone x (self_subset_cthickening K hx), one_mul,
      Euclidean.fderiv_cutoff_apply_zero_on_cthickening hδ hχone hx k, zero_mul, add_zero]

private theorem diffQuot_eqOn_tsupport
    {d : ℕ} (k : Fin d) (h : ℝ) {η u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : EqOn u v (cthickening |h| (tsupport η))) :
    EqOn (diffQuot k h u) (diffQuot k h v) (tsupport η) := by
  intro x hx
  by_cases hh : h = 0
  · simp only [hh, diffQuot_zero_h, Pi.zero_apply]
  have hbase := heq (self_subset_cthickening _ hx)
  have hshift : u (x + h • EuclideanSpace.single k (1 : ℝ)) =
      v (x + h • EuclideanSpace.single k (1 : ℝ)) := by
    apply heq
    apply closedBall_subset_cthickening hx |h|
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]
  simp only [diffQuot_apply_of_ne k hh, hbase, hshift]

theorem integral_sq_nirenbergTestFunction_le_local
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u g η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω) :
    (∫ x, (nirenbergTestFunction k h η u x)^2) ≤
      2 * (∫ x, (η x * diffQuot k h g x)^2) +
        8 * N^2 * ∫ x in tsupport η, (diffQuot k h u x)^2 := by
  obtain ⟨v, w, hv, hw, hweak', heqv, heqw⟩ :=
    exists_lp_weak_partial_extension hΩ (hηc.cthickening (r := |h|)) hroom hu hg k hweak
  have htest := nirenbergTestFunction_congr_of_eqOn_cthickening k h heqv
  have hmain : (fun x => η x * diffQuot k h w x) = fun x => η x * diffQuot k h g x := by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [diffQuot_eqOn_tsupport k h heqw hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hlower : (∫ x in tsupport η, (diffQuot k h v x)^2) =
      ∫ x in tsupport η, (diffQuot k h u x)^2 := by
    apply setIntegral_congr_fun (isClosed_tsupport η).measurableSet
    intro x hx
    exact congrArg (fun r : ℝ => r^2) (diffQuot_eqOn_tsupport k h heqv hx)
  have hb := integral_sq_nirenbergTestFunction_le hv hw k hweak' hη hηc hηb hηd h
  rw [htest, hlower] at hb
  change (∫ x, (nirenbergTestFunction k h η u x)^2) ≤
      2 * (∫ x, ((fun x => η x * diffQuot k h w x) x)^2) + _ at hb
  rw [hmain] at hb
  exact hb

theorem abs_integral_mul_nirenbergTestFunction_le_local
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u g η f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemLp u 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hf : MemLp f 2 (volume.restrict Ω))
    (k : Fin d) (hweak : DeGiorgi.HasWeakPartialDeriv k g u Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω) :
    |∫ x in Ω, f x * nirenbergTestFunction k h η u x| ≤
      ε * (∫ x, (η x * diffQuot k h g x)^2) +
      (2 * ε)⁻¹ * (∫ x in Ω, f x ^ 2) +
      4 * ε * N^2 * (∫ x in tsupport η, (diffQuot k h u x)^2) := by
  obtain ⟨v, w, hv, hw, hweak', heqv, heqw⟩ :=
    exists_lp_weak_partial_extension hΩ (hηc.cthickening (r := |h|)) hroom hu hg k hweak
  have htest := nirenbergTestFunction_congr_of_eqOn_cthickening k h heqv
  have hmain : (fun x => η x * diffQuot k h w x) = fun x => η x * diffQuot k h g x := by
    funext x
    by_cases hx : x ∈ tsupport η
    · rw [diffQuot_eqOn_tsupport k h heqw hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_mul]
  have hlower : (∫ x in tsupport η, (diffQuot k h v x)^2) =
      ∫ x in tsupport η, (diffQuot k h u x)^2 := by
    apply setIntegral_congr_fun (isClosed_tsupport η).measurableSet
    intro x hx
    exact congrArg (fun r : ℝ => r^2) (diffQuot_eqOn_tsupport k h heqv hx)
  have hfglobal : MemLp (Ω.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr hf
  have hb := abs_integral_mul_nirenbergTestFunction_le hv hw hfglobal k hweak' hη hηc hηb hηd hε h
  rw [htest, hlower] at hb
  change |∫ x, Ω.indicator f x * nirenbergTestFunction k h η u x| ≤
    (ε * (∫ x, ((fun x => η x * diffQuot k h w x) x)^2) + _) + _ at hb
  rw [hmain] at hb
  have hforce : (∫ x, Ω.indicator f x * nirenbergTestFunction k h η u x) =
      ∫ x in Ω, f x * nirenbergTestFunction k h η u x := by
    rw [← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hforceSq : (∫ x, (Ω.indicator f x)^2) = ∫ x in Ω, (f x)^2 := by
    rw [← integral_indicator hΩ.measurableSet]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rwa [hforce, hforceSq] at hb

end DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Nirenberg/TestFunction/SourceBounds.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergSource.lean ======
section


noncomputable section

open Manifold MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff Manifold

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

open DifferentialGeometry.Analysis.Sobolev (diffQuot)
open DifferentialGeometry.Analysis.Sobolev.NirenbergTestFunction
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.Measure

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

private theorem abs_integral_mul_nirenbergTestFunction_chart_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : H1ComplDirichlet q) {f η : EuStd → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω) :
    let U := fun z => H1ComplDirichletToLp q v
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))
    |∫ z in Ω, f z * nirenbergTestFunction k h η U z| ≤
      ε * (∫ z, (η z * diffQuot k h (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k v) z)^2) +
      (2 * ε)⁻¹ * (∫ z in Ω, (f z)^2) +
      4 * ε * N^2 * (∫ z in tsupport η, (diffQuot k h U z)^2) := by
  exact abs_integral_mul_nirenbergTestFunction_le_local hΩ
    (memWkp_chartInverse_H1ComplDirichletToLp q α hΩ hΩc hΩs v).memLp
    (Lp.memLp (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k v)) hf k
    (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k v)
    hη hηc hηb hηd hε h hroom

theorem abs_integral_mul_dirichletNirenbergTest_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (v : H1ComplDirichlet q) {f η : EuStd → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun z => H1ComplDirichletToLp q v (x z)
    |∫ z in Ω, f z * H1ComplDirichletToLp q
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v) (x z)| ≤
      ε * (∫ z, (η z * diffQuot k h (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k v) z)^2) +
      (2 * ε)⁻¹ * (∫ z in Ω, (f z)^2) +
      4 * ε * N^2 * (∫ z in tsupport η, (diffQuot k h U z)^2) := by
  intro x U
  have heq : (∫ z in Ω, f z * H1ComplDirichletToLp q
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v) (x z)) =
      ∫ z in Ω, f z * nirenbergTestFunction k h η U z := by
    apply integral_congr_ae
    filter_upwards [dirichletNirenbergTest_chartInverse_coeFn q α hΩ hΩc hΩs v hη hηc k h hroom] with z hz
    exact congrArg (fun r => f z * r) hz
  rw [heq]
  exact abs_integral_mul_nirenbergTestFunction_chart_le q α hΩ hΩc hΩs v hf hη hηc hηb k hηd hε h hroom

theorem abs_integral_mul_smoothMul_dirichletNirenbergTest_le_of_mul_chartDensity
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, chartDensity (I := I_hs) q α
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q))
    (v : H1ComplDirichlet q) {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun z => H1ComplDirichletToLp q v (x z)
    |∫ y, f y * H1ComplDirichletToLp q (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v)) y
        ∂riemannianVolumeMeasure (I := I_hs) (M := M) q| ≤
      ε * (∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k v) z)^2) +
      (2 * ε)⁻¹ * (∫ z in Ω, (f (x z))^2) +
      4 * ε * N^2 * (∫ z in tsupport η,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h U z)^2) := by
  intro x U
  let Ntest := nirenbergTestFunction k h η U
  have hNsupport : tsupport Ntest ⊆ Ω :=
    (nirenbergTestFunction_tsupport_subset_cthickening k h η U).trans hroom
  have heq : (∫ y, f y * H1ComplDirichletToLp q (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v)) y
        ∂riemannianVolumeMeasure (I := I_hs) (M := M) q) =
      ∫ z in Ω, f (x z) * H1ComplDirichletToLp q
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v) (x z) := by
    rw [integral_mul_smoothMul_dirichletNirenbergTest_eq_integral_chart q α hΩ hΩc hΩs
      hη hηc φ k h hroom f (Lp.stronglyMeasurable f).measurable v]
    change (∫ z, chartDensity q α (x z) * f (x z) * φ (x z) * Ntest z) = _
    have hr : (∫ z in Ω, chartDensity q α (x z) * f (x z) * φ (x z) * Ntest z) =
        ∫ z, chartDensity q α (x z) * f (x z) * φ (x z) * Ntest z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hNz : Ntest z = 0 := image_eq_zero_of_notMem_tsupport (fun hzs => hz (hNsupport hzs))
      rw [hNz, mul_zero]
    rw [← hr]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      dirichletNirenbergTest_chartInverse_coeFn q α hΩ hΩc hΩs v hη hηc k h hroom]
      with z hz hNz
    change H1ComplDirichletToLp q _ (x z) = Ntest z at hNz
    rw [hNz]
    calc
      _ = (chartDensity q α (x z) * φ (x z)) * (f (x z) * Ntest z) := by ring
      _ = _ := by rw [hφ z hz, one_mul]
  rw [heq]
  have hf : MemLp (fun z => f (x z)) 2 (volume.restrict Ω) :=
    (memLp_congr_ae (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2 f)).mp (Lp.memLp _)
  exact abs_integral_mul_dirichletNirenbergTest_le q α hΩ hΩc hΩs v hf
    hη hηc hηb k hηd hε h hroom

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/RestrictedDiffQuotLp.lean ======
section


noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem indicator_one_memLp_top {K : Set E} (hK : MeasurableSet K) :
    MemLp (K.indicator (fun _ => (1 : ℝ))) ∞ volume := by
  apply memLp_top_of_bound (measurable_const.indicator hK).aestronglyMeasurable 1
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ K <;> simp [hx]

private theorem tsupport_indicator_one_subset (K : Set E) :
    tsupport (K.indicator (fun _ => (1 : ℝ))) ⊆ closure K := by
  apply closure_mono
  intro x hx
  by_contra hxK
  exact hx (indicator_of_notMem hxK _)

theorem integrable_integral_sq_diffQuot_on_comp
    {Z Y : Type*} [MeasurableSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure Z} {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (k : Fin d) (h : ℝ) (hroom : cthickening |h| K ⊆ Ω)
    (A : Y →L[ℝ] Lp ℝ 2 (volume.restrict Ω)) {u : Z → Y} (hu : MemLp u 2 μ) :
    Integrable (fun t => ∫ x in K, (diffQuot k h (A (u t)) x)^2) μ := by
  let χ := K.indicator (fun _ => (1 : ℝ))
  have hχ : MemLp χ ∞ volume := indicator_one_memLp_top hK
  have hχroom : cthickening |h| (tsupport χ) ⊆ Ω :=
    (cthickening_subset_of_subset |h| (tsupport_indicator_one_subset K)).trans
      (by simpa only [cthickening_closure] using hroom)
  have hint := integrable_integral_sq_cutoff_diffQuot_comp hΩ hχ k h hχroom A hu
  apply hint.congr
  filter_upwards [] with t
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ K <;> simp [χ, hx]

theorem diffQuot_congr_ae_on
    {Ω K : Set E} (hΩ : MeasurableSet Ω) (hK : MeasurableSet K)
    (k : Fin d) (h : ℝ) (hroom : cthickening |h| K ⊆ Ω)
    {u v : E → ℝ} (huv : u =ᵐ[volume.restrict Ω] v) :
    diffQuot k h u =ᵐ[volume.restrict K] diffQuot k h v := by
  let χ := K.indicator (fun _ => (1 : ℝ))
  have hχroom : cthickening |h| (tsupport χ) ⊆ Ω :=
    (cthickening_subset_of_subset |h| (tsupport_indicator_one_subset K)).trans
      (by simpa only [cthickening_closure] using hroom)
  have heq : (fun x => χ x * diffQuot k h u x) =ᵐ[volume.restrict K]
      fun x => χ x * diffQuot k h v x :=
    (cutoff_diffQuot_congr_ae_local hΩ k h χ hχroom huv).filter_mono
      (ae_mono Measure.restrict_le_self)
  filter_upwards [heq, ae_restrict_mem hK] with x hx hxK
  simpa only [χ, indicator_of_mem hxK, one_mul] using hx

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/RestrictedDiffQuotLp.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergSourceIntegral.lean ======
section


noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet

section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrable_smul_and_norm_integral_le_of_bound
    {s : X → E} {G ζ : X → ℝ}
    (hs : AEStronglyMeasurable s μ) (hG : Integrable G μ)
    (hpoint : ∀ᵐ t ∂μ, ‖s t‖ ≤ G t)
    (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    Integrable (fun t => ζ t • s t) μ ∧
      ‖∫ t, ζ t • s t ∂μ‖ ≤ ∫ t, ζ t * G t ∂μ := by
  have hsint : Integrable s μ := hG.mono' hs hpoint
  refine ⟨hsint.smul_of_top_right hζ, ?_⟩
  apply norm_integral_le_of_norm_le (hG.mul_of_top_right hζ)
  filter_upwards [hpoint, hζpos] with t ht hζt
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hζt]
  exact mul_le_mul_of_nonneg_left ht hζt

private theorem integrable_mul_and_abs_integral_le_of_bound
    {s A F B ζ : X → ℝ} (ε c d : ℝ)
    (hs : AEStronglyMeasurable s μ)
    (hA : Integrable A μ) (hF : Integrable F μ) (hB : Integrable B μ)
    (hpoint : ∀ᵐ t ∂μ, |s t| ≤ ε * A t + c * F t + d * B t)
    (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    Integrable (fun t => ζ t * s t) μ ∧
      |∫ t, ζ t * s t ∂μ| ≤
        ε * (∫ t, ζ t * A t ∂μ) + c * (∫ t, ζ t * F t ∂μ) +
          d * (∫ t, ζ t * B t ∂μ) := by
  have hG : Integrable (fun t => ε * A t + c * F t + d * B t) μ :=
    ((hA.const_mul ε).add (hF.const_mul c)).add (hB.const_mul d)
  have hpoint' : ∀ᵐ t ∂μ, ‖s t‖ ≤ ε * A t + c * F t + d * B t := by
    simpa only [Real.norm_eq_abs] using hpoint
  obtain ⟨hInt, hbound⟩ := integrable_smul_and_norm_integral_le_of_bound
    hs hG hpoint' hζ hζpos
  simp only [smul_eq_mul, Real.norm_eq_abs] at hInt hbound
  refine ⟨hInt, hbound.trans_eq ?_⟩
  have hεA : Integrable (fun t => ε * (ζ t * A t)) μ :=
    (hA.mul_of_top_right hζ).const_mul ε
  have hcF : Integrable (fun t => c * (ζ t * F t)) μ :=
    (hF.mul_of_top_right hζ).const_mul c
  have hdB : Integrable (fun t => d * (ζ t * B t)) μ :=
    (hB.mul_of_top_right hζ).const_mul d
  have hadd : Integrable (fun t => ε * (ζ t * A t) + c * (ζ t * F t)) μ :=
    hεA.add hcF
  calc
    (∫ t, ζ t * (ε * A t + c * F t + d * B t) ∂μ) =
        ∫ t, ε * (ζ t * A t) + c * (ζ t * F t) + d * (ζ t * B t) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by ring
    _ = _ := by
      rw [integral_add hadd hdB, integral_add hεA hcF,
        integral_const_mul, integral_const_mul, integral_const_mul]

end

open Manifold Set Metric
open scoped ContDiff Manifold

open DifferentialGeometry.Analysis.Sobolev (diffQuot)
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Integral.Measure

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

open DifferentialGeometry.Integral.DivergenceTheorem (scalarOnE_contDiffOn)

theorem abs_integral_mul_smoothMul_dirichletNirenbergTest_le
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯) (v : H1ComplDirichlet q) {f η : EuStd → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun z => H1ComplDirichletToLp q v (x z)
    |∫ z in Ω, f z * H1ComplDirichletToLp q (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v)) (x z)| ≤
      ε * (∫ z, (η z * diffQuot k h (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k v) z)^2) +
      (2 * ε)⁻¹ * (phiSupBound q φ)^2 * (∫ z in Ω, (f z)^2) +
      4 * ε * N^2 * (∫ z in tsupport η, (diffQuot k h U z)^2) := by
  intro x U
  let P := fun z => φ (x z)
  have hP : ContinuousOn P Ω := by
    apply ((scalarOnE_contDiffOn α φ.contMDiff).comp
      (toEuclidean (E := EuN)).symm.contDiff.contDiffOn ?_).continuousOn
    intro z hz
    obtain ⟨y, hy, hyz⟩ := hΩs (subset_closure hz)
    rw [← hyz, ContinuousLinearEquiv.symm_apply_apply]
    exact interior_subset hy
  have hfP : MemLp (fun z => f z * P z) 2 (volume.restrict Ω) := by
    apply hf.of_le_mul (c := phiSupBound q φ)
      (hf.aestronglyMeasurable.mul (hP.aestronglyMeasurable hΩ.measurableSet))
    filter_upwards with z
    change ‖f z * P z‖ ≤ phiSupBound q φ * ‖f z‖
    rw [norm_mul, mul_comm, Real.norm_eq_abs (P z)]
    exact mul_le_mul_of_nonneg_right (abs_phi_le_phiSupBound q φ (x z)) (norm_nonneg _)
  have hsquare : (∫ z in Ω, (f z * P z)^2) ≤
      (phiSupBound q φ)^2 * ∫ z in Ω, (f z)^2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae hfP.integrable_sq (hf.integrable_sq.const_mul _)
    filter_upwards with z
    rw [mul_pow, mul_comm]
    apply mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc
      (P z)^2 = |P z|^2 := (sq_abs _).symm
      _ ≤ (phiSupBound q φ)^2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_phi_le_phiSupBound q φ (x z)) 2
  have heq : (∫ z in Ω, f z * H1ComplDirichletToLp q (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v)) (x z)) =
      ∫ z in Ω, (f z * P z) * H1ComplDirichletToLp q
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v) (x z) := by
    rw [H1ComplDirichletToLp_smoothMulH1ComplDirichlet]
    apply integral_congr_ae
    filter_upwards [ae_chartInverse_of_ae q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (smoothMulLp_apply_coeFn q φ
        (H1ComplDirichletToLp q
          (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom v)))] with z hz
    change smoothMulLp q φ _ (x z) = _ at hz
    rw [hz]
    exact (mul_assoc _ _ _).symm
  rw [heq]
  have hb := abs_integral_mul_dirichletNirenbergTest_le q α hΩ hΩc hΩs v hfP
    hη hηc hηb k hηd hε h hroom
  have hs := mul_le_mul_of_nonneg_left hsquare (show 0 ≤ (2 * ε)⁻¹ by positivity)
  dsimp only at hb
  nlinarith only [hb, hs]

private theorem integrable_integral_mul_chartValue
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (v : Lp (H1ComplDirichlet q) 2 μ) :
    Integrable (fun t => ∫ z in Ω, f (t, z) * H1ComplDirichletToLp q (v t)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) μ := by
  let J : H1ComplDirichlet q →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    (chartRestrictionLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  let V := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (J.compLpL 2 μ v)
  have hI := ((Lp.memLp f).integrable_mul (Lp.memLp V)).integral_prod_left
  apply hI.congr
  filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) J v] with t ht
  apply integral_congr_ae
  filter_upwards [ht, chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q (v t))]
      with z hz hc
  change V (t, z) = J (v t) z at hz
  change J (v t) z = _ at hc
  change f (t, z) * V (t, z) = _
  rw [hz, hc]

private theorem integrable_integral_mul_chartValue_comp
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (v : Lp (H1ComplDirichlet q) 2 μ)
    (L : H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q) :
    Integrable (fun t => ∫ z in Ω, f (t, z) * H1ComplDirichletToLp q (L (v t))
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) μ := by
  apply (integrable_integral_mul_chartValue q α hΩ hΩc hΩs f
    (L.compLpL 2 μ v)).congr
  filter_upwards [L.coeFn_compLpL v] with t ht
  rw [ht]

private theorem integrable_integral_sq_diffQuot_chartInverse_on
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω K : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hK : MeasurableSet K) (k : Fin (Module.finrank ℝ EuN)) (h : ℝ)
    (hroom : cthickening |h| K ⊆ Ω)
    {v : Z → H1ComplDirichlet q} (hv : MemLp v 2 μ) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    Integrable (fun t => ∫ z in K,
      (diffQuot k h (fun z => H1ComplDirichletToLp q (v t) (x z)) z)^2) μ := by
  intro x
  let A := (chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2).comp (H1ComplDirichletToLp q)
  have hint := DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_diffQuot_on_comp hΩ.measurableSet hK k h hroom A hv
  apply hint.congr
  filter_upwards [] with t
  apply integral_congr_ae
  apply (DifferentialGeometry.Analysis.Sobolev.diffQuot_congr_ae_on
    hΩ.measurableSet hK k h hroom (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2 (H1ComplDirichletToLp q (v t)))).fun_comp (· ^ 2)

theorem abs_integral_mul_integral_mul_smoothMul_dirichletNirenbergTest_le
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯) (v : Lp (H1ComplDirichlet q) 2 μ)
    (f : Lp ℝ 2 (μ.prod (volume.restrict Ω))) {η : EuStd → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : cthickening |h| (tsupport η) ⊆ Ω)
    {ζ : Z → ℝ} (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun t z => H1ComplDirichletToLp q (v t) (x z)
    |∫ t, ζ t * (∫ z in Ω, f (t, z) * H1ComplDirichletToLp q
        (smoothMulH1ComplDirichlet q φ
          (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom (v t))) (x z)) ∂μ| ≤
      ε * (∫ t, ζ t * (∫ z, (η z * diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (v t)) z)^2) ∂μ) +
      (2 * ε)⁻¹ * (phiSupBound q φ)^2 * (∫ t, ζ t * (∫ z in Ω, (f (t, z))^2) ∂μ) +
      4 * ε * N^2 * (∫ t, ζ t * (∫ z in tsupport η, (diffQuot k h (U t) z)^2) ∂μ) := by
  intro x U
  let L := (smoothMulH1ComplDirichlet q φ).comp
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom)
  have hS := integrable_integral_mul_chartValue_comp q α hΩ hΩc hΩs f v L
  have hA := DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_cutoff_diffQuot_comp
    hΩ.measurableSet (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroom
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k) (Lp.memLp v)
  have hF := (Lp.memLp f).integrable_sq.integral_prod_left
  have hB := integrable_integral_sq_diffQuot_chartInverse_on q α hΩ hΩc hΩs
    (isClosed_tsupport η).measurableSet k h hroom (Lp.memLp v)
  apply (integrable_mul_and_abs_integral_le_of_bound ε
    ((2 * ε)⁻¹ * (phiSupBound q φ)^2) (4 * ε * N^2)
    hS.aestronglyMeasurable hA hF hB ?_ hζ hζpos).2
  filter_upwards [(Lp.memLp f).prodMk_left (by norm_num)] with t ht
  exact abs_integral_mul_smoothMul_dirichletNirenbergTest_le q α hΩ hΩc hΩs
    φ (v t) ht hη hηc hηb k hηd hε h hroom

theorem abs_integral_mul_integral_mul_smoothMul_dirichletNirenbergTest_le_of_mul_chartDensity
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (φ : C^∞⟮I_hs, M; ℝ⟯)
    (hφ : ∀ z ∈ Ω, chartDensity (I := I_hs) q α
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) *
        φ ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) = 1)
    (v : Lp (H1ComplDirichlet q) 2 μ)
    (f : Lp (Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)) 2 μ)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηc : HasCompactSupport η)
    (hηb : ∀ x, |η x| ≤ 1) (k : Fin (Module.finrank ℝ EuN)) {N : ℝ}
    (hηd : ∀ x, |fderiv ℝ η x (EuclideanSpace.single k 1)| ≤ N)
    {ε : ℝ} (hε : 0 < ε) (h : ℝ) (hroom : Metric.cthickening |h| (tsupport η) ⊆ Ω)
    {ζ : Z → ℝ} (hζ : MemLp ζ ∞ μ) (hζpos : ∀ᵐ t ∂μ, 0 ≤ ζ t) :
    let x := fun z => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let U := fun t z => H1ComplDirichletToLp q (v t) (x z)
    |∫ t, ζ t * (∫ y, f t y * H1ComplDirichletToLp q (smoothMulH1ComplDirichlet q φ
        (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom (v t))) y
        ∂riemannianVolumeMeasure (I := I_hs) (M := M) q) ∂μ| ≤
      ε * (∫ t, ζ t * (∫ z, (η z * DifferentialGeometry.Analysis.Sobolev.diffQuot k h
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (v t)) z)^2) ∂μ) +
      (2 * ε)⁻¹ * (∫ t, ζ t * (∫ z in Ω, (f t (x z))^2) ∂μ) +
      4 * ε * N^2 * (∫ t, ζ t * (∫ z in tsupport η,
        (DifferentialGeometry.Analysis.Sobolev.diffQuot k h (U t) z)^2) ∂μ) := by
  intro x U
  let L := (H1ComplDirichletToLp q).comp ((smoothMulH1ComplDirichlet q φ).comp
    (dirichletNirenbergTest q α hΩ hΩc hΩs hη hηc k h hroom))
  have hS : Integrable (fun t => ∫ y, f t y * L (v t) y
      ∂riemannianVolumeMeasure (I := I_hs) (M := M) q) μ := by
    have hi := L2.integrable_inner (𝕜 := ℝ) f (L.compLpL 2 μ v)
    apply hi.congr
    filter_upwards [L.coeFn_compLpL v] with t ht
    rw [ht, L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by simp only [Real.inner_apply]
  let R := chartRestrictionLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) 2
  let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (R.compLpL 2 μ f)
  have hFc : ∀ᵐ t ∂μ, (fun z => F (t, z)) =ᵐ[volume.restrict Ω] fun z => f t (x z) := by
    filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) R f]
      with t ht
    exact ht.trans (chartRestrictionLp_coeFn q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) 2 (f t))
  have hF : Integrable (fun t => ∫ z in Ω, (f t (x z))^2) μ := by
    apply (Lp.memLp F).integrable_sq.integral_prod_left.congr
    filter_upwards [hFc] with t ht
    exact integral_congr_ae (ht.mono fun z hz => congrArg (fun r : ℝ => r ^ 2) hz)
  have hA := DifferentialGeometry.Analysis.Sobolev.integrable_integral_sq_cutoff_diffQuot_comp
    hΩ.measurableSet (hη.continuous.memLp_of_hasCompactSupport hηc) k h hroom
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k) (Lp.memLp v)
  have hB := integrable_integral_sq_diffQuot_chartInverse_on q α hΩ hΩc hΩs
    (isClosed_tsupport η).measurableSet k h hroom (Lp.memLp v)
  apply (integrable_mul_and_abs_integral_le_of_bound ε ((2 * ε)⁻¹) (4 * ε * N^2)
    hS.aestronglyMeasurable hA hF hB ?_ hζ hζpos).2
  exact Filter.Eventually.of_forall fun t =>
    abs_integral_mul_smoothMul_dirichletNirenbergTest_le_of_mul_chartDensity
      q α hΩ hΩc hΩs φ hφ (f t) (v t) hη hηc hηb k hηd hε h hroom

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/DirichletNirenbergSourceIntegral.lean ======
