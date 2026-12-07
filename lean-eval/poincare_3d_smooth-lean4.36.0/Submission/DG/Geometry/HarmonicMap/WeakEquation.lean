-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/Approximation/ContinuousTests.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/WeakTests.lean, DifferentialGeometry/Geometry/HarmonicMap/ChartMetric.lean, DifferentialGeometry/Geometry/HarmonicMap/WeakEquation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.UniformSpace.HeineCantor
import Submission.DG.Analysis.Sobolev.Euclidean.Mollification
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Locality
import Submission.DG.Analysis.Integration.Convolution.Approximation
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Sobolev.Euclidean.MetricEnergy.FirstVariation
import Submission.DG.Analysis.Integration.Lp.Bilinear
import Submission.DG.Analysis.Sobolev.Euclidean.Composition
import Submission.DG.Geometry.Metric.Pullback.Chart
import Submission.DG.Analysis.Elliptic.MetricExtension
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative
import Submission.DG.Geometry.Geodesic.Equation.Koszul
import Submission.DG.Analysis.Calculus.SmoothExtension.Compact

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Approximation/ContinuousTests.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff Convolution Pointwise

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem tsupport_normed_convolution_subset_cthickening
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ψ : ContDiffBump (0 : E)) (f : E → F) :
    tsupport (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ⊆
      Metric.cthickening ψ.rOut (tsupport f) := by
  apply closure_minimal _ Metric.isClosed_cthickening
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp
    (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ) hx)
  have hb' : ‖b‖ ≤ ψ.rOut := by
    have hbb : b ∈ Metric.ball (0 : E) ψ.rOut := by
      simpa only [ψ.support_normed_eq] using hb
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hbb : ‖b‖ < ψ.rOut).le
  apply Metric.mem_cthickening_of_dist_le (a + b) a ψ.rOut (tsupport f)
    (subset_tsupport f ha)
  simpa only [dist_eq_norm, add_sub_cancel_left] using hb'

private theorem eLpNorm_restrict_eq_of_ae_zero_on_sdiff
    {F : Type*} [NormedAddCommGroup F] {Ω S : Set E}
    (hΩ : MeasurableSet Ω) (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    {f : E → F} {p : ℝ≥0∞}
    (hf : f =ᵐ[volume.restrict (Ω \ S)] (fun _ => 0)) :
    eLpNorm f p (volume.restrict Ω) = eLpNorm f p (volume.restrict S) := by
  classical
  have hz : ∀ᵐ x ∂volume, x ∈ Ω \ S → f x = 0 :=
    (ae_restrict_iff' (hΩ.diff hS)).mp hf
  have heq : f =ᵐ[volume.restrict Ω] S.indicator f := by
    apply (ae_restrict_iff' hΩ).mpr
    filter_upwards [hz] with x hx hxΩ
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]
      exact hx ⟨hxΩ, hxS⟩
  rw [eLpNorm_congr_ae heq, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hSΩ]

private theorem weakGrad_columns_ae_zero_on_sdiff
    {ι : Type*} [Finite ι] {Ω S : Set E}
    (hΩ : IsOpen Ω) (hS : IsClosed S)
    {f : E → EuclideanSpace ℝ ι} (hfS : tsupport f ⊆ S)
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω) :
    ∀ᵐ x ∂volume.restrict (Ω \ S), ∀ j : Fin d,
      WithLp.toLp 2 (fun i => (hf i).weakGrad x j) = (0 : EuclideanSpace ℝ ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let hz : DeGiorgi.MemW1pWitness 2 (fun _ : E => (0 : ℝ)) Ω :=
    { memLp := MemLp.zero
      weakGrad := fun _ => 0
      weakGrad_component_memLp := fun _ => by
        simpa only [PiLp.zero_apply] using
          (MemLp.zero' : MemLp (fun _ : E => (0 : ℝ)) 2 (volume.restrict Ω))
      isWeakGrad := by intro j φ hφ hφc hφs; simp }
  have heq (i : ι) : (hf i).weakGrad =ᵐ[volume.restrict (Ω \ S)] (fun _ => 0) := by
    apply DeGiorgi.MemW1pWitness.weakGrad_ae_eq_of_ae_eq (by norm_num)
      (hΩ.sdiff hS) sdiff_subset (hf i) hz
    filter_upwards [ae_restrict_mem (hΩ.measurableSet.diff hS.measurableSet)] with x hx
    have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hfS h))
    simp only [hfx, PiLp.zero_apply]
  filter_upwards [ae_all_iff.mpr heq] with x hx
  intro j
  ext i
  simp only [PiLp.zero_apply, hx i]

theorem exists_contDiff_compactSupport_tendstoUniformly_weakGrad
    {ι : Type*} [Fintype ι] {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → EuclideanSpace ℝ ι} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω)
    (hφw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => φ x i) Ω) :
    ∃ (S : Set E) (φn : ℕ → E → EuclideanSpace ℝ ι),
      IsCompact S ∧ S ⊆ Ω ∧ tsupport φ ⊆ S ∧
      (∀ n, ContDiff ℝ ∞ (φn n)) ∧
      (∀ n, HasCompactSupport (φn n)) ∧
      (∀ n, tsupport (φn n) ⊆ S) ∧
      TendstoUniformly φn φ atTop ∧
      ∀ j : Fin d, Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (φn n) x (EuclideanSpace.single j 1) -
          WithLp.toLp 2 (fun i => (hφw i).weakGrad x j))
        2 (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  obtain ⟨δ, hδ, hδΩ⟩ := hφs.isCompact.exists_cthickening_subset_open hΩ hφΩ
  let S : Set E := Metric.cthickening δ (tsupport φ)
  have hS : IsCompact S := hφs.isCompact.cthickening
  have hSΩ : S ⊆ Ω := hδΩ
  have hφS : tsupport φ ⊆ S := Metric.self_subset_cthickening _
  let ε (n : ℕ) : ℝ := δ / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hεδ (n : ℕ) : ε n ≤ δ := by
    apply div_le_self hδ.le
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  let ψ (n : ℕ) := mollifierBumpEps (d := d) (hε n)
  let φn (n : ℕ) := (ψ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hsm (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
    (ψ n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ψ n).contDiff_normed hφ.locallyIntegrable
  have hcomp (n : ℕ) : HasCompactSupport (φn n) :=
    (ψ n).hasCompactSupport_normed.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφs
  have hsupp (n : ℕ) : tsupport (φn n) ⊆ S :=
    (tsupport_normed_convolution_subset_cthickening (ψ n) φ).trans
      (Metric.cthickening_mono (hεδ n) (tsupport φ))
  have hunif : TendstoUniformly φn φ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (φ := ψ) (μ := volume) hε0
      (hφs.uniformContinuous_of_continuous hφ)
  have hind : Ω.indicator φ = φ :=
    Set.indicator_eq_self.mpr ((subset_tsupport φ).trans hφΩ)
  have hzero := weakGrad_columns_ae_zero_on_sdiff hΩ hS.isClosed hφS hφw
  refine ⟨S, φn, hS, hSΩ, hφS, hsm, hcomp, hsupp, hunif, ?_⟩
  intro j
  have hlocal := tendsto_eLpNorm_partial_normed_convolution_indicator_sub_weakGrad
    hΩ hS hSΩ hφw hε hε0 j
  rw [hind] at hlocal
  have heq (n : ℕ) : eLpNorm (fun x =>
      fderiv ℝ (φn n) x (EuclideanSpace.single j 1) -
        WithLp.toLp 2 (fun i => (hφw i).weakGrad x j)) 2 (volume.restrict Ω) =
      eLpNorm (fun x => fderiv ℝ (φn n) x (EuclideanSpace.single j 1) -
        WithLp.toLp 2 (fun i => (hφw i).weakGrad x j)) 2 (volume.restrict S) := by
    apply eLpNorm_restrict_eq_of_ae_zero_on_sdiff hΩ.measurableSet hS.measurableSet hSΩ
    filter_upwards [hzero, ae_restrict_mem (hΩ.measurableSet.diff hS.measurableSet)] with x hx hxS
    have hxn : x ∉ tsupport (φn n) := fun h => hxS.2 (hsupp n h)
    rw [fderiv_of_notMem_tsupport ℝ hxn, zero_apply, hx j, sub_self]
  simpa only [heq] using hlocal

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Approximation/ContinuousTests.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/WeakTests.lean ======
section


noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

private theorem aestronglyMeasurable_clm_apply_variable
    {P X Y : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B : P → X →L[ℝ] Y} {v : P → X}
    (hB : AEStronglyMeasurable B μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => B x (v x)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hB.prodMk hv)

private theorem tendsto_integral_bilinear_of_tendsto_eLpNorm
    {P F : Type*} [MeasurableSpace P] {μ : Measure P}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : P → F →L[ℝ] F →L[ℝ] ℝ) (hB : AEStronglyMeasurable B μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖B x‖ ≤ C)
    {v : P → F} (hv : MemLp v 2 μ) {w : ℕ → P → F} {w₀ : P → F}
    (hw : ∀ n, MemLp (w n) 2 μ) (hw₀ : MemLp w₀ 2 μ)
    (hlim : Tendsto (fun n => eLpNorm (fun x => w n x - w₀ x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, B x (v x) (w n x) ∂μ) atTop
      (𝓝 (∫ x, B x (v x) (w₀ x) ∂μ)) := by
  let V := hv.toLp v
  let W (n : ℕ) := (hw n).toLp (w n)
  let W₀ := hw₀.toLp w₀
  have hW : Tendsto W atTop (𝓝 W₀) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hw w₀ hw₀).mpr hlim
  have hcont := continuous_integral_bilinear_lp_right B
    (fun a b => (hB.apply_continuousLinearMap a).apply_continuousLinearMap b) hC V
  have hn (n : ℕ) : (∫ x, B x (V x) (W n x) ∂μ) = ∫ x, B x (v x) (w n x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, (hw n).coeFn_toLp] with x hx hy
    rw [show V x = v x from hx, show W n x = w n x from hy]
  have h₀ : (∫ x, B x (V x) (W₀ x) ∂μ) = ∫ x, B x (v x) (w₀ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp, hw₀.coeFn_toLp] with x hx hy
    rw [show V x = v x from hx, show W₀ x = w₀ x from hy]
  simpa only [Function.comp_def, hn, h₀] using (hcont.tendsto W₀).comp hW

variable {d n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

theorem integral_metric_energy_variation_eq_zero_of_continuous_test
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → F}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    {A : F → F →L[ℝ] F →L[ℝ] ℝ} {U K : Set F}
    (hU : IsOpen U) (hA : ContDiffOn ℝ 1 A U) (hK : IsCompact K) (hKU : K ⊆ U)
    (huK : ∀ᵐ x ∂volume.restrict Ω, u x ∈ K)
    (hEL : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, ∑ j : Fin d,
        ((fderiv ℝ A (u x) (ψ x))
          (DeGiorgi.weakGradientColumn hu x j) (DeGiorgi.weakGradientColumn hu x j) +
        2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
          (fderiv ℝ ψ x (EuclideanSpace.single j 1)))) = 0)
    {φ : E → F} (hφ : Continuous φ) (hφs : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω)
    (hφw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => φ x i) Ω) :
    (∫ x in Ω, ∑ j : Fin d,
      ((fderiv ℝ A (u x) (φ x))
        (DeGiorgi.weakGradientColumn hu x j) (DeGiorgi.weakGradientColumn hu x j) +
      2 * A (u x) (DeGiorgi.weakGradientColumn hu x j)
        (DeGiorgi.weakGradientColumn hφw x j))) = 0 := by
  classical
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (F →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ)) := ContinuousLinearMap.toNormedSpace
  let μ : Measure E := volume.restrict Ω
  let G (j : Fin d) (x : E) := DeGiorgi.weakGradientColumn hu x j
  let H (j : Fin d) (x : E) := DeGiorgi.weakGradientColumn hφw x j
  have hG (j : Fin d) : MemLp (G j) 2 μ := DeGiorgi.weakGrad_column_memLp hu j
  have hH (j : Fin d) : MemLp (H j) 2 μ := DeGiorgi.weakGrad_column_memLp hφw j
  have hum : MemLp u 2 μ := MemLp.of_eval_piLp fun i => (hu i).memLp
  have hAc : ContinuousOn A K := hA.continuousOn.mono hKU
  have hDAc : ContinuousOn (fderiv ℝ A) K :=
    (hA.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU
  have hAm : AEStronglyMeasurable (fun x => A (u x)) μ := by
    have hm : Measurable (K.piecewise A 0) :=
      hAc.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
    apply (hm.comp_aemeasurable hum.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [huK] with x hx
    exact Set.piecewise_eq_of_mem K A 0 hx
  have hDAm : AEStronglyMeasurable (fun x => fderiv ℝ A (u x)) μ := by
    have hm : Measurable (K.piecewise (fderiv ℝ A) 0) :=
      hDAc.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
    apply (hm.comp_aemeasurable hum.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [huK] with x hx
    exact Set.piecewise_eq_of_mem K (fderiv ℝ A) 0 hx
  obtain ⟨δ, hδ, C, hC, hbound⟩ := exists_compact_metric_range_bounds hU hA hK hKU 0 le_rfl
  have hbound₀ : ∀ᵐ x ∂μ, ‖A (u x)‖ ≤ C ∧ ‖fderiv ℝ A (u x)‖ ≤ C := by
    filter_upwards [huK] with x hx
    simpa only [zero_smul, add_zero] using
      (hbound (u x) hx 0 (by simp) 0 (by simpa using hδ)).2
  have hAb : ∀ᵐ x ∂μ, ‖A (u x)‖ ≤ C := hbound₀.mono fun _ hx => hx.1
  have hDAb : ∀ᵐ x ∂μ, ‖fderiv ℝ A (u x)‖ ≤ C := hbound₀.mono fun _ hx => hx.2
  obtain ⟨S, ψ, _, hSΩ, _, hψ, hψs, hψS, hunif, hder⟩ :=
    Euclidean.exists_contDiff_compactSupport_tendstoUniformly_weakGrad hΩ hφ hφs hφΩ hφw
  let D (k : ℕ) (j : Fin d) (x : E) := fderiv ℝ (ψ k) x (EuclideanSpace.single j 1)
  have hD (k : ℕ) (j : Fin d) : MemLp (D k j) 2 μ :=
    ((((hψ k).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((hψs k).fderiv_apply ℝ (EuclideanSpace.single j 1))).restrict Ω
  have hsourceI {v : E → F} (hv : Continuous v) (hvs : HasCompactSupport v) (j : Fin d) :
      Integrable (fun x => (fderiv ℝ A (u x) (v x)) (G j x) (G j x)) μ := by
    obtain ⟨P, hP⟩ := hvs.exists_bound_of_continuous hv
    have hm := aestronglyMeasurable_clm_apply_variable hDAm hv.aestronglyMeasurable
    have hb : ∀ᵐ x ∂μ, ‖fderiv ℝ A (u x) (v x)‖ ≤ C * P := by
      filter_upwards [hDAb] with x hx
      exact ((fderiv ℝ A (u x)).le_opNorm (v x)).trans
        (mul_le_mul hx (hP x) (norm_nonneg _) hC)
    exact integrable_bilinear_of_apply_aestronglyMeasurable
      (fun x => fderiv ℝ A (u x) (v x))
      (fun a b => (hm.apply_continuousLinearMap a).apply_continuousLinearMap b) hb (hG j) (hG j)
  have hprincipalI {v : E → F} (hv : MemLp v 2 μ) (j : Fin d) :
      Integrable (fun x => A (u x) (G j x) (v x)) μ :=
    integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (u x))
      (fun a b => (hAm.apply_continuousLinearMap a).apply_continuousLinearMap b) hAb (hG j) hv
  obtain ⟨P₀, hP₀⟩ := hφs.exists_bound_of_continuous hφ
  let P : ℝ := max P₀ 0
  have hφb (x : E) : ‖φ x‖ ≤ P := (hP₀ x).trans (le_max_left _ _)
  have hψb : ∀ᶠ k in atTop, ∀ x, ‖ψ k x‖ ≤ P + 1 := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif 1 zero_lt_one] with k hk
    intro x
    have hx : ‖ψ k x - φ x‖ < 1 := by
      simpa only [dist_eq_norm, norm_sub_rev] using hk x
    calc
      ‖ψ k x‖ ≤ ‖ψ k x - φ x‖ + ‖φ x‖ := by
        simpa only [sub_add_cancel] using norm_add_le (ψ k x - φ x) (φ x)
      _ ≤ P + 1 := by linarith [hφb x]
  have hsourceLim (j : Fin d) : Tendsto (fun k =>
      ∫ x, (fderiv ℝ A (u x) (ψ k x)) (G j x) (G j x) ∂μ) atTop
      (𝓝 (∫ x, (fderiv ℝ A (u x) (φ x)) (G j x) (G j x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => (C * (P + 1)) * ‖G j x‖ ^ 2)
    · exact Eventually.of_forall fun k =>
        (hsourceI (hψ k).continuous (hψs k) j).aestronglyMeasurable
    · filter_upwards [hψb] with k hk
      filter_upwards [hDAb] with x hx
      calc
        ‖(fderiv ℝ A (u x) (ψ k x)) (G j x) (G j x)‖ ≤
            ‖fderiv ℝ A (u x) (ψ k x)‖ * ‖G j x‖ * ‖G j x‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ (C * (P + 1)) * ‖G j x‖ ^ 2 := by
          have hb := ((fderiv ℝ A (u x)).le_opNorm (ψ k x)).trans
            (mul_le_mul hx (hk x) (norm_nonneg _) hC)
          calc
            _ ≤ (C * (P + 1)) * ‖G j x‖ * ‖G j x‖ := by gcongr
            _ = _ := by ring
    · exact ((hG j).norm.integrable_sq).const_mul (C * (P + 1))
    · exact Eventually.of_forall fun x =>
        (((fderiv ℝ A (u x)).continuous.clm_apply continuous_const).clm_apply
          continuous_const).tendsto (φ x) |>.comp (hunif.tendsto_at x)
  have hprincipalLim (j : Fin d) : Tendsto (fun k =>
      ∫ x, A (u x) (G j x) (D k j x) ∂μ) atTop
      (𝓝 (∫ x, A (u x) (G j x) (H j x) ∂μ)) :=
    tendsto_integral_bilinear_of_tendsto_eLpNorm (fun x => A (u x)) hAm hAb
      (hG j) (fun k => hD k j) (hH j) (hder j)
  let J (k : ℕ) := ∫ x, ∑ j : Fin d,
    ((fderiv ℝ A (u x) (ψ k x)) (G j x) (G j x) +
      2 * A (u x) (G j x) (D k j x)) ∂μ
  let J₀ := ∫ x, ∑ j : Fin d,
    ((fderiv ℝ A (u x) (φ x)) (G j x) (G j x) +
      2 * A (u x) (G j x) (H j x)) ∂μ
  have hJn (k : ℕ) : J k = ∑ j : Fin d,
      ((∫ x, (fderiv ℝ A (u x) (ψ k x)) (G j x) (G j x) ∂μ) +
        2 * ∫ x, A (u x) (G j x) (D k j x) ∂μ) := by
    dsimp only [J]
    have hi (j : Fin d) : Integrable (fun x =>
        (fderiv ℝ A (u x) (ψ k x)) (G j x) (G j x) +
          2 * A (u x) (G j x) (D k j x)) μ :=
      (hsourceI (hψ k).continuous (hψs k) j).add ((hprincipalI (hD k j) j).const_mul 2)
    rw [integral_finsetSum _ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add (hsourceI (hψ k).continuous (hψs k) j)
      ((hprincipalI (hD k j) j).const_mul 2), integral_const_mul]
  have hJ₀ : J₀ = ∑ j : Fin d,
      ((∫ x, (fderiv ℝ A (u x) (φ x)) (G j x) (G j x) ∂μ) +
        2 * ∫ x, A (u x) (G j x) (H j x) ∂μ) := by
    dsimp only [J₀]
    have hi (j : Fin d) : Integrable (fun x =>
        (fderiv ℝ A (u x) (φ x)) (G j x) (G j x) +
          2 * A (u x) (G j x) (H j x)) μ :=
      (hsourceI hφ hφs j).add ((hprincipalI (hH j) j).const_mul 2)
    rw [integral_finsetSum _ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add (hsourceI hφ hφs j) ((hprincipalI (hH j) j).const_mul 2), integral_const_mul]
  have hlim : Tendsto J atTop (𝓝 J₀) := by
    have heq : J = fun k => ∑ j : Fin d,
        ((∫ x, (fderiv ℝ A (u x) (ψ k x)) (G j x) (G j x) ∂μ) +
          2 * ∫ x, A (u x) (G j x) (D k j x) ∂μ) := funext hJn
    rw [heq, hJ₀]
    exact tendsto_finsetSum Finset.univ fun j _ =>
      (hsourceLim j).add ((hprincipalLim j).const_mul 2)
  have hzero (k : ℕ) : J k = 0 := hEL (ψ k) (hψ k) (hψs k) ((hψS k).trans hSΩ)
  have hz : Tendsto J atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr (fun k => (hzero k).symm)
  exact tendsto_nhds_unique hlim hz

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

private theorem metric_inverse_column_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {L : F → F} {U : Set F}
    (hU : IsOpen U) {y : F} (hy : y ∈ U)
    (hB : DifferentiableAt ℝ B y) (hL : DifferentiableAt ℝ L y)
    (ℓ : F →L[ℝ] ℝ) (hpair : ∀ x ∈ U, ∀ v, B x v (L x) = ℓ v) (v h : F) :
    (fderiv ℝ B y h) v (L y) + B y v (fderiv ℝ L y h) = 0 := by
  have hd := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)).clm_apply
    hL.hasFDerivAt).fderiv
  have heq : (fun x => B x v (L x)) =ᶠ[𝓝 y] (fun _ => ℓ v) := by
    filter_upwards [hU.mem_nhds hy] with x hx
    exact hpair x hx v
  have hzero : fderiv ℝ (fun x => B x v (L x)) y = 0 := by
    rw [heq.fderiv_eq]
    exact fderiv_const_apply (ℓ v)
  have he := congrArg (fun D : F →L[ℝ] ℝ => D h) hzero
  rw [hd] at he
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, zero_add, add_zero,
    map_zero, add_comm] using he

end DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.Analysis.Sobolev

variable {d n : ℕ}
local notation "P" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ (Fin n)

theorem integral_weakGradientColumn_test_deriv_eq_metric_connection
    {Ω : Set P} (hΩ : IsOpen Ω) {z : P → F} (hzc : ContinuousOn z Ω)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) Ω)
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {U K : Set F}
    (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hzK : ∀ᵐ x ∂volume.restrict Ω, z x ∈ K)
    (hEL : ∀ ψ : P → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ x in Ω, ∑ j : Fin d,
        ((fderiv ℝ B (z x) (ψ x))
          (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j) +
        2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
          (fderiv ℝ ψ x (EuclideanSpace.single j 1)))) = 0)
    (L : F → F) (hL : ContDiff ℝ 1 L) {C : ℝ} (hC : ∀ y, ‖fderiv ℝ L y‖ ≤ C)
    (ℓ : F →L[ℝ] ℝ) (hpair : ∀ y ∈ U, ∀ v, B y v (L y) = ℓ v)
    {x₀ : P} {ρ : ℝ} (hball : Metric.closedBall x₀ ρ ⊆ Ω)
    {ζ : P → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζball : tsupport ζ ⊆ Metric.ball x₀ ρ) :
    (∫ x in Metric.ball x₀ ρ, ∑ j : Fin d,
      (2 * (fderiv ℝ ζ x (EuclideanSpace.single j 1)) *
          ℓ (DeGiorgi.weakGradientColumn hz x j) -
        ζ x * (2 * (fderiv ℝ B (z x) (DeGiorgi.weakGradientColumn hz x j))
            (DeGiorgi.weakGradientColumn hz x j) (L (z x)) -
          (fderiv ℝ B (z x) (L (z x)))
            (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j)))) = 0 := by
  classical
  let S := Metric.ball x₀ ρ
  have hSΩ : S ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  let hzs (i : Fin n) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hSΩ (hz i)
  have hzKs : ∀ᵐ x ∂volume.restrict S, z x ∈ K :=
    ae_mono (Measure.restrict_mono_set volume hSΩ) hzK
  have hELs : ∀ ψ : P → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      (∫ x in S, ∑ j : Fin d,
        ((fderiv ℝ B (z x) (ψ x))
          (DeGiorgi.weakGradientColumn hzs x j) (DeGiorgi.weakGradientColumn hzs x j) +
        2 * B (z x) (DeGiorgi.weakGradientColumn hzs x j)
          (fderiv ℝ ψ x (EuclideanSpace.single j 1)))) = 0 := by
    intro ψ hψ hψc hψS
    have h := hEL ψ hψ hψc (hψS.trans hSΩ)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hSΩ] at h
    · exact h
    · intro x hx
      have hxψ : x ∉ tsupport ψ := fun hx' => hx.2 (hψS hx')
      rw [image_eq_zero_of_notMem_tsupport hxψ, fderiv_of_notMem_tsupport ℝ hxψ]
      simp
  obtain ⟨hφc, hφs, hφsupp, hφ, hφgrad⟩ :=
    Euclidean.exists_memW1pWitnesses_smul_comp_contDiff_on_ball hΩ hzc hz L hL hC hball hζ hζball
  have hzero := integral_metric_energy_variation_eq_zero_of_continuous_test
    Metric.isOpen_ball hzs hU hB hK hKU hzKs hELs hφc hφs (hφsupp.trans hζball) hφ
  rw [← hzero]
  apply integral_congr_ae
  filter_upwards [hzKs] with x hx
  apply Finset.sum_congr rfl
  intro j _
  have hφg : DeGiorgi.weakGradientColumn hφ x j =
      ζ x • fderiv ℝ L (z x) (DeGiorgi.weakGradientColumn hz x j) +
        (fderiv ℝ ζ x (EuclideanSpace.single j 1)) • L (z x) := hφgrad x j
  rw [hφg]
  have hD := metric_inverse_column_derivative hU (hKU hx)
    ((hB.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt one_ne_zero)
    (hL.differentiable one_ne_zero (z x)) ℓ hpair
    (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j)
  change (2 * _ * _ - ζ x * (2 * _ - _)) =
    (fderiv ℝ B (z x) (ζ x • L (z x)))
      (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j) +
      2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
        (ζ x • fderiv ℝ L (z x) (DeGiorgi.weakGradientColumn hz x j) +
          (fderiv ℝ ζ x (EuclideanSpace.single j 1)) • L (z x))
  rw [map_smul, smul_apply, smul_apply,
    map_add, map_smul, map_smul, hpair _ (hKU hx)]
  simp only [smul_eq_mul]
  have hDz := congrArg (fun q : ℝ => ζ x * q) hD
  nlinarith [hDz]

end DifferentialGeometry.Analysis.Sobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/MetricEnergy/WeakTests.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/ChartMetric.lean ======
section


noncomputable section

open Bundle Set Filter Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension

private theorem sum_smul_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i, v i • EuclideanSpace.single i 1) = v := by
  classical
  ext i
  simp [Pi.single_apply]

private theorem bilin_eq_sum_single {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] G)
    (u v : EuclideanSpace ℝ (Fin n)) :
    B u v = ∑ i, ∑ j, (u i * v j) • B (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) := by
  calc
    B u v = B (∑ i, u i • EuclideanSpace.single i 1)
        (∑ j, v j • EuclideanSpace.single j 1) := by rw [sum_smul_single, sum_smul_single]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem pullbackMetricCoefficients_inverse_chart_single
    (g : SmoothRiemannianMetric I M) (p : M) {y : Eucl}
    (hy : y ∈ chartTargetEuclid (I := I) p)
    (i j : Fin (Module.finrank ℝ E)) :
    let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
    pullbackMetricCoefficients g ψ y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      gramOnEuclid g p i j y := by
  let chart := extChartAtPartialDiffeomorph I ∞ p
  let ψ : Eucl → M := fun z => chart.symm ((toEuclidean (E := E)).symm z)
  have hyt : (toEuclidean (E := E)).symm y ∈ chart.target := toEuclidean_symm_mem_target hy
  have hψ : MDifferentiableAt 𝓘(ℝ, E) I chart.symm ((toEuclidean (E := E)).symm y) :=
    (chart.contMDiffOn_invFun.contMDiffAt (chart.open_target.mem_nhds hyt)).mdifferentiableAt
      (by simp)
  have hd : (mfderiv 𝓘(ℝ, Eucl) I ψ y : Eucl →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) I chart.symm ((toEuclidean (E := E)).symm y) : E →L[ℝ] E).comp
        (toEuclidean (E := E)).symm.toContinuousLinearMap := by
    have hc := mfderiv_comp y hψ
      (toEuclidean (E := E)).symm.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at hc
    exact hc
  have hsource : ψ y ∈ (chartAt H p).source := by
    change (extChartAt I p).symm ((toEuclidean (E := E)).symm y) ∈ (chartAt H p).source
    simpa only [extChartAt_source] using (extChartAt I p).map_target hyt
  have htriv : (trivializationAt E (TangentSpace I) p).symmL ℝ (ψ y) =
      mfderiv 𝓘(ℝ, E) I chart.symm ((toEuclidean (E := E)).symm y) := by
    rw [TangentBundle.symmL_trivializationAt hsource]
    change mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I)
      (extChartAt I p ((extChartAt I p).symm ((toEuclidean (E := E)).symm y))) = _
    rw [(extChartAt I p).right_inv hyt, I.range_eq_univ, mfderivWithin_univ]
    rfl
  change (g.inner (ψ y) : E →L[ℝ] E →L[ℝ] ℝ)
    (mfderiv 𝓘(ℝ, Eucl) I ψ y (EuclideanSpace.single i 1))
    (mfderiv 𝓘(ℝ, Eucl) I ψ y (EuclideanSpace.single j 1)) = _
  rw [hd]
  change (g.inner (ψ y) : E →L[ℝ] E →L[ℝ] ℝ)
    (mfderiv 𝓘(ℝ, E) I chart.symm ((toEuclidean (E := E)).symm y)
      ((toEuclidean (E := E)).symm (EuclideanSpace.single i 1)))
    (mfderiv 𝓘(ℝ, E) I chart.symm ((toEuclidean (E := E)).symm y)
      ((toEuclidean (E := E)).symm (EuclideanSpace.single j 1))) = _
  rw [← htriv, ← chartModelBasis_apply, ← chartModelBasis_apply]
  rfl

omit [I.Boundaryless] in
theorem fderiv_gramOnEuclid_single
    (g : SmoothRiemannianMetric I M) (p : M)
    (i j k : Fin (Module.finrank ℝ E)) (y : Eucl) :
    fderiv ℝ (gramOnEuclid g p i j) y (EuclideanSpace.single k 1) =
      partialDeriv k (chartGramOnE g p i j) ((toEuclidean (E := E)).symm y) := by
  change fderiv ℝ (chartGramOnE g p i j ∘ (toEuclidean (E := E)).symm) y
    (EuclideanSpace.single k 1) = _
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    partialDeriv, chartModelBasis_apply]
  rfl

theorem fderiv_pullbackMetricCoefficients_inverse_chart_single
    (g : SmoothRiemannianMetric I M) (p : M) {y : Eucl}
    (hy : y ∈ chartTargetEuclid (I := I) p)
    (i j k : Fin (Module.finrank ℝ E)) :
    let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
    fderiv ℝ (pullbackMetricCoefficients g ψ) y (EuclideanSpace.single k 1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      partialDeriv k (chartGramOnE g p i j) ((toEuclidean (E := E)).symm y) := by
  let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
  have hB := contDiffOn_pullback_metric_coefficients g (chartTargetEuclid_isOpen p)
    (contMDiffOn_chart_symm p)
  have hBd : DifferentiableAt ℝ (pullbackMetricCoefficients g ψ) y :=
    (hB.contDiffAt ((chartTargetEuclid_isOpen p).mem_nhds hy)).differentiableAt (by simp)
  have heq : (fun z => pullbackMetricCoefficients g ψ z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =ᶠ[𝓝 y]
      gramOnEuclid g p i j := by
    filter_upwards [(chartTargetEuclid_isOpen p).mem_nhds hy] with z hz
    exact pullbackMetricCoefficients_inverse_chart_single g p hz i j
  have hd := ((hBd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single i 1) y)).clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single j 1) y)).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hd
  have hval := congrArg (fun L : Eucl →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
    (heq.fderiv_eq.symm.trans hd)
  simpa only [ContinuousLinearMap.flip_apply] using
    hval.symm.trans (fderiv_gramOnEuclid_single g p i j k y)

theorem chartChristoffel_eq_inverse_chart_metric_derivative
    (g : SmoothRiemannianMetric I M) (p : M) {y : Eucl}
    (hy : y ∈ chartTargetEuclid (I := I) p)
    (i j k : Fin (Module.finrank ℝ E)) :
    let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
    let B := pullbackMetricCoefficients g ψ
    chartChristoffel g p i j k ((toEuclidean (E := E)).symm y) =
      (1 / 2 : ℝ) * ∑ l, invGramOnEuclid g p k l y *
        (fderiv ℝ B y (EuclideanSpace.single i 1)
            (EuclideanSpace.single l 1) (EuclideanSpace.single j 1) +
         fderiv ℝ B y (EuclideanSpace.single j 1)
            (EuclideanSpace.single l 1) (EuclideanSpace.single i 1) -
         fderiv ℝ B y (EuclideanSpace.single l 1)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  dsimp only
  simp only [fderiv_pullbackMetricCoefficients_inverse_chart_single g p hy]
  rfl

theorem fderiv_invGramOnEuclid_single
    (g : SmoothRiemannianMetric I M) (p : M) {y : Eucl}
    (hy : y ∈ chartTargetEuclid (I := I) p)
    (i j k : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (invGramOnEuclid g p i j) y (EuclideanSpace.single k 1) =
      -∑ a, ∑ b, invGramOnEuclid g p i a y * invGramOnEuclid g p b j y *
        fderiv ℝ (gramOnEuclid g p a b) y (EuclideanSpace.single k 1) := by
  have hyt : (toEuclidean (E := E)).symm y ∈ interior (extChartAt I p).target := by
    rw [(isOpen_extChartAt_target (I := I) p).interior_eq]
    exact toEuclidean_symm_mem_target hy
  have hd : fderiv ℝ (invGramOnEuclid g p i j) y (EuclideanSpace.single k 1) =
      partialDeriv k (chartInvGramOnE g p i j) ((toEuclidean (E := E)).symm y) := by
    change fderiv ℝ (chartInvGramOnE g p i j ∘ (toEuclidean (E := E)).symm) y
      (EuclideanSpace.single k 1) = _
    rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearMap.comp_apply,
      partialDeriv, chartModelBasis_apply]
    rfl
  rw [hd, partialDeriv_chartInvGramOnE_eq g p _ k i j hyt]
  simp only [fderiv_gramOnEuclid_single]
  rfl

theorem pullbackMetricCoefficients_inverse_chart_invGram_column
    (g : SmoothRiemannianMetric I M) (p : M) {y : Eucl}
    (hy : y ∈ chartTargetEuclid (I := I) p)
    (k : Fin (Module.finrank ℝ E)) (v : Eucl) :
    let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
    let L : Eucl := WithLp.toLp 2 (fun i => invGramOnEuclid g p i k y)
    pullbackMetricCoefficients g ψ y v L = v k := by
  classical
  let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
  let B := pullbackMetricCoefficients g ψ y
  let L : Eucl := WithLp.toLp 2 (fun i => invGramOnEuclid g p i k y)
  have hyt := toEuclidean_symm_mem_target (I := I) hy
  have hbase := extChartAt_symm_mem_trivializationAt_baseSet p hyt
  have hrow (i : Fin (Module.finrank ℝ E)) :
      B (EuclideanSpace.single i 1) L = if i = k then 1 else 0 := by
    calc
      _ = ∑ j, invGramOnEuclid g p j k y *
          B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        rw [← sum_smul_single L, map_sum]
        simp only [map_smul, smul_eq_mul]
        rfl
      _ = ∑ j, gramOnEuclid g p i j y * invGramOnEuclid g p j k y := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pullbackMetricCoefficients_inverse_chart_single g p hy i j]
        ring
      _ = if i = k then 1 else 0 := by
        change (chartGramMatrix g p _ * chartInvGramMatrix g p _) i k = _
        rw [chartGramMatrix_mul_chartInvGramMatrix g p hbase, Matrix.one_apply]
  change B v L = v k
  calc
    _ = ∑ i, v i * B (EuclideanSpace.single i 1) L := by
      conv_lhs => rw [← sum_smul_single v, map_sum]
      simp only [map_smul, sum_apply, smul_apply, smul_eq_mul]
    _ = v k := by simp only [hrow]; simp

theorem chartChristoffel_contraction_eq_inverse_chart_metric_derivative
    (g : SmoothRiemannianMetric I M) (p : M) {y : Eucl}
    (hy : y ∈ chartTargetEuclid (I := I) p)
    (k : Fin (Module.finrank ℝ E)) (v : Eucl) :
    let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
    let B := pullbackMetricCoefficients g ψ
    let L : Eucl := WithLp.toLp 2 (fun i => invGramOnEuclid g p i k y)
    (∑ i, ∑ j, chartChristoffel g p i j k ((toEuclidean (E := E)).symm y) * v i * v j) =
      fderiv ℝ B y v v L - (1 / 2 : ℝ) * fderiv ℝ B y L v v := by
  classical
  let ψ : Eucl → M := fun z => (extChartAt I p).symm ((toEuclidean (E := E)).symm z)
  let B := pullbackMetricCoefficients g ψ
  let D := fderiv ℝ B y
  let L : Eucl := WithLp.toLp 2 (fun i => invGramOnEuclid g p i k y)
  have hsym (a b c : Fin (Module.finrank ℝ E)) :
      D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) =
      D (EuclideanSpace.single a 1) (EuclideanSpace.single c 1) (EuclideanSpace.single b 1) := by
    change fderiv ℝ (pullbackMetricCoefficients g ψ) y _ _ _ = _
    rw [fderiv_pullbackMetricCoefficients_inverse_chart_single g p hy,
      fderiv_pullbackMetricCoefficients_inverse_chart_single g p hy]
    congr 1
    exact funext (chartGramOnE_symm g p b c)
  have hinv (l : Fin (Module.finrank ℝ E)) :
      invGramOnEuclid g p k l y = invGramOnEuclid g p l k y :=
    chartInvGramOnE_symm g p k l ((toEuclidean (E := E)).symm y)
  have hΓ (i j : Fin (Module.finrank ℝ E)) :
      chartChristoffel g p i j k ((toEuclidean (E := E)).symm y) =
        MetricKoszul.koszulCov D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) L := by
    calc
      _ = ∑ l, invGramOnEuclid g p l k y *
          MetricKoszul.koszulCov D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
            (EuclideanSpace.single l 1) := by
        rw [chartChristoffel_eq_inverse_chart_metric_derivative g p hy, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        change (1 / 2 : ℝ) * (invGramOnEuclid g p k l y *
          (D (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) (EuclideanSpace.single j 1) +
           D (EuclideanSpace.single j 1) (EuclideanSpace.single l 1) (EuclideanSpace.single i 1) -
           D (EuclideanSpace.single l 1) (EuclideanSpace.single i 1)
             (EuclideanSpace.single j 1))) = _
        rw [hinv, hsym i l j, hsym j l i, MetricKoszul.koszul_cov_apply]
        ring
      _ = _ := by
        conv_rhs => rw [← sum_smul_single L, map_sum]
        simp only [map_smul, smul_eq_mul]
        rfl
  have hsum := congrArg (fun A : Eucl →L[ℝ] ℝ => A L)
    (bilin_eq_sum_single (MetricKoszul.koszulCovCLM D) v v)
  simp only [sum_apply, smul_apply, smul_eq_mul, MetricKoszul.koszul_cov_clm_apply] at hsum
  change (∑ i, ∑ j, chartChristoffel g p i j k ((toEuclidean (E := E)).symm y) * v i * v j) =
    D v v L - (1 / 2 : ℝ) * D L v v
  calc
    _ = ∑ i, ∑ j, (v i * v j) * MetricKoszul.koszulCov D
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) L := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hΓ]
      ring
    _ = MetricKoszul.koszulCov D v v L := hsum.symm
    _ = _ := by rw [MetricKoszul.koszul_cov_apply]; ring

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/ChartMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/WeakEquation.lean ======
section


noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev
open scoped Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "P" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem integral_weak_chart_gradient_test_eq_christoffel
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {x₀ : P} {ρ : ℝ} {z : P → F}
    (hzc : ContinuousOn z (Metric.closedBall x₀ ρ))
    (hzmap : MapsTo z (Metric.closedBall x₀ ρ) (chartTargetEuclid (I := 𝓘(ℝ, E)) p))
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball x₀ ρ))
    (hEL :
      let Ψ : F → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
      let B := pullbackMetricCoefficients g Ψ
      ∀ φ : P → F, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x₀ ρ →
        (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
          ((fderiv ℝ B (z x) (φ x)) (DeGiorgi.weakGradientColumn hz x j)
              (DeGiorgi.weakGradientColumn hz x j) +
            2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
              (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0)
    (k : Fin (Module.finrank ℝ E)) {ζ : P → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζsupp : tsupport ζ ⊆ Metric.ball x₀ ρ) :
    (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
      ((DeGiorgi.weakGradientColumn hz x j) k *
          fderiv ℝ ζ x (EuclideanSpace.single j 1) -
        ζ x * ∑ a, ∑ b,
          chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
            (DeGiorgi.weakGradientColumn hz x j) a *
            (DeGiorgi.weakGradientColumn hz x j) b)) = 0 := by
  classical
  let U := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  let Ψ : F → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
  let B := pullbackMetricCoefficients g Ψ
  let K := z '' Metric.closedBall x₀ ρ
  have hK : IsCompact K := (isCompact_closedBall x₀ ρ).image_of_continuousOn hzc
  have hKU : K ⊆ U := by rintro y ⟨x, hx, rfl⟩; exact hzmap hx
  have hU : IsOpen U := chartTargetEuclid_isOpen p
  have hB : ContDiffOn ℝ 1 B U :=
    (contDiffOn_pullback_metric_coefficients g hU (contMDiffOn_chart_symm p)).of_le (by simp)
  let L₀ : F → F := fun y => WithLp.toLp 2 (fun i => invGramOnEuclid g p i k y)
  have hL₀ : ContDiffOn ℝ ∞ L₀ U := by
    exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i => invGramOnEuclid_contDiffOn g p i k)
  obtain ⟨L, hL, hLc, hLeq⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact
      hK hU hKU hL₀
  obtain ⟨C, hC⟩ := (hL.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hLc.fderiv (𝕜 := ℝ))
  have hnear := hLeq.and (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨W, hW, hKW, hWprop⟩ := eventually_nhdsSet_iff_exists.mp hnear
  have hWU : W ⊆ U := fun y hy => (hWprop y hy).2
  have hpair (y : F) (hy : y ∈ W) (v : F) : B y v (L y) = v k := by
    rw [(hWprop y hy).1]
    exact pullbackMetricCoefficients_inverse_chart_invGram_column g p (hWU hy) k v
  have hzK : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ ρ), z x ∈ K := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact mem_image_of_mem z (Metric.ball_subset_closedBall hx)
  obtain ⟨a, haρ, hζa⟩ := exists_lt_subset_ball (isClosed_tsupport ζ) hζsupp
  have hzero := integral_weakGradientColumn_test_deriv_eq_metric_connection
    Metric.isOpen_ball (hzc.mono Metric.ball_subset_closedBall) hz hW (hB.mono hWU)
    hK hKW hzK (fun φ hφ _ hφsupp => hEL φ hφ hφsupp) L (hL.of_le (by simp)) hC
    (EuclideanSpace.proj k) hpair (Metric.closedBall_subset_ball haρ) hζ hζa
  let Γ (x : P) (j : Fin 2) := ∑ a, ∑ b,
    chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
      (DeGiorgi.weakGradientColumn hz x j) a * (DeGiorgi.weakGradientColumn hz x j) b
  have hrewrite :
      (fun x => ∑ j : Fin 2,
        (2 * (fderiv ℝ ζ x (EuclideanSpace.single j 1)) *
            (DeGiorgi.weakGradientColumn hz x j) k -
          ζ x * (2 * (fderiv ℝ B (z x) (DeGiorgi.weakGradientColumn hz x j))
              (DeGiorgi.weakGradientColumn hz x j) (L (z x)) -
            (fderiv ℝ B (z x) (L (z x)))
              (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j)))) =ᵐ[
        volume.restrict (Metric.ball x₀ a)]
      (fun x => 2 * ∑ j : Fin 2,
        ((DeGiorgi.weakGradientColumn hz x j) k *
          fderiv ℝ ζ x (EuclideanSpace.single j 1) - ζ x * Γ x j)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hxK : z x ∈ K := mem_image_of_mem z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball haρ.le hx))
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hΓ := chartChristoffel_contraction_eq_inverse_chart_metric_derivative
      g p (hKU hxK) k (DeGiorgi.weakGradientColumn hz x j)
    change Γ x j = _ at hΓ
    have hLx : L (z x) = L₀ (z x) := (hWprop (z x) (hKW hxK)).1
    rw [hLx]
    dsimp only [L₀] at ⊢ hΓ
    change Γ x j = fderiv ℝ B (z x) _ _ _ - (1 / 2 : ℝ) * fderiv ℝ B (z x) _ _ _ at hΓ
    have hΓζ := congrArg (fun t : ℝ => ζ x * t) hΓ
    nlinarith [hΓζ]
  change (∫ x in Metric.ball x₀ a, ∑ j : Fin 2,
    (2 * (fderiv ℝ ζ x (EuclideanSpace.single j 1)) * (DeGiorgi.weakGradientColumn hz x j) k -
      ζ x * (2 * (fderiv ℝ B (z x) (DeGiorgi.weakGradientColumn hz x j))
          (DeGiorgi.weakGradientColumn hz x j) (L (z x)) -
        (fderiv ℝ B (z x) (L (z x)))
          (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j)))) = 0 at hzero
  rw [integral_congr_ae hrewrite, integral_const_mul] at hzero
  have hsmall : (∫ x in Metric.ball x₀ a, ∑ j : Fin 2,
      ((DeGiorgi.weakGradientColumn hz x j) k * fderiv ℝ ζ x (EuclideanSpace.single j 1) -
        ζ x * Γ x j)) = 0 := by linarith
  change (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
      ((DeGiorgi.weakGradientColumn hz x j) k * fderiv ℝ ζ x (EuclideanSpace.single j 1) -
        ζ x * Γ x j)) = 0
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet
    (Metric.ball_subset_ball haρ.le)]
  · exact hsmall
  · intro x hx
    have hxζ : x ∉ tsupport ζ := fun hx' => hx.2 (hζa hx')
    rw [image_eq_zero_of_notMem_tsupport hxζ, fderiv_of_notMem_tsupport ℝ hxζ]
    simp

theorem integrable_christoffel_weakGradientColumn_sum
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {x₀ : P} {ρ : ℝ} {z : P → F}
    (hzc : ContinuousOn z (Metric.closedBall x₀ ρ))
    (hzmap : MapsTo z (Metric.closedBall x₀ ρ) (chartTargetEuclid (I := 𝓘(ℝ, E)) p))
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball x₀ ρ))
    (k : Fin (Module.finrank ℝ E)) :
    IntegrableOn (fun x => ∑ j : Fin 2, ∑ a, ∑ b,
      chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
        (DeGiorgi.weakGradientColumn hz x j) a *
        (DeGiorgi.weakGradientColumn hz x j) b) (Metric.ball x₀ ρ) := by
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro a _
  apply integrable_finsetSum
  intro b _
  have hc : ContinuousOn (fun x => chartChristoffel g p a b k
      ((toEuclidean (E := E)).symm (z x))) (Metric.closedBall x₀ ρ) :=
    (chartChristoffel_contDiffOn_interior g p a b k).continuousOn.comp
      ((toEuclidean (E := E)).symm.continuous.comp_continuousOn hzc) (by
        intro x hx
        rw [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).interior_eq]
        exact toEuclidean_symm_mem_target (hzmap hx))
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ ρ).exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (fun x => chartChristoffel g p a b k
      ((toEuclidean (E := E)).symm (z x))) (volume.restrict (Metric.ball x₀ ρ)) :=
    (hc.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet
  have hi := ((hz a).weakGrad_component_memLp j).integrable_mul
    ((hz b).weakGrad_component_memLp j)
  have hb : ∀ᵐ x ∂volume.restrict (Metric.ball x₀ ρ),
      ‖chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x))‖ ≤ C := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hC x (Metric.ball_subset_closedBall hx)
  simpa only [DeGiorgi.weakGradientColumn, PiLp.toLp_apply, Pi.mul_apply, mul_assoc] using
    hi.bdd_mul hm hb

theorem integral_weak_chart_gradient_test_eq_integral_christoffel
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    {x₀ : P} {ρ : ℝ} {z : P → F}
    (hzc : ContinuousOn z (Metric.closedBall x₀ ρ))
    (hzmap : MapsTo z (Metric.closedBall x₀ ρ) (chartTargetEuclid (I := 𝓘(ℝ, E)) p))
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball x₀ ρ))
    (hEL :
      let Ψ : F → M := fun y => (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
      let B := pullbackMetricCoefficients g Ψ
      ∀ φ : P → F, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x₀ ρ →
        (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
          ((fderiv ℝ B (z x) (φ x)) (DeGiorgi.weakGradientColumn hz x j)
              (DeGiorgi.weakGradientColumn hz x j) +
            2 * B (z x) (DeGiorgi.weakGradientColumn hz x j)
              (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0)
    (k : Fin (Module.finrank ℝ E)) {ζ : P → ℝ}
    (hζ : ContDiff ℝ ∞ ζ) (hζsupp : tsupport ζ ⊆ Metric.ball x₀ ρ) :
    (∫ x in Metric.ball x₀ ρ, ∑ j : Fin 2,
      (DeGiorgi.weakGradientColumn hz x j) k *
        fderiv ℝ ζ x (EuclideanSpace.single j 1)) =
      ∫ x in Metric.ball x₀ ρ, ζ x * (∑ j : Fin 2, ∑ a, ∑ b,
        chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x)) *
          (DeGiorgi.weakGradientColumn hz x j) a *
          (DeGiorgi.weakGradientColumn hz x j) b) := by
  have hζs : HasCompactSupport ζ :=
    (isCompact_closedBall x₀ ρ).of_isClosed_subset (isClosed_tsupport ζ)
      (hζsupp.trans Metric.ball_subset_closedBall)
  have hi : IntegrableOn (fun x => ∑ j : Fin 2,
      (DeGiorgi.weakGradientColumn hz x j) k * fderiv ℝ ζ x (EuclideanSpace.single j 1))
      (Metric.ball x₀ ρ) := by
    apply integrable_finsetSum
    intro j _
    have hdζ : MemLp (fun x => fderiv ℝ ζ x (EuclideanSpace.single j 1)) 2
        (volume.restrict (Metric.ball x₀ ρ)) :=
      (((hζ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hζs.fderiv_apply ℝ (EuclideanSpace.single j 1))).restrict _
    exact ((hz k).weakGrad_component_memLp j).integrable_mul hdζ
  obtain ⟨C, hC⟩ := hζ.continuous.bounded_above_of_compact_support hζs
  have hj := (integrable_christoffel_weakGradientColumn_sum g p hzc hzmap hz k).bdd_mul
    hζ.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have h := integral_weak_chart_gradient_test_eq_christoffel g p hzc hzmap hz hEL k hζ hζsupp
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [integral_sub hi hj] at h
  exact sub_eq_zero.mp h

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/WeakEquation.lean ======
