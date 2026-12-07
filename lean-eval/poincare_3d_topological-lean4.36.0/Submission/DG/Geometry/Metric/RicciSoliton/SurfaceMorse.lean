-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/CauchyPeak.lean, DifferentialGeometry/Topology/Morse/Riemannian.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceFlux.lean, DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceMorse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Submission.DG.Topology.Morse.Defs
import Submission.DG.Analysis.Integration.DivergenceTheorem.Global.Support
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import Submission.DG.Geometry.Operator.Gradient.NormSquared
import Submission.DG.Geometry.Metric.RicciSoliton.SurfaceIdentities
import Submission.DG.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Submission.DG.Geometry.Operator.HessianExtrema
import Submission.DG.Topology.Morse.CriticalPoints
import Submission.DG.Topology.Morse.RegularLevel.NoCriticalValues

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/CauchyPeak.lean ======
section


set_option autoImplicit false

noncomputable section

open Bornology Complex Filter MeasureTheory Real Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Integration

theorem tendsto_integral_regularized_inv_sq_smul_of_integrable_of_ae_lower_bound
    {α V : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup V] [NormedSpace Real V]
    {u : α → Real} {b : α → V} {δ : Real}
    (hu : AEMeasurable u μ) (hb : Integrable b μ)
    (hδ : 0 < δ) (huδ : ∀ᵐ x ∂μ, δ ≤ u x) :
    Tendsto
      (fun ε : Real => ∫ x, (ε * (u x + ε)⁻¹ ^ 2) • b x ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  let F : Real → α → V := fun ε x => (ε * (u x + ε)⁻¹ ^ 2) • b x
  have hF_meas : ∀ ε : Real, AEStronglyMeasurable (F ε) μ := by
    intro ε
    exact (((hu.add_const ε).inv.pow_const 2).const_mul ε).aestronglyMeasurable.smul
      hb.aestronglyMeasurable
  have hbound_integrable : Integrable (fun x => δ⁻¹ * ‖b x‖) μ := by
    simpa only [smul_eq_mul] using hb.norm.const_mul δ⁻¹
  have hbound : ∀ᶠ ε : Real in 𝓝[>] 0,
      ∀ᵐ x ∂μ, ‖F ε x‖ ≤ δ⁻¹ * ‖b x‖ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    filter_upwards [huδ] with x hx
    have hu_pos : 0 < u x := hδ.trans_le hx
    have hden_pos : 0 < u x + ε := add_pos hu_pos hε
    have hscalar_nonneg : 0 ≤ ε * (u x + ε)⁻¹ ^ 2 :=
      mul_nonneg hε.le (sq_nonneg _)
    have hscalar_le : ε * (u x + ε)⁻¹ ^ 2 ≤ δ⁻¹ := by
      calc
        ε * (u x + ε)⁻¹ ^ 2 ≤ (u x + ε) * (u x + ε)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu_pos.le) (sq_nonneg _)
        _ = (u x + ε)⁻¹ := by field_simp
        _ ≤ δ⁻¹ := (inv_le_inv₀ hden_pos hδ).2
          (hx.trans (le_add_of_nonneg_right hε.le))
    calc
      ‖F ε x‖ = (ε * (u x + ε)⁻¹ ^ 2) * ‖b x‖ := by
        change ‖(ε * (u x + ε)⁻¹ ^ 2) • b x‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscalar_nonneg]
      _ ≤ δ⁻¹ * ‖b x‖ :=
        mul_le_mul_of_nonneg_right hscalar_le (norm_nonneg _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun ε => F ε x) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [huδ] with x hx
    have hu_ne : u x ≠ 0 := ne_of_gt (hδ.trans_le hx)
    have hε : Tendsto (fun ε : Real => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun ε : Real => u x + ε) (𝓝[>] 0) (𝓝 (u x)) :=
      by simpa only [add_zero] using tendsto_const_nhds.add hε
    have hscalar : Tendsto (fun ε : Real => ε * (u x + ε)⁻¹ ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_mul] using hε.mul ((hden.inv₀ hu_ne).pow 2)
    simpa only [F, zero_smul] using hscalar.smul_const (b x)
  simpa only [F, integral_zero] using
    tendsto_integral_filter_of_dominated_convergence
      (fun x => δ⁻¹ * ‖b x‖)
      (Filter.Eventually.of_forall hF_meas) hbound hbound_integrable hlim

def cauchyPeak (z : Complex) : Real :=
  (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹

private theorem integral_radial_cauchyPeak :
    ∫ r in Ioi (0 : Real), r * (1 + r ^ 2)⁻¹ ^ 2 = 1 / 2 := by
  let F : Real → Real := fun r => -(1 / 2) * (1 + r ^ 2)⁻¹
  let F' : Real → Real := fun r => r * (1 + r ^ 2)⁻¹ ^ 2
  have hderiv : ∀ r ∈ Ici (0 : Real), HasDerivAt F (F' r) r := by
    intro r hr
    have hbase : HasDerivAt (fun s : Real => 1 + s ^ 2) (2 * r) r := by
      have hsum := (hasDerivAt_const (x := r) (c := (1 : Real))).add
        ((hasDerivAt_id r).mul (hasDerivAt_id r))
      have hfun : ((fun _ : Real => 1) + id * id) =
          (fun s : Real => 1 + s ^ 2) := by
        funext s
        simp only [Pi.add_apply, Pi.mul_apply, id_eq, pow_two]
      rw [hfun] at hsum
      simpa only [zero_add, one_mul, mul_one, id_eq, two_mul] using hsum
    have hne : 1 + r ^ 2 ≠ 0 := by positivity
    have hinv := hbase.inv hne
    have hmul := hinv.const_mul (-(1 / 2 : Real))
    have hmul' : HasDerivAt
        (fun s : Real => -(1 / 2) * (1 + s ^ 2)⁻¹)
        (-(1 / 2) * (-(2 * r) / (1 + r ^ 2) ^ 2)) r := hmul
    change HasDerivAt (fun s : Real => -(1 / 2) * (1 + s ^ 2)⁻¹)
      (r * (1 + r ^ 2)⁻¹ ^ 2) r
    convert hmul' using 1
    field_simp
  have hnonneg : ∀ r ∈ Ioi (0 : Real), 0 ≤ F' r := by
    intro r hr
    dsimp [F']
    exact mul_nonneg hr.le (sq_nonneg _)
  have hden : Tendsto (fun r : Real => 1 + r ^ 2) atTop atTop := by
    exact tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by norm_num))
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hinv : Tendsto (fun r : Real => (1 + r ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa [F] using hinv.const_mul (-(1 / 2 : Real))
  have hmain := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    hderiv hnonneg hlim
  simpa [F, F'] using hmain

theorem cauchyPeak_nonneg (z : Complex) : 0 ≤ cauchyPeak z := by
  dsimp [cauchyPeak]
  positivity

theorem integral_cauchyPeak : ∫ z : Complex, cauchyPeak z = 1 := by
  calc
    ∫ z : Complex, cauchyPeak z =
        ∫ p in polarCoord.target,
          p.1 * cauchyPeak (Complex.polarCoord.symm p) := by
      simpa [smul_eq_mul] using
        (Complex.integral_comp_polarCoord_symm cauchyPeak).symm
    _ = (∫ r in Ioi (0 : Real), r * (1 + r ^ 2)⁻¹ ^ 2) *
        ∫ _ in Ioo (-Real.pi) Real.pi, Real.pi⁻¹ := by
      change (∫ p in Ioi (0 : Real) ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 * cauchyPeak (Complex.polarCoord.symm p)) = _
      rw [← MeasureTheory.setIntegral_prod_mul,
        MeasureTheory.Measure.volume_eq_prod]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      intro p hp
      dsimp [cauchyPeak]
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      field_simp [Real.pi_ne_zero]
    _ = 1 := by
      rw [integral_radial_cauchyPeak]
      rw [integral_const]
      have hvolume : MeasureTheory.volume.real (Ioo (-Real.pi) Real.pi) =
          2 * Real.pi := by
        rw [MeasureTheory.Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal]
        · ring
        · linarith [Real.pi_pos]
      simp only [MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, hvolume, smul_eq_mul]
      field_simp [Real.pi_ne_zero]

theorem cauchyPeak_decay :
    Tendsto (fun z : Complex => ‖z‖ ^ Module.finrank Real Complex * cauchyPeak z)
      (cobounded Complex) (𝓝 0) := by
  rw [Complex.finrank_real_complex]
  have hnorm : Tendsto (fun z : Complex => ‖z‖) (cobounded Complex) atTop :=
    tendsto_norm_cobounded_atTop
  have hscalar : Tendsto
      (fun r : Real => r ^ 2 * (Real.pi * (1 + r ^ 2) ^ 2)⁻¹)
      atTop (𝓝 0) := by
    have hzero : Tendsto (fun r : Real => (Real.pi * r ^ 2)⁻¹) atTop (𝓝 0) := by
      have hpow : Tendsto (fun r : Real => r ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num)
      have hmul : Tendsto (fun r : Real => Real.pi * r ^ 2) atTop atTop :=
        hpow.const_mul_atTop Real.pi_pos
      exact tendsto_inv_atTop_zero.comp hmul
    refine squeeze_zero' ?_ ?_ hzero
    · filter_upwards [eventually_gt_atTop (0 : Real)] with r hr
      positivity
    · filter_upwards [eventually_gt_atTop (0 : Real)] with r hr
      rw [inv_eq_one_div, inv_eq_one_div]
      rw [mul_one_div]
      change r ^ 2 / (Real.pi * (1 + r ^ 2) ^ 2) ≤
        1 / (Real.pi * r ^ 2)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        r ^ 2 * (Real.pi * r ^ 2) = Real.pi * (r ^ 2) ^ 2 := by ring
        _ ≤ Real.pi * (1 + r ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg r]) Real.pi_pos.le
        _ = 1 * (Real.pi * (1 + r ^ 2) ^ 2) := by ring
  apply (hscalar.comp hnorm).congr'
  exact Filter.Eventually.of_forall fun z => by
    simp only [Function.comp_apply, cauchyPeak]

theorem tendsto_integral_cauchyPeak_smul_of_integrable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V] [CompleteSpace V]
    {g : Complex → V} (hg : Integrable g) (hcont : ContinuousAt g 0) :
    Tendsto
      (fun c : Real => ∫ z : Complex,
        (c ^ 2 * cauchyPeak (c • z)) • g z)
      atTop (𝓝 (g 0)) := by
  simpa only [Complex.finrank_real_complex] using
    tendsto_integral_comp_smul_smul_of_integrable
      cauchyPeak_nonneg integral_cauchyPeak cauchyPeak_decay hg hcont

theorem tendsto_integral_regularized_quadratic_kernel_mul_of_integrable
    {a : Real} (ha : a ≠ 0) {g : Complex → Real}
    (hg : Integrable g) (hcont : ContinuousAt g 0) :
    Tendsto
      (fun c : Real => ∫ z : Complex,
        (a ^ 2 / c ^ 2) * g z *
          (a ^ 2 * ‖z‖ ^ 2 + a ^ 2 / c ^ 2)⁻¹ ^ 2)
      atTop (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  have hbase := tendsto_integral_cauchyPeak_smul_of_integrable hg hcont
  have hscaled := hbase.const_mul (Real.pi / a ^ 2)
  apply hscaled.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with c hc
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [smul_eq_mul]
  rw [cauchyPeak]
  rw [norm_smul]
  simp only [Real.norm_eq_abs, abs_of_pos hc]
  field_simp [ha, ne_of_gt hc, Real.pi_ne_zero]
  ring

theorem tendsto_integral_regularized_quadratic_kernel_mul_of_integrable_nhdsGT_zero
    {a : Real} (ha : a ≠ 0) {g : Complex → Real}
    (hg : Integrable g) (hcont : ContinuousAt g 0) :
    Tendsto
      (fun ε : Real => ∫ z : Complex,
        ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  let c : Real → Real := fun ε => |a| * (Real.sqrt ε)⁻¹
  have hsqrt_full : Tendsto (fun ε : Real => Real.sqrt ε) (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : Real)
  have hsqrt : Tendsto (fun ε : Real => Real.sqrt ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsqrt_full.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Real.sqrt_pos.2 hε
  have hc : Tendsto c (𝓝[>] 0) atTop := by
    exact (tendsto_inv_nhdsGT_zero.comp hsqrt).const_mul_atTop (abs_pos.2 ha)
  have hbase :=
    (tendsto_integral_regularized_quadratic_kernel_mul_of_integrable ha hg hcont).comp hc
  apply hbase.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  apply integral_congr_ae
  filter_upwards with z
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hscale : a ^ 2 / c ε ^ 2 = ε := by
    dsimp [c]
    field_simp [ha, ne_of_gt hsqrt_pos]
    rw [sq_abs, Real.sq_sqrt hε.le]
  rw [hscale]

theorem tendsto_integral_regularized_quadratic_kernel_mul_of_integrable_nhdsGT_zero_of_finrank_eq_two
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F] [MeasurableSpace F] [BorelSpace F]
    (hdim : Module.finrank Real F = 2)
    {a : Real} (ha : a ≠ 0) {g : F → Real}
    (hg : Integrable g volume) (hcont : ContinuousAt g 0) :
    Tendsto
      (fun ε : Real => ∫ z : F,
        ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2 ∂volume)
      (𝓝[>] 0) (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  let v : OrthonormalBasis (Fin 2) Real F :=
    (stdOrthonormalBasis Real F).reindex (finCongr hdim)
  let e : Complex ≃ₗᵢ[Real] F := Complex.isometryOfOrthonormal v
  have he_pres : MeasurePreserving e volume volume := e.measurePreserving
  have he_emb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hge : Integrable (g ∘ e) :=
    he_pres.integrable_comp_emb he_emb |>.mpr hg
  have hconte : ContinuousAt (g ∘ e) 0 := by
    have he_cont : ContinuousAt (e : Complex → F) (0 : Complex) := e.continuousAt
    have hcont' : ContinuousAt g (e 0) := by
      simpa only [map_zero] using hcont
    exact hcont'.comp (x := (0 : Complex)) he_cont
  have hbase :=
    tendsto_integral_regularized_quadratic_kernel_mul_of_integrable_nhdsGT_zero
      ha hge hconte
  have heq :
      (fun ε : Real => ∫ z : Complex,
        ε * (g ∘ e) z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2) =
      (fun ε : Real => ∫ z : F,
        ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2 ∂volume) := by
    funext ε
    simpa only [Function.comp_apply, LinearIsometryEquiv.norm_map] using
      he_pres.integral_comp he_emb
        (fun z : F => ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2)
  rw [heq] at hbase
  simpa only [Function.comp_apply, map_zero] using hbase

theorem tendsto_setIntegral_regularized_quadratic_kernel_mul_of_integrableOn_nhdsGT_zero_of_finrank_eq_two
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F] [MeasurableSpace F] [BorelSpace F]
    (hdim : Module.finrank Real F = 2)
    {a : Real} (ha : a ≠ 0) {s : Set F}
    (hs : MeasurableSet s) (h0 : s ∈ 𝓝 (0 : F))
    {g : F → Real} (hg : IntegrableOn g s volume) (hcont : ContinuousAt g 0) :
    Tendsto
      (fun ε : Real => ∫ z in s,
        ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2 ∂volume)
      (𝓝[>] 0) (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  have h0s : (0 : F) ∈ s := mem_of_mem_nhds h0
  have hindicator : s.indicator g =ᶠ[𝓝 (0 : F)] g := by
    filter_upwards [h0] with z hz
    rw [indicator_of_mem hz]
  have hbase :=
    tendsto_integral_regularized_quadratic_kernel_mul_of_integrable_nhdsGT_zero_of_finrank_eq_two
      hdim ha (hg.integrable_indicator hs) (hcont.congr_of_eventuallyEq hindicator)
  rw [indicator_of_mem h0s] at hbase
  apply hbase.congr'
  filter_upwards with ε
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ s
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz, mul_zero, zero_mul]

theorem tendsto_setIntegral_regularized_quadratic_kernel_mul_of_integrableOn_nhdsGT_zero
    {a : Real} (ha : a ≠ 0) {s : Set Complex}
    (hs : MeasurableSet s) (h0 : s ∈ 𝓝 (0 : Complex))
    {g : Complex → Real} (hg : IntegrableOn g s) (hcont : ContinuousAt g 0) :
    Tendsto
      (fun ε : Real => ∫ z in s,
        ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2)
      (𝓝[>] 0) (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  exact
    tendsto_setIntegral_regularized_quadratic_kernel_mul_of_integrableOn_nhdsGT_zero_of_finrank_eq_two
      Complex.finrank_real_complex ha hs h0 hg hcont

theorem tendsto_setIntegral_regularized_quadratic_kernel_jacobian_of_finrank_eq_two
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace Real F]
    [FiniteDimensional Real F] [MeasurableSpace F] [BorelSpace F]
    (hdim : Module.finrank Real F = 2)
    {a : Real} (ha : a ≠ 0) {s : Set F} (hs : MeasurableSet s)
    {φ : F → F} {φ' : F → F →L[Real] F}
    (hφ' : ∀ z ∈ s, HasFDerivWithinAt φ (φ' z) s z)
    (hφ : InjOn φ s) (h0 : φ '' s ∈ 𝓝 (0 : F))
    {g : F → Real} (hg : IntegrableOn g (φ '' s) volume)
    (hcont : ContinuousAt g 0) :
    Tendsto
      (fun ε : Real => ∫ z in s,
        |(φ' z).det| *
          (ε * g (φ z) * (a ^ 2 * ‖φ z‖ ^ 2 + ε)⁻¹ ^ 2) ∂volume)
      (𝓝[>] 0) (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  have himage : MeasurableSet (φ '' s) :=
    measurable_image_of_fderivWithin hs hφ' hφ
  have hbase :=
    tendsto_setIntegral_regularized_quadratic_kernel_mul_of_integrableOn_nhdsGT_zero_of_finrank_eq_two
      hdim ha himage h0 hg hcont
  apply hbase.congr'
  filter_upwards with ε
  simpa only [smul_eq_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume hs hφ' hφ
      (fun z : F =>
        ε * g z * (a ^ 2 * ‖z‖ ^ 2 + ε)⁻¹ ^ 2))

theorem tendsto_setIntegral_regularized_quadratic_kernel_comp_mul_abs_det_fderiv_of_integrableOn_nhdsGT_zero
    {a : Real} (ha : a ≠ 0) {s : Set Complex} (hs : MeasurableSet s)
    {φ : Complex → Complex} {φ' : Complex → Complex →L[Real] Complex}
    (hφ' : ∀ z ∈ s, HasFDerivWithinAt φ (φ' z) s z)
    (hφ : InjOn φ s) (h0 : φ '' s ∈ 𝓝 (0 : Complex))
    {g : Complex → Real} (hg : IntegrableOn g (φ '' s))
    (hcont : ContinuousAt g 0) :
    Tendsto
      (fun ε : Real => ∫ z in s,
        |(φ' z).det| *
          (ε * g (φ z) * (a ^ 2 * ‖φ z‖ ^ 2 + ε)⁻¹ ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi / a ^ 2 * g 0)) := by
  exact
    tendsto_setIntegral_regularized_quadratic_kernel_jacobian_of_finrank_eq_two
      Complex.finrank_real_complex ha hs hφ' hφ h0 hg hcont

end DifferentialGeometry.Analysis.Integration
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/CauchyPeak.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/Riemannian.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Matrix MeasureTheory Set
open scoped Manifold Matrix Topology ContDiff

private abbrev Plane := EuclideanSpace Real (Fin 2)

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private noncomputable def modelToPlane
    (hdim : Module.finrank Real E = 2) :
    E ≃L[Real] Plane :=
  (toEuclidean (E := E)).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 Real Real (finCongr hdim)).toContinuousLinearEquiv

private lemma modelToPlane_measurePreserving
    (hdim : Module.finrank Real E = 2) :
    MeasurePreserving (modelToPlane (E := E) hdim)
      (DifferentialGeometry.Integral.Measure.modelHaar (E := E)) volume := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 Real Real (finCongr hdim)
  have hfirst : MeasurePreserving (toEuclidean (E := E))
      (DifferentialGeometry.Integral.Measure.modelHaar (E := E)) volume := by
    refine ⟨(toEuclidean (E := E)).continuous.measurable, ?_⟩
    exact DifferentialGeometry.Integral.Measure.map_toEuclidean_modelHaar_eq_volume
  refine ⟨(modelToPlane (E := E) hdim).continuous.measurable, ?_⟩
  change Measure.map (e ∘ toEuclidean (E := E))
      (DifferentialGeometry.Integral.Measure.modelHaar (E := E)) = volume
  rw [← Measure.map_map
    e.continuous.measurable (toEuclidean (E := E)).continuous.measurable,
    hfirst.map_eq, e.measurePreserving.map_eq]

private lemma modelToPlane_symm_basis
    (hdim : Module.finrank Real E = 2) (i : Fin 2) :
    (modelToPlane (E := E) hdim).symm
        ((EuclideanSpace.basisFun (Fin 2) Real).toBasis i) =
      DifferentialGeometry.Tensor.Coordinates.chartModelBasis E ((finCongr hdim).symm i) := by
  simp [modelToPlane, EuclideanSpace.basisFun_apply,
    DifferentialGeometry.Tensor.Coordinates.chartModelBasis_apply]

end Model

private def choleskyMatrix (A : Matrix (Fin 2) (Fin 2) Real) :
    Matrix (Fin 2) (Fin 2) Real :=
  !![Real.sqrt (A 0 0), A 0 1 / Real.sqrt (A 0 0);
     0, Real.sqrt (A.det / A 0 0)]

private noncomputable def matrixToPlaneCLM :
    Matrix (Fin 2) (Fin 2) Real ≃L[Real] (Plane →L[Real] Plane) :=
  ((Matrix.toEuclideanLin (𝕜 := Real) (m := Fin 2) (n := Fin 2)).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private lemma matrixToPlaneCLM_apply
    (A : Matrix (Fin 2) (Fin 2) Real) (x : Plane) :
    matrixToPlaneCLM A x = Matrix.toEuclideanLin A x :=
  rfl

private lemma matrixToPlaneCLM_det
    (A : Matrix (Fin 2) (Fin 2) Real) :
    (matrixToPlaneCLM A).det = A.det := by
  rw [ContinuousLinearMap.det]
  change LinearMap.det (Matrix.toLpLin 2 2 A) = A.det
  rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]

private lemma choleskyMatrix_norm_sq
    {A : Matrix (Fin 2) (Fin 2) Real} (hA : A.PosDef)
    (x : EuclideanSpace Real (Fin 2)) :
    ‖Matrix.toEuclideanLin (choleskyMatrix A) x‖ ^ 2 =
      star (WithLp.ofLp x) ⬝ᵥ (A *ᵥ WithLp.ofLp x) := by
  have h00 : 0 < A 0 0 := hA.diag_pos
  have hdet : 0 < A.det := hA.det_pos
  have hsymm : A 1 0 = A 0 1 := by
    simpa using (congrFun (congrFun hA.isHermitian.eq 1) 0).symm
  have hsqrt00 : Real.sqrt (A 0 0) ^ 2 = A 0 0 := Real.sq_sqrt h00.le
  have hsqrtdet : Real.sqrt (A.det / A 0 0) ^ 2 = A.det / A 0 0 :=
    Real.sq_sqrt (div_nonneg hdet.le h00.le)
  have hsqrt00_ne : Real.sqrt (A 0 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h00)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  simp only [Matrix.mulVec, dotProduct, choleskyMatrix, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two,
    Matrix.cons_val_one, zero_mul, zero_add, Pi.star_apply, star_trivial]
  rw [Matrix.det_fin_two, hsymm] at hsqrtdet
  rw [Matrix.det_fin_two, hsymm]
  field_simp [hsqrt00_ne, ne_of_gt h00]
  rw [hsqrt00]
  rw [show A 0 1 * A 0 1 = A 0 1 ^ 2 by ring] at hsqrtdet
  rw [hsqrtdet]
  field_simp [ne_of_gt h00]
  ring

private lemma choleskyMatrix_det
    {A : Matrix (Fin 2) (Fin 2) Real} (hA : A.PosDef) :
    (choleskyMatrix A).det = Real.sqrt A.det := by
  have h00 : 0 < A 0 0 := hA.diag_pos
  have hdet : 0 < A.det := hA.det_pos
  simp only [choleskyMatrix, Fin.isValue, Matrix.det_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    mul_zero, sub_zero]
  rw [← Real.sqrt_mul (le_of_lt h00)]
  congr 1
  field_simp [ne_of_gt h00]

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def planeGram (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) (z : Plane) :
    Matrix (Fin 2) (Fin 2) Real :=
  fun i j => chartGramOnE (I := I) g p
    ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    ((modelToPlane (E := E) hdim).symm z)

private def planeGradientCoordinates (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) (f : M → Real) (z : Plane) : Plane :=
  WithLp.toLp 2 fun i => gradChartCoeffOnE (I := I) g p f
    ((finCongr hdim).symm i) ((modelToPlane (E := E) hdim).symm z)

private def choleskyGradientCoordinates (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) (f : M → Real) (z : Plane) : Plane :=
  Matrix.toEuclideanLin (choleskyMatrix (planeGram (I := I) hdim g p z))
    (planeGradientCoordinates (I := I) hdim g p f z)

omit [I.Boundaryless] in
private lemma planeGram_posDef (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) {z : Plane}
    (hz : (modelToPlane (E := E) hdim).symm z ∈ (extChartAt I p).target) :
    (planeGram (I := I) hdim g p z).PosDef := by
  let y := (modelToPlane (E := E) hdim).symm z
  let x := (extChartAt I p).symm y
  have hxsource : x ∈ (extChartAt I p).source := (extChartAt I p).map_target hz
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hxsource
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hpos := chartGramMatrix_posDef (I := I) g p hxbase
  exact hpos.submatrix (finCongr hdim).symm.injective

private lemma partialDeriv_gradChartCoeffOnE_at_critical_of_hessFun_eq_smul_metric
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : Real}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w)
    (k i : Fin (Module.finrank Real E)) :
    partialDeriv (E := E) k (gradChartCoeffOnE (I := I) g p f i)
        (extChartAt I p p) = if i = k then c else 0 := by
  let y := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hytarget : y ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hyint : y ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hytarget
  have hbase : p ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hpartial : ∀ j : Fin (Module.finrank Real E),
      partialDeriv (E := E) j (scalarOnE (I := I) p f) y = 0 := by
    intro j
    have hbridge :=
      mfderiv_scalar_eq_chart_fderiv
        (I := I) p f hpsource hyint
          (f.contMDiff.mdifferentiable (by simp) p)
          (centeredChartTangentBasis (I := I) p j)
    have hzero : mvfderiv (I := I) f p
        (centeredChartTangentBasis (I := I) p j) = 0 := by
      change (mfderiv I 𝓘(Real, Real) f p)
        (centeredChartTangentBasis (I := I) p j) = 0
      rw [hcrit]
      rfl
    rw [hzero, trivToE_self_apply, centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hbridge
    unfold partialDeriv scalarOnE
    simpa [Function.comp_def, y] using hbridge.symm
  have hiter : ∀ a b : Fin (Module.finrank Real E),
      chartIteratedPartialDeriv (I := I) p f a b y =
        c * chartGramMatrix (I := I) g p p a b := by
    intro a b
    have hab := hhess (centeredChartTangentBasis (I := I) p a)
      (centeredChartTangentBasis (I := I) p b)
    rw [hessFun_basis_apply, chartHessianTensor_def] at hab
    have hgram :
        g.inner p (centeredChartTangentBasis (I := I) p a)
            (centeredChartTangentBasis (I := I) p b) =
          chartGramMatrix (I := I) g p p a b := by
      rw [chartGramMatrix_apply, chartBasisVecFiber_self, chartBasisVecFiber_self]
    rw [hgram] at hab
    simpa only [y, hpartial, mul_zero, Finset.sum_const_zero, sub_zero] using hab
  rw [partialDeriv_gradChartCoeffOnE (I := I) g p f.contMDiff k i hyint]
  simp only [hpartial, mul_zero, zero_add, hiter, ← mul_assoc]
  have hsymmy : (extChartAt I p).symm y = p := (extChartAt I p).left_inv hpsource_ext
  simp only [chartInvGramOnE, hsymmy]
  have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) g p hbase
  have hentry := congrFun (congrFun hmul i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  have hsymm : ∀ j, chartGramMatrix (I := I) g p p k j =
      chartGramMatrix (I := I) g p p j k := by
    intro j
    exact g.symm p _ _
  calc
    (∑ j, chartInvGramMatrix (I := I) g p p i j * c *
        chartGramMatrix (I := I) g p p k j) =
        c * (∑ j, chartInvGramMatrix (I := I) g p p i j *
          chartGramMatrix (I := I) g p p j k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [← hsymm j]; ring
    _ = c * (if i = k then 1 else 0) := by rw [hentry]
    _ = if i = k then c else 0 := by split_ifs <;> simp

private lemma planeGradientCoordinates_hasFDerivAt
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : Real}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    HasFDerivAt (planeGradientCoordinates (I := I) hdim g p f)
      (c • (1 : Plane →L[Real] Plane))
      (modelToPlane (E := E) hdim (extChartAt I p p)) := by
  let e := modelToPlane (E := E) hdim
  let z₀ : Plane := e (extChartAt I p p)
  let y₀ : E := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hy₀target : y₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hy₀int : y₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hy₀target
  have hcoeffSmooth : ∀ i : Fin 2, ContDiffAt Real ∞
      (fun z : Plane => gradChartCoeffOnE (I := I) g p f
        ((finCongr hdim).symm i) (e.symm z)) z₀ := by
    intro i
    have hbase := gradChartCoeffOnE_contDiffOn_interior (I := I) g p f.contMDiff
      ((finCongr hdim).symm i)
    have hat : ContDiffAt Real ∞
        (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i)) y₀ :=
      hbase.contDiffAt (isOpen_interior.mem_nhds hy₀int)
    have hat' : ContDiffAt Real ∞
        (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i))
          (e.symm z₀) := by
      simpa only [z₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using hat
    exact hat'.comp z₀ e.symm.contDiff.contDiffAt
  have hsmooth : ContDiffAt Real ∞
      (planeGradientCoordinates (I := I) hdim g p f) z₀ := by
    apply contDiffAt_piLp'
    intro i
    simpa only [planeGradientCoordinates] using hcoeffSmooth i
  have hdiff : DifferentiableAt Real
      (planeGradientCoordinates (I := I) hdim g p f) z₀ :=
    hsmooth.differentiableAt (by simp)
  have hfd : fderiv Real (planeGradientCoordinates (I := I) hdim g p f) z₀ =
      c • (1 : Plane →L[Real] Plane) := by
    apply ContinuousLinearMap.ext
    intro v
    have hlin :
        (fderiv Real (planeGradientCoordinates (I := I) hdim g p f) z₀).toLinearMap =
          (c • (1 : Plane →L[Real] Plane)).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 2) Real).toBasis.ext
      intro k
      ext i
      let proj : Plane →L[Real] Real := PiLp.proj 2 (fun _ : Fin 2 => Real) i
      have hproj := fderiv_comp z₀ proj.differentiableAt hdiff
      have hprojApply := congrArg
        (fun L : Plane →L[Real] Real =>
          L ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) hproj
      have hcoeffDiff : DifferentiableAt Real
          (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i)) y₀ :=
        ((gradChartCoeffOnE_contDiffOn_interior (I := I) g p f.contMDiff
          ((finCongr hdim).symm i)).contDiffAt
            (isOpen_interior.mem_nhds hy₀int)).differentiableAt (by simp)
      have hcoeffDiff' : DifferentiableAt Real
          (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i)) (e.symm z₀) := by
        simpa only [z₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using hcoeffDiff
      have hcomp := fderiv_comp z₀ hcoeffDiff' e.symm.differentiableAt
      have hcompApply := congrArg
        (fun L : Plane →L[Real] Real =>
          L ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) hcomp
      rw [e.symm.fderiv] at hcompApply
      simp only [ContinuousLinearMap.comp_apply] at hcompApply
      have hpartial :=
        partialDeriv_gradChartCoeffOnE_at_critical_of_hessFun_eq_smul_metric
          (I := I) g f p hcrit hhess ((finCongr hdim).symm k)
            ((finCongr hdim).symm i)
      simp only [Function.comp_def, planeGradientCoordinates,
        proj, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply] at hprojApply
      have hbasis : (e.symm : Plane →L[Real] E)
          ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) =
            chartModelBasis E ((finCongr hdim).symm k) := by
        simpa only [e, ContinuousLinearEquiv.coe_coe] using
          modelToPlane_symm_basis (E := E) hdim k
      rw [hbasis] at hcompApply
      rw [show e.symm z₀ = y₀ by simp only [z₀, y₀,
        ContinuousLinearEquiv.symm_apply_apply]] at hcompApply
      change _ = partialDeriv (E := E) ((finCongr hdim).symm k)
        (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i)) y₀
        at hcompApply
      rw [hpartial] at hcompApply
      change proj
          ((fderiv Real (planeGradientCoordinates (I := I) hdim g p f) z₀)
            ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) =
        proj ((c • (1 : Plane →L[Real] Plane))
          ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k))
      rw [← hprojApply]
      change (fderiv Real
        (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i) ∘ e.symm) z₀)
          ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) = _
      rw [hcompApply]
      simp [EuclideanSpace.basisFun_apply, proj, PiLp.proj_apply]
    exact DFunLike.congr_fun hlin v
  change HasFDerivAt (planeGradientCoordinates (I := I) hdim g p f)
    (c • (1 : Plane →L[Real] Plane)) z₀
  rw [← hfd]
  exact hdiff.hasFDerivAt

private lemma planeGradientCoordinates_at_critical
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) :
    planeGradientCoordinates (I := I) hdim g p f
        (modelToPlane (E := E) hdim (extChartAt I p p)) = 0 := by
  let e := modelToPlane (E := E) hdim
  let y₀ : E := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hy₀target : y₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hy₀int : y₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hy₀target
  have hpartial : ∀ j : Fin (Module.finrank Real E),
      partialDeriv (E := E) j (scalarOnE (I := I) p f) y₀ = 0 := by
    intro j
    have hbridge :=
      mfderiv_scalar_eq_chart_fderiv
        (I := I) p f hpsource hy₀int
          (f.contMDiff.mdifferentiable (by simp) p)
          (centeredChartTangentBasis (I := I) p j)
    have hzero : mvfderiv (I := I) f p
        (centeredChartTangentBasis (I := I) p j) = 0 := by
      change (mfderiv I 𝓘(Real, Real) f p)
        (centeredChartTangentBasis (I := I) p j) = 0
      rw [hcrit]
      rfl
    rw [hzero, trivToE_self_apply, centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hbridge
    unfold partialDeriv scalarOnE
    simpa [Function.comp_def, y₀] using hbridge.symm
  ext i
  simp only [planeGradientCoordinates]
  unfold gradChartCoeffOnE
  rw [show e.symm (e y₀) = y₀ by exact e.symm_apply_apply y₀]
  simp [hpartial]

private lemma planeGradientCoordinates_contDiffAt
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M) :
    ContDiffAt Real ∞ (planeGradientCoordinates (I := I) hdim g p f)
      (modelToPlane (E := E) hdim (extChartAt I p p)) := by
  let e := modelToPlane (E := E) hdim
  let z₀ : Plane := e (extChartAt I p p)
  let y₀ : E := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hy₀target : y₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hy₀int : y₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hy₀target
  change ContDiffAt Real ∞ (planeGradientCoordinates (I := I) hdim g p f) z₀
  apply contDiffAt_piLp'
  intro i
  have hbase := gradChartCoeffOnE_contDiffOn_interior (I := I) g p f.contMDiff
    ((finCongr hdim).symm i)
  have hat : ContDiffAt Real ∞
      (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i)) y₀ :=
    hbase.contDiffAt (isOpen_interior.mem_nhds hy₀int)
  have hat' : ContDiffAt Real ∞
      (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i))
        (e.symm z₀) := by
    simpa only [z₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using hat
  simpa only [planeGradientCoordinates, Function.comp_def, e] using
    hat'.comp z₀ e.symm.contDiff.contDiffAt

private lemma choleskyPlaneGram_entry_contDiffAt
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) (i j : Fin 2) :
    ContDiffAt Real ∞
      (fun z : Plane => choleskyMatrix (planeGram (I := I) hdim g p z) i j)
      (modelToPlane (E := E) hdim (extChartAt I p p)) := by
  let e := modelToPlane (E := E) hdim
  let z₀ : Plane := e (extChartAt I p p)
  let y₀ : E := extChartAt I p p
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hy₀target : y₀ ∈ (extChartAt I p).target :=
    (extChartAt I p).map_source hpsource_ext
  have hy₀int : y₀ ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hy₀target
  have hz₀target : e.symm z₀ ∈ (extChartAt I p).target := by
    simpa only [z₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using hy₀target
  have hpos := planeGram_posDef (I := I) hdim g p hz₀target
  have h00 : 0 < planeGram (I := I) hdim g p z₀ 0 0 := hpos.diag_pos
  have hdet : 0 < (planeGram (I := I) hdim g p z₀).det := hpos.det_pos
  have hentry : ∀ i j : Fin 2, ContDiffAt Real ∞
      (fun z : Plane => planeGram (I := I) hdim g p z i j) z₀ := by
    intro i j
    have hbase := chartGramOnE_contDiffOn (I := I) g p
      ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    have hat : ContDiffAt Real ∞
        (chartGramOnE (I := I) g p ((finCongr hdim).symm i)
          ((finCongr hdim).symm j)) y₀ :=
      (hbase.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hy₀int)
    have hat' : ContDiffAt Real ∞
        (chartGramOnE (I := I) g p ((finCongr hdim).symm i)
          ((finCongr hdim).symm j)) (e.symm z₀) := by
      simpa only [z₀, y₀, ContinuousLinearEquiv.symm_apply_apply] using hat
    simpa only [Function.comp_def, planeGram, e] using
      hat'.comp z₀ e.symm.contDiff.contDiffAt
  have hdetSmooth : ContDiffAt Real ∞
      (fun z : Plane => (planeGram (I := I) hdim g p z).det) z₀ := by
    simpa only [Matrix.det_fin_two] using
      ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hratioSmooth : ContDiffAt Real ∞
      (fun z : Plane =>
        (planeGram (I := I) hdim g p z).det /
          planeGram (I := I) hdim g p z 0 0) z₀ :=
    hdetSmooth.div (hentry 0 0) (ne_of_gt h00)
  have hratio : 0 < (planeGram (I := I) hdim g p z₀).det /
      planeGram (I := I) hdim g p z₀ 0 0 := div_pos hdet h00
  change ContDiffAt Real ∞
    (fun z : Plane => choleskyMatrix (planeGram (I := I) hdim g p z) i j) z₀
  fin_cases i <;> fin_cases j
  · simpa [choleskyMatrix] using (hentry 0 0).sqrt (ne_of_gt h00)
  · change ContDiffAt Real ∞
      ((fun z : Plane => planeGram (I := I) hdim g p z 0 1) /
        (fun z : Plane => Real.sqrt (planeGram (I := I) hdim g p z 0 0))) z₀
    exact (hentry 0 1).div ((hentry 0 0).sqrt (ne_of_gt h00))
      (Real.sqrt_pos.2 h00).ne'
  · simpa [choleskyMatrix] using (contDiffAt_const :
      ContDiffAt Real ∞ (fun _ : Plane => (0 : Real)) z₀)
  · simpa [choleskyMatrix] using hratioSmooth.sqrt hratio.ne'

private lemma choleskyGradientCoordinates_contDiffAt
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M) :
    ContDiffAt Real ∞ (choleskyGradientCoordinates (I := I) hdim g p f)
      (modelToPlane (E := E) hdim (extChartAt I p p)) := by
  let z₀ := modelToPlane (E := E) hdim (extChartAt I p p)
  have hgrad := planeGradientCoordinates_contDiffAt (I := I) hdim g f p
  change ContDiffAt Real ∞
    (choleskyGradientCoordinates (I := I) hdim g p f) z₀
  apply contDiffAt_piLp'
  intro i
  have hsum : ContDiffAt Real ∞
      (fun z : Plane => ∑ j : Fin 2,
        choleskyMatrix (planeGram (I := I) hdim g p z) i j *
          WithLp.ofLp (planeGradientCoordinates (I := I) hdim g p f z) j) z₀ := by
    apply ContDiffAt.sum
    intro j _
    exact (choleskyPlaneGram_entry_contDiffAt (I := I) hdim g p i j).mul
      ((contDiffAt_piLp 2).mp hgrad j)
  simpa only [choleskyGradientCoordinates, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] using hsum

private lemma planeGradientCoordinates_contDiffAt_of_mem_target
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    {z : Plane}
    (hz : (modelToPlane (E := E) hdim).symm z ∈ (extChartAt I p).target) :
    ContDiffAt Real ∞ (planeGradientCoordinates (I := I) hdim g p f) z := by
  let e := modelToPlane (E := E) hdim
  let y : E := e.symm z
  have hyint : y ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hz
  apply contDiffAt_piLp'
  intro i
  have hbase := gradChartCoeffOnE_contDiffOn_interior (I := I) g p f.contMDiff
    ((finCongr hdim).symm i)
  have hat : ContDiffAt Real ∞
      (gradChartCoeffOnE (I := I) g p f ((finCongr hdim).symm i)) y :=
    hbase.contDiffAt (isOpen_interior.mem_nhds hyint)
  simpa only [planeGradientCoordinates, Function.comp_def, e, y] using
    hat.comp z e.symm.contDiff.contDiffAt

private lemma choleskyPlaneGram_entry_contDiffAt_of_mem_target
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) {z : Plane}
    (hz : (modelToPlane (E := E) hdim).symm z ∈ (extChartAt I p).target)
    (i j : Fin 2) :
    ContDiffAt Real ∞
      (fun w : Plane => choleskyMatrix (planeGram (I := I) hdim g p w) i j) z := by
  let e := modelToPlane (E := E) hdim
  let y : E := e.symm z
  have hyint : y ∈ interior (extChartAt I p).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) p hz
  have hpos := planeGram_posDef (I := I) hdim g p hz
  have h00 : 0 < planeGram (I := I) hdim g p z 0 0 := hpos.diag_pos
  have hdet : 0 < (planeGram (I := I) hdim g p z).det := hpos.det_pos
  have hentry : ∀ k l : Fin 2, ContDiffAt Real ∞
      (fun w : Plane => planeGram (I := I) hdim g p w k l) z := by
    intro k l
    have hbase := chartGramOnE_contDiffOn (I := I) g p
      ((finCongr hdim).symm k) ((finCongr hdim).symm l)
    have hat : ContDiffAt Real ∞
        (chartGramOnE (I := I) g p ((finCongr hdim).symm k)
          ((finCongr hdim).symm l)) y :=
      (hbase.mono interior_subset).contDiffAt (isOpen_interior.mem_nhds hyint)
    simpa only [Function.comp_def, planeGram, e, y] using
      hat.comp z e.symm.contDiff.contDiffAt
  have hdetSmooth : ContDiffAt Real ∞
      (fun w : Plane => (planeGram (I := I) hdim g p w).det) z := by
    simpa only [Matrix.det_fin_two] using
      ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hratioSmooth : ContDiffAt Real ∞
      (fun w : Plane =>
        (planeGram (I := I) hdim g p w).det /
          planeGram (I := I) hdim g p w 0 0) z :=
    hdetSmooth.div (hentry 0 0) (ne_of_gt h00)
  have hratio : 0 < (planeGram (I := I) hdim g p z).det /
      planeGram (I := I) hdim g p z 0 0 := div_pos hdet h00
  fin_cases i <;> fin_cases j
  · simpa [choleskyMatrix] using (hentry 0 0).sqrt (ne_of_gt h00)
  · change ContDiffAt Real ∞
      ((fun w : Plane => planeGram (I := I) hdim g p w 0 1) /
        (fun w : Plane => Real.sqrt (planeGram (I := I) hdim g p w 0 0))) z
    exact (hentry 0 1).div ((hentry 0 0).sqrt (ne_of_gt h00))
      (Real.sqrt_pos.2 h00).ne'
  · simpa [choleskyMatrix] using (contDiffAt_const :
      ContDiffAt Real ∞ (fun _ : Plane => (0 : Real)) z)
  · simpa [choleskyMatrix] using hratioSmooth.sqrt hratio.ne'

private lemma choleskyGradientCoordinates_contDiffAt_of_mem_target
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    {z : Plane}
    (hz : (modelToPlane (E := E) hdim).symm z ∈ (extChartAt I p).target) :
    ContDiffAt Real ∞ (choleskyGradientCoordinates (I := I) hdim g p f) z := by
  have hgrad :=
    planeGradientCoordinates_contDiffAt_of_mem_target (I := I) hdim g f p hz
  apply contDiffAt_piLp'
  intro i
  have hsum : ContDiffAt Real ∞
      (fun w : Plane => ∑ j : Fin 2,
        choleskyMatrix (planeGram (I := I) hdim g p w) i j *
          WithLp.ofLp (planeGradientCoordinates (I := I) hdim g p f w) j) z := by
    apply ContDiffAt.sum
    intro j _
    exact
      (choleskyPlaneGram_entry_contDiffAt_of_mem_target (I := I) hdim g p hz i j).mul
        ((contDiffAt_piLp 2).mp hgrad j)
  simpa only [choleskyGradientCoordinates, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] using hsum

private lemma choleskyGradientCoordinates_hasFDerivAt
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : Real}
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    HasFDerivAt (choleskyGradientCoordinates (I := I) hdim g p f)
      (c • matrixToPlaneCLM
        (choleskyMatrix (planeGram (I := I) hdim g p
          (modelToPlane (E := E) hdim (extChartAt I p p)))))
      (modelToPlane (E := E) hdim (extChartAt I p p)) := by
  let z₀ : Plane := modelToPlane (E := E) hdim (extChartAt I p p)
  let u : Plane → Plane := planeGradientCoordinates (I := I) hdim g p f
  let ψ : Plane → Plane := choleskyGradientCoordinates (I := I) hdim g p f
  have hψdiff : DifferentiableAt Real ψ z₀ :=
    (choleskyGradientCoordinates_contDiffAt (I := I) hdim g f p).differentiableAt
      (by simp)
  have hud : HasFDerivAt u (c • (1 : Plane →L[Real] Plane)) z₀ := by
    simpa only [u, z₀] using
      planeGradientCoordinates_hasFDerivAt (I := I) hdim g f p hcrit hhess
  have hu0 : u z₀ = 0 := by
    simpa only [u, z₀] using
      planeGradientCoordinates_at_critical (I := I) hdim g f p hcrit
  have hudCoord : ∀ j k : Fin 2,
      (fderiv Real (fun z : Plane => WithLp.ofLp (u z) j) z₀)
          ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) =
        if j = k then c else 0 := by
    intro j k
    let proj : Plane →L[Real] Real := PiLp.proj 2 (fun _ : Fin 2 => Real) j
    have hcomp := fderiv_comp z₀ proj.differentiableAt hud.differentiableAt
    have hcompApply := congrArg
      (fun L : Plane →L[Real] Real =>
        L ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) hcomp
    rw [proj.fderiv, hud.fderiv] at hcompApply
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, proj,
      EuclideanSpace.basisFun_apply, PiLp.proj_apply] using hcompApply
  have hfd : fderiv Real ψ z₀ =
      c • matrixToPlaneCLM
        (choleskyMatrix (planeGram (I := I) hdim g p z₀)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hlin : (fderiv Real ψ z₀).toLinearMap =
        (c • matrixToPlaneCLM
          (choleskyMatrix (planeGram (I := I) hdim g p z₀))).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin 2) Real).toBasis.ext
      intro k
      ext i
      let proj : Plane →L[Real] Real := PiLp.proj 2 (fun _ : Fin 2 => Real) i
      have hproj := fderiv_comp z₀ proj.differentiableAt hψdiff
      have hprojApply := congrArg
        (fun L : Plane →L[Real] Real =>
          L ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) hproj
      simp only [Function.comp_def, proj, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.comp_apply] at hprojApply
      have hentryDiff : ∀ j : Fin 2, DifferentiableAt Real
          (fun z : Plane =>
            choleskyMatrix (planeGram (I := I) hdim g p z) i j) z₀ := by
        intro j
        exact (choleskyPlaneGram_entry_contDiffAt (I := I) hdim g p i j).differentiableAt
          (by simp)
      have huCoordDiff : ∀ j : Fin 2, DifferentiableAt Real
          (fun z : Plane => WithLp.ofLp (u z) j) z₀ := by
        intro j
        exact ((contDiffAt_piLp 2).mp
          (planeGradientCoordinates_contDiffAt (I := I) hdim g f p) j).differentiableAt
            (by simp)
      have hsum := fderiv_fun_sum (u := Finset.univ)
        (fun j _ => (hentryDiff j).mul (huCoordDiff j))
      have hsumApply := congrArg
        (fun L : Plane →L[Real] Real =>
          L ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) hsum
      rw [_root_.sum_apply] at hsumApply
      have hterm : ∀ j : Fin 2,
          (fderiv Real
            (fun z : Plane =>
              choleskyMatrix (planeGram (I := I) hdim g p z) i j *
                WithLp.ofLp (u z) j) z₀)
              ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) =
            choleskyMatrix (planeGram (I := I) hdim g p z₀) i j *
              (if j = k then c else 0) := by
        intro j
        have hmul := fderiv_fun_mul (𝕜 := Real) (hentryDiff j) (huCoordDiff j)
        have hmulApply := congrArg
          (fun L : Plane →L[Real] Real =>
            L ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) hmul
        have huj0 : WithLp.ofLp (u z₀) j = 0 := by rw [hu0]; rfl
        rw [huj0] at hmulApply
        simp only [_root_.add_apply, _root_.smul_apply,
          smul_eq_mul, zero_mul, add_zero] at hmulApply
        rw [hudCoord j k] at hmulApply
        exact hmulApply
      have hsumValue : (fderiv Real
          (fun z : Plane => ∑ j : Fin 2,
            choleskyMatrix (planeGram (I := I) hdim g p z) i j *
              WithLp.ofLp (u z) j) z₀)
            ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) =
          choleskyMatrix (planeGram (I := I) hdim g p z₀) i k * c := by
        calc
          _ = ∑ j : Fin 2,
                (fderiv Real
                  (fun z : Plane =>
                    choleskyMatrix (planeGram (I := I) hdim g p z) i j *
                      WithLp.ofLp (u z) j) z₀)
                    ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) := hsumApply
          _ = ∑ j : Fin 2,
                choleskyMatrix (planeGram (I := I) hdim g p z₀) i j *
                  (if j = k then c else 0) :=
            Finset.sum_congr rfl fun j _ => hterm j
          _ = choleskyMatrix (planeGram (I := I) hdim g p z₀) i k * c := by simp
      have hprojApply' : (fderiv Real
        (fun z : Plane => ∑ j : Fin 2,
          choleskyMatrix (planeGram (I := I) hdim g p z) i j *
            WithLp.ofLp (u z) j) z₀)
          ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k) =
          (fderiv Real ψ z₀
            ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)).ofLp i := by
        simpa only [ψ, u, choleskyGradientCoordinates, Matrix.toLpLin_apply,
          WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, PiLp.proj_apply] using hprojApply
      have hleft : WithLp.ofLp
          (fderiv Real ψ z₀
            ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) i =
          choleskyMatrix (planeGram (I := I) hdim g p z₀) i k * c :=
        hprojApply'.symm.trans hsumValue
      change WithLp.ofLp
          (fderiv Real ψ z₀
            ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) i =
        WithLp.ofLp
          ((c • matrixToPlaneCLM
            (choleskyMatrix (planeGram (I := I) hdim g p z₀)))
              ((EuclideanSpace.basisFun (Fin 2) Real).toBasis k)) i
      rw [hleft]
      simp [matrixToPlaneCLM_apply, Matrix.toLpLin_apply,
        EuclideanSpace.basisFun_apply, mul_comm]
    exact DFunLike.congr_fun hlin v
  change HasFDerivAt ψ
    (c • matrixToPlaneCLM
      (choleskyMatrix (planeGram (I := I) hdim g p z₀))) z₀
  rw [← hfd]
  exact hψdiff.hasFDerivAt

omit [I.Boundaryless] in
private lemma choleskyGradientCoordinates_fderiv_abs_det
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) (c : Real) :
    |(c • matrixToPlaneCLM
      (choleskyMatrix (planeGram (I := I) hdim g p
        (modelToPlane (E := E) hdim (extChartAt I p p))))).det| =
      c ^ 2 * Real.sqrt
        (planeGram (I := I) hdim g p
          (modelToPlane (E := E) hdim (extChartAt I p p))).det := by
  let e := modelToPlane (E := E) hdim
  let z₀ : Plane := e (extChartAt I p p)
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have htarget : e.symm z₀ ∈ (extChartAt I p).target := by
    simpa only [z₀, ContinuousLinearEquiv.symm_apply_apply] using
      (extChartAt I p).map_source hpsource_ext
  have hpos := planeGram_posDef (I := I) hdim g p htarget
  change |(c • matrixToPlaneCLM
    (choleskyMatrix (planeGram (I := I) hdim g p z₀))).det| =
      c ^ 2 * Real.sqrt (planeGram (I := I) hdim g p z₀).det
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [show LinearMap.det
      (matrixToPlaneCLM
        (choleskyMatrix (planeGram (I := I) hdim g p z₀))).toLinearMap =
      (choleskyMatrix (planeGram (I := I) hdim g p z₀)).det by
        exact matrixToPlaneCLM_det _]
  rw [choleskyMatrix_det hpos, abs_mul, abs_pow,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [sq_abs]

private lemma exists_choleskyGradientCoordinates_openPartialHomeomorph
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : Real} (hc : c ≠ 0)
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    ∃ e : OpenPartialHomeomorph Plane Plane,
      (e : Plane → Plane) = choleskyGradientCoordinates (I := I) hdim g p f ∧
      modelToPlane (E := E) hdim (extChartAt I p p) ∈ e.source ∧
      e (modelToPlane (E := E) hdim (extChartAt I p p)) = 0 := by
  let z₀ : Plane := modelToPlane (E := E) hdim (extChartAt I p p)
  let D : Plane →L[Real] Plane := c • matrixToPlaneCLM
    (choleskyMatrix (planeGram (I := I) hdim g p z₀))
  have hDabs : |D.det| =
      c ^ 2 * Real.sqrt (planeGram (I := I) hdim g p z₀).det := by
    simpa only [D, z₀] using
      choleskyGradientCoordinates_fderiv_abs_det (I := I) hdim g p c
  have hpsource : p ∈ (chartAt H p).source := mem_chart_source H p
  have hpsource_ext : p ∈ (extChartAt I p).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have htarget : (modelToPlane (E := E) hdim).symm z₀ ∈
      (extChartAt I p).target := by
    simpa only [z₀, ContinuousLinearEquiv.symm_apply_apply] using
      (extChartAt I p).map_source hpsource_ext
  have hpos := planeGram_posDef (I := I) hdim g p htarget
  have hDabs_pos : 0 < |D.det| := by
    rw [hDabs]
    exact mul_pos (sq_pos_of_ne_zero hc) (Real.sqrt_pos.2 hpos.det_pos)
  have hDne : D.det ≠ 0 := abs_pos.mp hDabs_pos
  let D' : Plane ≃L[Real] Plane := D.toContinuousLinearEquivOfDetNeZero hDne
  have hfd : HasFDerivAt
      (choleskyGradientCoordinates (I := I) hdim g p f) (D' : Plane →L[Real] Plane) z₀ := by
    rw [show (D' : Plane →L[Real] Plane) = D by
      exact ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero D hDne]
    simpa only [D, z₀] using
      choleskyGradientCoordinates_hasFDerivAt (I := I) hdim g f p hcrit hhess
  have hsmooth : ContDiffAt Real ∞
      (choleskyGradientCoordinates (I := I) hdim g p f) z₀ := by
    simpa only [z₀] using choleskyGradientCoordinates_contDiffAt (I := I) hdim g f p
  let e : OpenPartialHomeomorph Plane Plane :=
    hsmooth.toOpenPartialHomeomorph
      (choleskyGradientCoordinates (I := I) hdim g p f) hfd (by simp)
  refine ⟨e, rfl, ?_, ?_⟩
  · exact hsmooth.mem_toOpenPartialHomeomorph_source hfd (by simp)
  · change choleskyGradientCoordinates (I := I) hdim g p f z₀ = 0
    rw [choleskyGradientCoordinates]
    rw [show planeGradientCoordinates (I := I) hdim g p f z₀ = 0 by
      simpa only [z₀] using
        planeGradientCoordinates_at_critical (I := I) hdim g f p hcrit]
    exact LinearMap.map_zero _

private lemma choleskyGradientCoordinates_norm_sq
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) {f : M → Real}
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) {z : Plane}
    (hz : (modelToPlane (E := E) hdim).symm z ∈ (extChartAt I p).target) :
    ‖choleskyGradientCoordinates (I := I) hdim g p f z‖ ^ 2 =
      normGradSqFun (I := I) g f
        ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z)) := by
  let q := finCongr hdim
  let y := (modelToPlane (E := E) hdim).symm z
  let x := (extChartAt I p).symm y
  let c : Fin (Module.finrank Real E) → Real := fun i =>
    gradChartCoeffOnE (I := I) g p f i y
  have hxsource : x ∈ (extChartAt I p).source := (extChartAt I p).map_target hz
  have hxchart : x ∈ (chartAt H p).source := by
    rwa [extChartAt_source_eq_chartAt_source (I := I)] at hxsource
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have hchartx : extChartAt I p x = y := (extChartAt I p).right_inv hz
  have hyint : extChartAt I p x ∈ interior (extChartAt I p).target := by
    rw [hchartx]
    exact extChartAt_target_subset_interior_of_boundaryless (I := I) p hz
  have hgrad := gradChartLocal_eq_gradFun (I := I) g p
    ((hf x).mdifferentiableAt (by simp)) hxbase hyint
  rw [choleskyGradientCoordinates]
  rw [choleskyMatrix_norm_sq (planeGram_posDef (I := I) hdim g p hz)]
  have hreindex :
      star (WithLp.ofLp (planeGradientCoordinates (I := I) hdim g p f z)) ⬝ᵥ
          (planeGram (I := I) hdim g p z *ᵥ
            WithLp.ofLp (planeGradientCoordinates (I := I) hdim g p f z)) =
        star c ⬝ᵥ (chartGramMatrix (I := I) g p x *ᵥ c) := by
    simp only [dotProduct, Matrix.mulVec, planeGradientCoordinates,
      planeGram, WithLp.ofLp_toLp, Pi.star_apply, star_trivial, c, y, x]
    rw [← (finCongr hdim).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [← (finCongr hdim).sum_comp]
    rfl
  rw [hreindex, chartGramMatrix_dotProduct_mulVec]
  have hc : ∀ i, c i = gradChartCoeff (I := I) g p f i x := by
    intro i
    simp only [c, gradChartCoeffOnE, gradChartCoeff, chartInvGramOnE, y, x]
    rw [hchartx]
  rw [show (∑ i, c i • chartBasisVecFiber (I := I) p i x) =
      gradChartLocal (I := I) g p f x by
        unfold gradChartLocal
        exact Finset.sum_congr rfl fun i _ => by rw [hc i], hgrad]
  rfl

theorem exists_openPartialHomeomorph_norm_sq_eq_normGradSqFun_of_hessFun_eq_smul_metric_of_finrank_eq_two
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : Real} (hc : c ≠ 0)
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace Real (Fin 2)),
      p ∈ e.source ∧ e p = 0 ∧
      ∀ x ∈ e.source, ‖e x‖ ^ 2 = normGradSqFun (I := I) g f x := by
  let L := modelToPlane (E := E) hdim
  obtain ⟨φ, hφfun, hzsource, hφz⟩ :=
    exists_choleskyGradientCoordinates_openPartialHomeomorph
      (I := I) hdim g f p hcrit hc hhess
  let χ : OpenPartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I p
      open_source := isOpen_extChartAt_source p
      open_target := isOpen_extChartAt_target p
      continuousOn_toFun := continuousOn_extChartAt p
      continuousOn_invFun := continuousOn_extChartAt_symm p }
  let η : OpenPartialHomeomorph E Plane :=
    L.toHomeomorph.toOpenPartialHomeomorph
  let e : OpenPartialHomeomorph M Plane :=
    χ.trans (η.trans φ)
  have hpsource : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hpe : p ∈ e.source := by
    change p ∈ (χ.trans (η.trans φ)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hpsource, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · simp only [η, Homeomorph.toOpenPartialHomeomorph_source, mem_univ]
    · change L (extChartAt I p p) ∈ φ.source
      exact hzsource
  refine ⟨e, hpe, ?_, ?_⟩
  · change φ (L (extChartAt I p p)) = 0
    exact hφz
  · intro x hx
    have hxsource : x ∈ (extChartAt I p).source := by
      change x ∈ (χ.trans (η.trans φ)).source at hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      exact hx.1
    have hxtarget : L.symm (L (extChartAt I p x)) ∈
        (extChartAt I p).target := by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        (extChartAt I p).map_source hxsource
    have hnorm := choleskyGradientCoordinates_norm_sq
      (I := I) hdim g p f.contMDiff hxtarget
    dsimp only [L] at hnorm
    rw [ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I p).left_inv hxsource] at hnorm
    change ‖φ (L (extChartAt I p x))‖ ^ 2 =
      normGradSqFun (I := I) g f x
    rw [hφfun]
    simpa only [L, ContinuousLinearEquiv.symm_apply_apply] using hnorm

omit [I.Boundaryless] in
private lemma planeGram_det
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M) (z : Plane) :
    (planeGram (I := I) hdim g p z).det =
      (chartGramMatrix (I := I) g p
        ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z))).det := by
  change (Matrix.submatrix
      (chartGramMatrix (I := I) g p
        ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z)))
      (finCongr hdim).symm (finCongr hdim).symm).det = _
  exact Matrix.det_submatrix_equiv_self (finCongr hdim).symm _

omit [I.Boundaryless] in
private lemma integral_chartLocalMeasure_eq_plane
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (p : M)
    (F : M → Real) (hF : Measurable F) :
    ∫ x, F x ∂(chartLocalMeasure (I := I) g p) =
      ∫ z in (modelToPlane (E := E) hdim).symm ⁻¹' (extChartAt I p).target,
        chartDensity g p
            ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z)) *
          F ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z)) := by
  let e := modelToPlane (E := E) hdim
  let t : Set Plane := e.symm ⁻¹' (extChartAt I p).target
  let q : Plane → Real := fun z =>
    chartDensity g p ((extChartAt I p).symm (e.symm z)) *
      F ((extChartAt I p).symm (e.symm z))
  rw [integral_chartLocalMeasure (I := I) g p F hF]
  have ht : MeasurableSet t :=
    (measurableSet_extChartAt_target (I := I) p).preimage e.symm.continuous.measurable
  have htarget : MeasurableSet (extChartAt I p).target :=
    measurableSet_extChartAt_target (I := I) p
  calc
    ∫ y in (extChartAt I p).target,
        chartDensity g p ((extChartAt I p).symm y) *
          F ((extChartAt I p).symm y) ∂modelHaar =
        ∫ y : E, t.indicator q (e y) ∂modelHaar := by
      rw [← integral_indicator htarget]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ (extChartAt I p).target
      · have hey : e y ∈ t := by
          simpa only [t, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hy
        rw [indicator_of_mem hy, indicator_of_mem hey]
        simp only [q, e, ContinuousLinearEquiv.symm_apply_apply]
      · have hey : e y ∉ t := by
          simpa only [t, mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hy
        rw [indicator_of_notMem hy, indicator_of_notMem hey]
    _ = ∫ z : Plane, t.indicator q z :=
      (modelToPlane_measurePreserving (E := E) hdim).integral_comp
        e.toHomeomorph.measurableEmbedding (t.indicator q)
    _ = ∫ z in t, q z := integral_indicator ht
    _ = ∫ z in (modelToPlane (E := E) hdim).symm ⁻¹' (extChartAt I p).target,
        chartDensity g p
            ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z)) *
          F ((extChartAt I p).symm ((modelToPlane (E := E) hdim).symm z)) := rfl

theorem exists_nhds_tendsto_integral_regularized_normGradSqFun_inv_sq_mul_of_hessFun_eq_smul_metric_of_finrank_eq_two
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (hdim : Module.finrank Real E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (p : M)
    (hcrit : IsCriticalPointAt I f p) {c : Real} (hc : c ≠ 0)
    (hhess : ∀ v w : TangentSpace I p,
      hessFun (I := I) g f p v w = c * g.inner p v w) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ b : M → Real,
      Continuous b → tsupport b ⊆ U →
        Tendsto
          (fun ε : Real => ∫ x,
            ε * b x * (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2
              ∂riemannianVolumeMeasure (I := I) (M := M) g)
          (𝓝[>] 0) (𝓝 (Real.pi / c ^ 2 * b p)) := by
  let e := modelToPlane (E := E) hdim
  let z₀ : Plane := e (extChartAt I p p)
  let ψ : Plane → Plane := choleskyGradientCoordinates (I := I) hdim g p f
  obtain ⟨φ, hφfun, hz₀source, hφz₀⟩ :=
    exists_choleskyGradientCoordinates_openPartialHomeomorph
      (I := I) hdim g f p hcrit hc hhess
  have hφψ : (φ : Plane → Plane) = ψ := by
    simpa only [ψ] using hφfun
  have hpsource : p ∈ (extChartAt I p).source := by
    rw [extChartAt_source_eq_chartAt_source]
    exact mem_chart_source H p
  have hz₀target : e.symm z₀ ∈ (extChartAt I p).target := by
    simpa only [z₀, ContinuousLinearEquiv.symm_apply_apply] using
      (extChartAt I p).map_source hpsource
  have hψsmooth₀ : ContDiffAt Real ∞ ψ z₀ := by
    exact choleskyGradientCoordinates_contDiffAt_of_mem_target
      (I := I) hdim g f p hz₀target
  have hψderiv₀ :=
    choleskyGradientCoordinates_hasFDerivAt
      (I := I) hdim g f p hcrit hhess
  have hJ₀ : |(fderiv Real ψ z₀).det| =
      c ^ 2 * Real.sqrt (planeGram (I := I) hdim g p z₀).det := by
    rw [hψderiv₀.fderiv]
    simpa only [ψ, z₀] using
      choleskyGradientCoordinates_fderiv_abs_det (I := I) hdim g p c
  have hplanePos : (planeGram (I := I) hdim g p z₀).PosDef :=
    planeGram_posDef (I := I) hdim g p hz₀target
  have hJ₀pos : 0 < |(fderiv Real ψ z₀).det| := by
    rw [hJ₀]
    exact mul_pos (sq_pos_of_ne_zero hc) (Real.sqrt_pos.2 hplanePos.det_pos)
  have hJcont₀ : ContinuousAt (fun z : Plane => |(fderiv Real ψ z).det|) z₀ :=
    continuous_abs.continuousAt.comp
      (ContinuousLinearMap.continuous_det.continuousAt.comp
        (hψsmooth₀.continuousAt_fderiv (by simp)))
  have hJnhds : {z : Plane | |(fderiv Real ψ z).det| ≠ 0} ∈ 𝓝 z₀ :=
    hJcont₀.eventually_ne (ne_of_gt hJ₀pos)
  have htargetNhds : e.symm ⁻¹' (extChartAt I p).target ∈ 𝓝 z₀ :=
    e.symm.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (I := I) p).mem_nhds hz₀target)
  have hsourceNhds : φ.source ∈ 𝓝 z₀ := φ.open_source.mem_nhds hz₀source
  let T : Set Plane :=
    (φ.source ∩ (e.symm ⁻¹' (extChartAt I p).target) ∩
      {z : Plane | |(fderiv Real ψ z).det| ≠ 0})
  have hTnhds : T ∈ 𝓝 z₀ := by
    exact inter_mem (inter_mem hsourceNhds htargetNhds) hJnhds
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hTnhds
  let s : Set Plane := Metric.closedBall z₀ r
  let B : Set Plane := Metric.ball z₀ r
  let coord : M → Plane := fun x => e (extChartAt I p x)
  let U : Set M := (extChartAt I p).source ∩ coord ⁻¹' B
  have hcoordContinuous : ContinuousOn coord (extChartAt I p).source :=
    e.continuous.comp_continuousOn (continuousOn_extChartAt (I := I) p)
  have hUopen : IsOpen U := by
    exact hcoordContinuous.isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) p) Metric.isOpen_ball
  have hpU : p ∈ U := by
    refine ⟨hpsource, ?_⟩
    change dist (coord p) z₀ < r
    simp only [coord, z₀, dist_self]
    exact hr
  refine ⟨U, hUopen.mem_nhds hpU, ?_⟩
  intro b hb hbU
  let xOf : Plane → M := fun z => (extChartAt I p).symm (e.symm z)
  let J : Plane → Real := fun z => |(fderiv Real ψ z).det|
  let A : Plane → Real := fun z => chartDensity g p (xOf z) * b (xOf z)
  let Q : Plane → Real := fun z => A z / J z
  let G : Plane → Real := fun w => Q (φ.symm w)
  have hsT : s ⊆ T := by
    simpa only [s] using hrs
  have hsSource : s ⊆ φ.source := fun z hz => (hsT hz).1.1
  have hsTarget : ∀ z ∈ s, e.symm z ∈ (extChartAt I p).target :=
    fun z hz => (hsT hz).1.2
  have hsJ : ∀ z ∈ s, J z ≠ 0 := fun z hz => (hsT hz).2
  have hsMeas : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hsCompact : IsCompact s := isCompact_closedBall z₀ r
  have hψDeriv : ∀ z ∈ s,
      HasFDerivWithinAt ψ (fderiv Real ψ z) s z := by
    intro z hz
    exact ((choleskyGradientCoordinates_contDiffAt_of_mem_target
      (I := I) hdim g f p (hsTarget z hz)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hψInj : InjOn ψ s := by
    rw [← hφψ]
    exact φ.injOn.mono hsSource
  have hψImageNhds : ψ '' s ∈ 𝓝 (0 : Plane) := by
    have himage := φ.image_mem_nhds hz₀source (Metric.closedBall_mem_nhds z₀ hr)
    rw [hφz₀] at himage
    simpa only [hφψ, s] using himage
  have hxOfMaps : MapsTo xOf s (extChartAt I p).source := by
    intro z hz
    exact (extChartAt I p).map_target (hsTarget z hz)
  have hxOfMapsBase :
      MapsTo xOf s (trivializationAt E (TangentSpace I) p).baseSet := by
    intro z hz
    rw [trivializationAt_baseSet_eq_chartAt_source,
      ← extChartAt_source_eq_chartAt_source (I := I)]
    exact hxOfMaps hz
  have hxOfContinuous : ContinuousOn xOf s := by
    exact (continuousOn_extChartAt_symm (I := I) p).comp
      e.symm.continuous.continuousOn hsTarget
  have hAContinuous : ContinuousOn A s := by
    exact ((chartDensity_continuousOn (I := I) g p).comp
      hxOfContinuous hxOfMapsBase).mul (hb.comp_continuousOn hxOfContinuous)
  have hJContinuous : ContinuousOn J s := by
    intro z hz
    exact continuous_abs.continuousAt.comp_continuousWithinAt
      (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
        ((choleskyGradientCoordinates_contDiffAt_of_mem_target
          (I := I) hdim g f p (hsTarget z hz)).continuousAt_fderiv
            (by simp)).continuousWithinAt)
  have hQContinuous : ContinuousOn Q s :=
    hAContinuous.div hJContinuous hsJ
  have hφImageTarget : φ '' s ⊆ φ.target := by
    rintro w ⟨z, hz, rfl⟩
    exact φ.map_source (hsSource hz)
  have hφsymmMaps : MapsTo (φ.symm : Plane → Plane) (φ '' s) s := by
    rintro w ⟨z, hz, rfl⟩
    simpa only [φ.left_inv (hsSource hz)] using hz
  have hGContinuous : ContinuousOn G (φ '' s) := by
    exact hQContinuous.comp
      (φ.continuousOn_symm.mono hφImageTarget) hφsymmMaps
  have hφContinuous : ContinuousOn (φ : Plane → Plane) s :=
    φ.continuousOn.mono hsSource
  have hφImageCompact : IsCompact (φ '' s) :=
    hsCompact.image_of_continuousOn hφContinuous
  have hGIntegrable : IntegrableOn G (ψ '' s) volume := by
    rw [← hφψ]
    exact hGContinuous.integrableOn_compact hφImageCompact
  have hφImageNhds : φ '' s ∈ 𝓝 (0 : Plane) := by
    simpa only [hφψ] using hψImageNhds
  have hGAtZero : G 0 = b p / c ^ 2 := by
    have hφsymmZero : φ.symm 0 = z₀ := by
      rw [← hφz₀]
      exact φ.left_inv hz₀source
    have hxOfz₀ : xOf z₀ = p := by
      simp only [xOf, z₀, e, ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I p).left_inv hpsource
    have hdetDensity : Real.sqrt (planeGram (I := I) hdim g p z₀).det =
        chartDensity g p p := by
      rw [planeGram_det (I := I)]
      rw [show (extChartAt I p).symm
          ((modelToPlane (E := E) hdim).symm z₀) = p by
        simpa only [z₀, e, ContinuousLinearEquiv.symm_apply_apply] using
          (extChartAt I p).left_inv hpsource]
      rfl
    have hdensityPos : 0 < chartDensity g p p := by
      apply chartDensity_pos (I := I)
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact mem_chart_source H p
    simp only [G, Q, A, J, hφsymmZero, hxOfz₀]
    rw [hJ₀, hdetDensity]
    field_simp [hc, ne_of_gt hdensityPos]
  have hbase :=
    DifferentialGeometry.Analysis.Integration.tendsto_setIntegral_regularized_quadratic_kernel_jacobian_of_finrank_eq_two
      (F := Plane) (by simp) (a := (1 : Real)) one_ne_zero hsMeas hψDeriv hψInj
        hψImageNhds hGIntegrable (hGContinuous.continuousAt hφImageNhds)
  have hbase' : Tendsto
      (fun ε : Real => ∫ z in s,
        J z * (ε * G (ψ z) * (‖ψ z‖ ^ 2 + ε)⁻¹ ^ 2))
      (𝓝[>] 0) (𝓝 (Real.pi / c ^ 2 * b p)) := by
    have hlimit : Real.pi / (1 : Real) ^ 2 * G 0 =
        Real.pi / c ^ 2 * b p := by
      rw [hGAtZero]
      field_simp [hc]
    rw [hlimit] at hbase
    simpa only [one_pow, one_mul, J, mul_assoc] using hbase
  apply hbase'.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let Fε : M → Real := fun x =>
    ε * b x * (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2
  have hdenNe : ∀ x : M, normGradSqFun (I := I) g f x + ε ≠ 0 := by
    intro x
    exact ne_of_gt (add_pos_of_nonneg_of_pos
      (normGradSqFun_nonneg (I := I) g f x) hε)
  have hFεContinuous : Continuous Fε := by
    have hdenContinuous : Continuous
        (fun x : M => normGradSqFun (I := I) g f x + ε) :=
      (normGradSqFun_continuous (I := I) g f.contMDiff).add continuous_const
    have hinvContinuous : Continuous
        (fun x : M => (normGradSqFun (I := I) g f x + ε)⁻¹) :=
      hdenContinuous.inv₀ hdenNe
    exact (continuous_const.mul hb).mul (hinvContinuous.pow 2)
  have hFεSupport : tsupport Fε ⊆ tsupport b := by
    calc
      tsupport Fε ⊆ tsupport (fun x : M => ε * b x) := tsupport_mul_subset_left
      _ ⊆ tsupport b := tsupport_mul_subset_right
  have hUSource : U ⊆ (chartAt H p).source := by
    intro x hx
    simpa only [extChartAt_source_eq_chartAt_source] using hx.1
  have hglobal :=
    integral_riemannianVolumeMeasure_eq_chartLocal_of_support_in_chart
      (I := I) g p hFεContinuous
        (hFεSupport.trans (hbU.trans hUSource))
  have hchart := integral_chartLocalMeasure_eq_plane
    (I := I) hdim g p Fε hFεContinuous.measurable
  have hsSubsetPlaneTarget :
      s ⊆ e.symm ⁻¹' (extChartAt I p).target := hsTarget
  have hzeroOutside : ∀ z ∈
      (e.symm ⁻¹' (extChartAt I p).target) \ s,
      chartDensity g p (xOf z) * Fε (xOf z) = 0 := by
    intro z hz
    have hzxSource : xOf z ∈ (extChartAt I p).source :=
      (extChartAt I p).map_target hz.1
    have hcoordx : coord (xOf z) = z := by
      simp only [coord, xOf]
      rw [(extChartAt I p).right_inv hz.1]
      exact e.apply_symm_apply z
    have hbzero : b (xOf z) = 0 := by
      by_contra hbne
      have hxtsupport : xOf z ∈ tsupport b := subset_tsupport b hbne
      have hxU := hbU hxtsupport
      have hzB : z ∈ B := by
        rw [← hcoordx]
        exact hxU.2
      exact hz.2 (Metric.ball_subset_closedBall hzB)
    simp only [Fε, hbzero, mul_zero, zero_mul]
  have hplaneRestrict :
      (∫ z in e.symm ⁻¹' (extChartAt I p).target,
        chartDensity g p (xOf z) * Fε (xOf z)) =
      ∫ z in s, chartDensity g p (xOf z) * Fε (xOf z) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((measurableSet_extChartAt_target (I := I) p).preimage
        e.symm.continuous.measurable)
      hsSubsetPlaneTarget hzeroOutside
  have hpoint : ∀ z ∈ s,
      chartDensity g p (xOf z) * Fε (xOf z) =
        J z * (ε * G (ψ z) * (‖ψ z‖ ^ 2 + ε)⁻¹ ^ 2) := by
    intro z hz
    have hφsymmψ : φ.symm (ψ z) = z := by
      rw [← hφψ]
      exact φ.left_inv (hsSource hz)
    have hnorm := choleskyGradientCoordinates_norm_sq
      (I := I) hdim g p f.contMDiff (hsTarget z hz)
    have hnorm' : ‖ψ z‖ ^ 2 = normGradSqFun (I := I) g f (xOf z) := by
      simpa only [ψ, xOf, e] using hnorm
    have hG : G (ψ z) = Q z := by
      simp only [G, hφsymmψ]
    have hJQ : J z * Q z = A z := by
      dsimp only [Q]
      exact mul_div_cancel₀ _ (hsJ z hz)
    calc
      chartDensity g p (xOf z) * Fε (xOf z) =
          ε * A z * (normGradSqFun (I := I) g f (xOf z) + ε)⁻¹ ^ 2 := by
        simp only [Fε, A]
        ring
      _ = J z * (ε * Q z *
          (normGradSqFun (I := I) g f (xOf z) + ε)⁻¹ ^ 2) := by
        rw [← hJQ]
        ring
      _ = J z * (ε * G (ψ z) * (‖ψ z‖ ^ 2 + ε)⁻¹ ^ 2) := by
        rw [hG, hnorm']
  symm
  calc
    (∫ x, ε * b x * (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2
        ∂riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, Fε x ∂riemannianVolumeMeasure (I := I) (M := M) g := rfl
    _ = ∫ x, Fε x ∂chartLocalMeasure (I := I) g p := hglobal
    _ = ∫ z in e.symm ⁻¹' (extChartAt I p).target,
        chartDensity g p (xOf z) * Fε (xOf z) := by
      simpa only [e, xOf] using hchart
    _ = ∫ z in s, chartDensity g p (xOf z) * Fε (xOf z) := hplaneRestrict
    _ = ∫ z in s,
        J z * (ε * G (ψ z) * (‖ψ z‖ ^ 2 + ε)⁻¹ ^ 2) :=
      setIntegral_congr_fun hsMeas hpoint

theorem isNondegenerateCriticalPointAt_of_hessFun_eq_smul_metric
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (x : M)
    (hcrit : IsCriticalPointAt I f x) {c : Real} (hc : c ≠ 0)
    (hhess : ∀ v w : TangentSpace I x,
      hessFun (I := I) g f x v w = c * g.inner x v w) :
    IsNondegenerateCriticalPointAt I f x := by
  let F : E → Real := f ∘ (extChartAt I x).symm
  let y : E := extChartAt I x x
  let e := centeredChartTangentEquiv (I := I) x
  have hxsrc : x ∈ (chartAt H x).source := mem_chart_source H x
  have hxsrc_ext : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source]
    exact hxsrc
  have hytgt : y ∈ (extChartAt I x).target := by
    exact (extChartAt I x).map_source hxsrc_ext
  have hyint : y ∈ interior ((extChartAt I x).target : Set E) :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x hytgt
  have hFsmooth : ContDiffOn Real ∞ F (interior ((extChartAt I x).target : Set E)) :=
    (scalarOnE_contDiffOn (I := I) x f.contMDiff).mono interior_subset
  have hFderiv : DifferentiableAt Real (fderiv Real F) y := by
    have hsmooth : ContDiffOn Real ∞ (fderiv Real F)
        (interior ((extChartAt I x).target : Set E)) :=
      hFsmooth.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])
    exact (hsmooth.contDiffAt (isOpen_interior.mem_nhds hyint)).differentiableAt (by simp)
  have hpartial : ∀ k : Fin (Module.finrank Real E),
      partialDeriv (E := E) k F y = 0 := by
    intro k
    have hbridge :=
      mfderiv_scalar_eq_chart_fderiv
        (I := I) x f hxsrc hyint
          (f.contMDiff.mdifferentiable (by simp) x)
          (centeredChartTangentBasis (I := I) x k)
    have hzero : mvfderiv (I := I) f x
        (centeredChartTangentBasis (I := I) x k) = 0 := by
      change (mfderiv I 𝓘(Real, Real) f x)
        (centeredChartTangentBasis (I := I) x k) = 0
      rw [hcrit]
      rfl
    rw [hzero, trivToE_self_apply, centeredChartTangentBasis_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hbridge
    unfold partialDeriv
    simpa [F, y] using hbridge.symm
  have hiter : ∀ i j : Fin (Module.finrank Real E),
      chartIteratedPartialDeriv (I := I) x f i j y =
        chartHessianBilinAt F y (chartModelBasis E i) (chartModelBasis E j) := by
    intro i j
    let L : (E →L[Real] Real) →L[Real] Real :=
      ContinuousLinearMap.apply Real Real (chartModelBasis E j)
    have hcomp : (fun z : E => fderiv Real F z (chartModelBasis E j)) =
        L ∘ fderiv Real F := rfl
    change partialDeriv (E := E) i (partialDeriv (E := E) j F) y =
      chartHessianBilinAt F y (chartModelBasis E i) (chartModelBasis E j)
    unfold partialDeriv
    rw [hcomp, fderiv_comp y L.differentiableAt hFderiv, L.fderiv]
    rfl
  have hform : chartHessianBilinAt F y =
      (hessFun (I := I) g f x).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap := by
    apply (LinearMap.ext_iff_basis (chartModelBasis E) (chartModelBasis E)).2
    intro i j
    change chartHessianBilinAt F y (chartModelBasis E i) (chartModelBasis E j) =
      hessFun (I := I) g f x (e.symm (chartModelBasis E i))
        (e.symm (chartModelBasis E j))
    rw [show e.symm (chartModelBasis E i) =
          centeredChartTangentBasis (I := I) x i by rfl,
      show e.symm (chartModelBasis E j) =
          centeredChartTangentBasis (I := I) x j by rfl,
      hessFun_basis_apply, ← hiter, chartHessianTensor_def]
    change chartIteratedPartialDeriv (I := I) x f i j y =
      chartIteratedPartialDeriv (I := I) x f i j y -
        ∑ k, chartChristoffel (I := I) g x i j k y * partialDeriv k F y
    simp [hpartial]
  refine ⟨hcrit, ?_⟩
  apply QuadraticMap.separatingLeft_of_anisotropic
  intro u hu
  have hHessZero : hessFun (I := I) g f x (e.symm u) (e.symm u) = 0 := by
    have hraw : chartHessianBilinAt F y u u = 0 := by
      have hraw' : chartHessianBilinAt
          (fun z : E => f ((extChartAt I x).symm z)) (extChartAt I x x) u u = 0 := by
        simpa [chartHessianAt] using hu
      have hfun : (fun z : E => f ((extChartAt I x).symm z)) = F := by
        funext z
        rfl
      rw [hfun] at hraw'
      simpa [y] using hraw'
    rw [hform] at hraw
    exact hraw
  rw [hhess] at hHessZero
  have hinner : g.inner x (e.symm u) (e.symm u) = 0 :=
    (mul_eq_zero.mp hHessZero).resolve_left hc
  have htangent : e.symm u = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos x (e.symm u) hne)) hinner
  apply e.symm.injective
  simpa using htangent

theorem tendsto_setIntegral_regularized_normGradSqFun_inv_sq_smul_of_compact_of_disjoint_criticalPoints
    {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    [T2Space M]
    {μ : Measure M} {s : Set M} (hs : IsCompact s)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯)
    (hdisjoint : Disjoint s (criticalPoints I f))
    {b : M → V} (hb : IntegrableOn b s μ) :
    Tendsto
      (fun ε : Real => ∫ x in s,
        (ε * (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2) • b x ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  by_cases hs_nonempty : s.Nonempty
  · let U : M → Real := normGradSqFun (I := I) g (f : M → Real)
    have hU_cont : Continuous U := normGradSqFun_continuous (I := I) g f.contMDiff
    obtain ⟨x₀, hx₀, hmin⟩ := hs.exists_isMinOn hs_nonempty hU_cont.continuousOn
    let δ : Real := U x₀
    have hδ_nonneg : 0 ≤ δ := normGradSqFun_nonneg (I := I) g f x₀
    have hδ_ne : δ ≠ 0 := by
      intro hδ_zero
      have hx₀_critical : x₀ ∈ criticalPoints I f := by
        change mfderiv I 𝓘(Real, Real) f x₀ = 0
        exact (normGradSqFun_eq_zero_iff (I := I)).mp hδ_zero
      exact Set.disjoint_left.1 hdisjoint hx₀ hx₀_critical
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg hδ_ne.symm
    have hU_meas : AEMeasurable U (μ.restrict s) :=
      hU_cont.aemeasurable.mono_measure Measure.restrict_le_self
    have hδ_le : ∀ᵐ x ∂(μ.restrict s), δ ≤ U x := by
      refine (ae_restrict_iff' hs.measurableSet).2 ?_
      exact Filter.Eventually.of_forall fun x hx => hmin hx
    simpa only [U] using
      DifferentialGeometry.Analysis.Integration.tendsto_integral_regularized_inv_sq_smul_of_integrable_of_ae_lower_bound
        hU_meas hb hδ_pos hδ_le
  · have hs_empty : s = ∅ := not_nonempty_iff_eq_empty.mp hs_nonempty
    subst s
    simp

end DifferentialGeometry.Topology.Morse
end
end
-- ====== end DifferentialGeometry/Topology/Morse/Riemannian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceFlux.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M]

omit [ConnectedSpace M] in
theorem normalizedGradientRicciSoliton_regularized_gradient_divergence
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) (ε : Real) (hε : 0 < ε) (x : M) :
    divergenceG (I := I) g
        (smoothSmul (I := I)
          (fun y : M =>
            (normGradSqFun (I := I) g f y + ε)⁻¹)
          (by
            have hU : ContMDiff I 𝓘(Real, Real) ∞
                (normGradSqFun (I := I) g (f : M → Real)) :=
              normGradSqFun_contMDiff (I := I) g f.contMDiff
            have hden : ContMDiff I 𝓘(Real, Real) ∞
                (fun y : M => normGradSqFun (I := I) g f y + ε) :=
              hU.add contMDiff_const
            apply hden.inv₀
            intro y
            have hnonneg := normGradSqFun_nonneg (I := I) g (f : M → Real) y
            have hpos : 0 < normGradSqFun (I := I) g (f : M → Real) y + ε :=
              add_pos_of_nonneg_of_pos hnonneg hε
            exact ne_of_gt hpos)
          (gradG (I := I) g f)) x =
      ε * (1 - metricScalarAt (I := I) (M := M) g x) *
        (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 := by
  let U : M → Real := normGradSqFun (I := I) g (f : M → Real)
  let d : M → Real := fun y => U y + ε
  have hU_smooth : ContMDiff I 𝓘(Real, Real) ∞ U := by
    exact normGradSqFun_contMDiff (I := I) g f.contMDiff
  have hd_smooth : ContMDiff I 𝓘(Real, Real) ∞ d := by
    exact hU_smooth.add contMDiff_const
  have hd_ne : ∀ y : M, d y ≠ 0 := by
    intro y
    have hnonneg := normGradSqFun_nonneg (I := I) g (f : M → Real) y
    have hpos : 0 < normGradSqFun (I := I) g (f : M → Real) y + ε :=
      add_pos_of_nonneg_of_pos hnonneg hε
    exact ne_of_gt (by simpa [d, U] using hpos)
  have hphi_smooth : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => (d y)⁻¹) := by
    exact hd_smooth.inv₀ hd_ne
  have hU_eq : ∀ y : M,
      U y = f y - metricScalarAt (I := I) (M := M) g y := by
    intro y
    have hpotential := normalizedGradientRicciSoliton_potential_equation (I := I) h y
    change normGradSqFun (I := I) g (f : M → Real) y =
      f y - metricScalarAt (I := I) (M := M) g y
    rw [normGradSqFun_def]
    linarith
  have hU_grad : ∀ y : M,
      gradientFun (I := I) g U y =
        (1 - metricScalarAt (I := I) (M := M) g y) •
          gradientFun (I := I) g f y := by
    intro y
    have hU_fun : U = fun z : M => f z - metricScalarAt (I := I) (M := M) g z :=
      funext hU_eq
    rw [hU_fun, gradientFun_sub (I := I) g
      ((f.contMDiff y).mdifferentiableAt (by simp))
      ((metricScalar_smooth (I := I) (M := M) g y).mdifferentiableAt (by simp))]
    have hscalar := normalizedGradientRicciSoliton_gradient_scalar_of_finrank_eq_two
      (I := I) h hdim y
    have hscalar' : gradientFun (I := I) g
        (fun z : M => metricScalarAt (I := I) (M := M) g z) y =
        metricScalarAt (I := I) (M := M) g y • gradientFun (I := I) g f y := by
      calc
        gradientFun (I := I) g
              (fun z : M => metricScalarAt (I := I) (M := M) g z) y =
            gradFun (I := I) g
              (fun z : M => metricScalarAt (I := I) (M := M) g z) y :=
          Connection.gradient_eq_gradFun (I := I) g
            (fun z : M => metricScalarAt (I := I) (M := M) g z) y
        _ = metricScalarAt (I := I) (M := M) g y •
            gradFun (I := I) g f y := hscalar
        _ = metricScalarAt (I := I) (M := M) g y •
            gradientFun (I := I) g f y := by
          rw [Connection.gradient_eq_gradFun]
    rw [hscalar']
    calc
      gradientFun (I := I) g f y -
          metricScalarAt (I := I) (M := M) g y • gradientFun (I := I) g f y =
        (1 : Real) • gradientFun (I := I) g f y -
          metricScalarAt (I := I) (M := M) g y • gradientFun (I := I) g f y := by
            rw [one_smul]
      _ = (1 - metricScalarAt (I := I) (M := M) g y) •
          gradientFun (I := I) g f y := by
            rw [sub_smul]
  have hd_grad : ∀ y : M,
      gradientFun (I := I) g d y =
        (1 - metricScalarAt (I := I) (M := M) g y) •
          gradientFun (I := I) g f y := by
    intro y
    dsimp [d]
    have hUy : MDifferentiableAt I 𝓘(Real, Real) U y :=
      (hU_smooth y).mdifferentiableAt (by simp)
    rw [gradientFun_add (I := I) g
      hUy
      (mdifferentiableAt_const (c := ε)), gradientFun_const, add_zero]
    exact hU_grad y
  have hphi_grad : ∀ y : M,
      gradientFun (I := I) g (fun z : M => (d z)⁻¹) y =
        -(d y ^ 2)⁻¹ •
          ((1 - metricScalarAt (I := I) (M := M) g y) •
            gradientFun (I := I) g f y) := by
    intro y
    have hdy : MDifferentiableAt I 𝓘(Real, Real) d y :=
      (hd_smooth y).mdifferentiableAt (by simp)
    have hcomp := gradientFun_comp (I := I) g
      (hasDerivAt_inv (hd_ne y)).differentiableAt hdy
    rw [hcomp, deriv_inv, hd_grad]
  have hinner : ∀ y : M,
      g.inner y (gradientFun (I := I) g f y)
          (gradientFun (I := I) g f y) = U y := by
    intro y
    change g.inner y (gradFun (I := I) g (f : M → Real) y)
        (gradFun (I := I) g (f : M → Real) y) =
      normGradSqFun (I := I) g (f : M → Real) y
    rfl
  have hdiv := divergence_g_smoothSmul (I := I) g
    (fun y : M => (d y)⁻¹) hphi_smooth (gradG (I := I) g f) x
  rw [hdiv]
  rw [← Δ_g_def (I := I) g f x]
  rw [normalizedGradientRicciSoliton_laplacian_potential_of_finrank_eq_two
    (I := I) h hdim x]
  rw [tangentSectionAction_grad_g_eq_inner (I := I) g hphi_smooth
    (gradG (I := I) g f) x]
  have hgradphi_section :
      (gradG (I := I) g
          ⟨(fun y : M => (d y)⁻¹), hphi_smooth⟩) x =
        gradientFun (I := I) g (fun y : M => (d y)⁻¹) x :=
    grad_g_apply (I := I) g
      ⟨(fun y : M => (d y)⁻¹), hphi_smooth⟩ x
  have hgradf_section :
      (gradG (I := I) g f) x = gradientFun (I := I) g f x :=
    grad_g_apply (I := I) g f x
  rw [hgradf_section, hgradphi_section, hphi_grad]
  have hinner_nested :
      ((g.inner x) (gradientFun (I := I) g f x))
          ((-(d x ^ 2)⁻¹) •
            ((1 - metricScalarAt (I := I) (M := M) g x) •
              gradientFun (I := I) g f x)) =
        -(d x ^ 2)⁻¹ * (1 - metricScalarAt (I := I) (M := M) g x) * U x := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hinner]
    ring
  change (d x)⁻¹ * (1 - metricScalarAt (I := I) (M := M) g x) +
      ((g.inner x) (gradientFun (I := I) g f x))
        ((-(d x ^ 2)⁻¹) •
          ((1 - metricScalarAt (I := I) (M := M) g x) •
            gradientFun (I := I) g f x)) = _
  rw [hinner_nested]
  dsimp [d, U]
  field_simp [hd_ne x]
  ring

omit [ConnectedSpace M] in
theorem normalizedGradientRicciSoliton_regularized_gradient_integral_eq_zero
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) (ε : Real) (hε : 0 < ε) :
    ∫ y, ε * (1 - metricScalarAt (I := I) (M := M) g y) *
        (normGradSqFun (I := I) g f y + ε)⁻¹ ^ 2
      ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  let U : M → Real := normGradSqFun (I := I) g (f : M → Real)
  let d : M → Real := fun y => U y + ε
  have hU_smooth : ContMDiff I 𝓘(Real, Real) ∞ U := by
    exact normGradSqFun_contMDiff (I := I) g f.contMDiff
  have hd_smooth : ContMDiff I 𝓘(Real, Real) ∞ d := by
    exact hU_smooth.add contMDiff_const
  have hd_ne : ∀ y : M, d y ≠ 0 := by
    intro y
    have hnonneg := normGradSqFun_nonneg (I := I) g (f : M → Real) y
    have hpos : 0 < normGradSqFun (I := I) g (f : M → Real) y + ε :=
      add_pos_of_nonneg_of_pos hnonneg hε
    exact ne_of_gt (by simpa [d, U] using hpos)
  have hphi_smooth : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M => (d y)⁻¹) := by
    exact hd_smooth.inv₀ hd_ne
  let X := smoothSmul (I := I) (fun y : M => (d y)⁻¹)
    hphi_smooth (gradG (I := I) g f)
  have hzero := integral_divergence_eq_zero_of_compact (I := I) g X
  have hpoint : ∀ y : M,
      divergenceG (I := I) g X y =
        ε * (1 - metricScalarAt (I := I) (M := M) g y) *
          (normGradSqFun (I := I) g f y + ε)⁻¹ ^ 2 := by
    intro y
    dsimp [X, d, U]
    exact normalizedGradientRicciSoliton_regularized_gradient_divergence
      (I := I) h hdim ε hε y
  calc
    ∫ y, ε * (1 - metricScalarAt (I := I) (M := M) g y) *
          (normGradSqFun (I := I) g f y + ε)⁻¹ ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ y, divergenceG (I := I) g X y
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => (hpoint y).symm)
    _ = 0 := hzero

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceFlux.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceMorse.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry

open Curvature Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma strictMonoOn_mul_exp_neg_Iic_one :
    StrictMonoOn (fun x : Real => x * Real.exp (-x)) (Set.Iic 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic 1) (by fun_prop)
  intro x hx
  rw [interior_Iic] at hx
  change x < 1 at hx
  have hexp : HasDerivAt (fun y : Real => Real.exp (-y))
      (-Real.exp (-x)) x := by
    simpa using! (hasDerivAt_neg x).exp
  have hderiv : HasDerivAt (fun y : Real => y * Real.exp (-y))
      ((1 - x) * Real.exp (-x)) x := by
    simpa [sub_mul] using! (hasDerivAt_id x).mul hexp
  rw [hderiv.deriv]
  exact mul_pos (sub_pos.mpr hx) (Real.exp_pos _)

private lemma strictAntiOn_mul_exp_neg_Ici_one :
    StrictAntiOn (fun x : Real => x * Real.exp (-x)) (Set.Ici 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 1) (by fun_prop)
  intro x hx
  rw [interior_Ici] at hx
  change 1 < x at hx
  have hexp : HasDerivAt (fun y : Real => Real.exp (-y))
      (-Real.exp (-x)) x := by
    simpa using! (hasDerivAt_neg x).exp
  have hderiv : HasDerivAt (fun y : Real => y * Real.exp (-y))
      ((1 - x) * Real.exp (-x)) x := by
    simpa [sub_mul] using! (hasDerivAt_id x).mul hexp
  rw [hderiv.deriv]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hx) (Real.exp_pos _)

private abbrev Plane := EuclideanSpace Real (Fin 2)

private lemma isConnected_source_inter_preimage_sphere
    {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X Plane) {r R : Real}
    (hr : 0 ≤ r) (hrR : r < R)
    (hball : Metric.ball (0 : Plane) R ⊆ e.target) :
    IsConnected (e.source ∩ e ⁻¹' Metric.sphere (0 : Plane) r) := by
  have hsphereTarget : Metric.sphere (0 : Plane) r ⊆ e.target :=
    (Metric.sphere_subset_ball hrR).trans hball
  have himage : e.symm '' Metric.sphere (0 : Plane) r =
      e.source ∩ e ⁻¹' Metric.sphere (0 : Plane) r := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzTarget := hsphereTarget hz
      refine ⟨e.map_target hzTarget, ?_⟩
      change e (e.symm z) ∈ Metric.sphere (0 : Plane) r
      rw [e.right_inv hzTarget]
      exact hz
    · rintro ⟨hxsource, hxe⟩
      exact ⟨e x, hxe, e.left_inv hxsource⟩
  rw [← himage]
  have hrank : 1 < Module.rank Real Plane := by
    rw [← Module.finrank_eq_rank]
    norm_num [Plane]
  exact (isConnected_sphere (E := Plane) hrank 0 hr).image
    e.symm (e.continuousOn_symm.mono hsphereTarget)

private lemma exists_gt_strictMonoOn_sub_const_mul_exp
    {c a : Real} (hc : 0 ≤ c) (ha : c * Real.exp a < 1) :
    ∃ T : Real, a < T ∧
      StrictMonoOn (fun s : Real => s - c * Real.exp s) (Set.Iic T) := by
  let U : Set Real := {s | c * Real.exp s < 1}
  have hUOpen : IsOpen U :=
    isOpen_lt (continuous_const.mul Real.continuous_exp) continuous_const
  have haU : a ∈ U := ha
  obtain ⟨l, u, ⟨hla, hau⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hUOpen.mem_nhds haU)
  let T := (a + u) / 2
  have haT : a < T := by dsimp [T]; linarith
  have hTu : T < u := by dsimp [T]; linarith
  have hTU : T ∈ U := hlu ⟨lt_trans hla haT, hTu⟩
  refine ⟨T, haT, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Iic T) (by fun_prop)
  intro x hx
  rw [interior_Iic] at hx
  change x < T at hx
  have hderiv : HasDerivAt (fun s : Real => s - c * Real.exp s)
      (1 - c * Real.exp x) x := by
    simpa using! (hasDerivAt_id x).sub ((Real.hasDerivAt_exp x).const_mul c)
  rw [hderiv.deriv]
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hx)) hc).trans_lt hTU

private lemma exists_lt_strictAntiOn_sub_const_mul_exp
    {c a : Real} (hc : 0 ≤ c) (ha : 1 < c * Real.exp a) :
    ∃ T : Real, T < a ∧
      StrictAntiOn (fun s : Real => s - c * Real.exp s) (Set.Ici T) := by
  let U : Set Real := {s | 1 < c * Real.exp s}
  have hUOpen : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)
  have haU : a ∈ U := ha
  obtain ⟨l, u, ⟨hla, hau⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hUOpen.mem_nhds haU)
  let T := (l + a) / 2
  have hlT : l < T := by dsimp [T]; linarith
  have hTa : T < a := by dsimp [T]; linarith
  have hTU : T ∈ U := hlu ⟨hlT, lt_trans hTa hau⟩
  refine ⟨T, hTa, ?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Ici T) (by fun_prop)
  intro x hx
  rw [interior_Ici] at hx
  change T < x at hx
  have hderiv : HasDerivAt (fun s : Real => s - c * Real.exp s)
      (1 - c * Real.exp x) x := by
    simpa using! (hasDerivAt_id x).sub ((Real.hasDerivAt_exp x).const_mul c)
  rw [hderiv.deriv]
  apply sub_neg.mpr
  exact hTU.trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hx)) hc)

private noncomputable def connectedComponentsEquivOfPairwiseDisjointOpenConnectedCover
    {X J : Type*} [TopologicalSpace X] (U : J → Set X)
    (hopen : ∀ j, IsOpen (U j))
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcover : ⋃ j, U j = Set.univ)
    (hconn : ∀ j, IsConnected (U j)) :
    ConnectedComponents X ≃ J := by
  apply ConnectedComponents.equivOfIsClopenOfIsConnected _ hdisj hcover hconn
  intro j
  refine ⟨?_, hopen j⟩
  rw [← isOpen_compl_iff]
  have hcompl : (U j)ᶜ = ⋃ k : {k : J // k ≠ j}, U k := by
    ext x
    constructor
    · intro hx
      have hxcover : x ∈ ⋃ k, U k := by rw [hcover]; trivial
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxcover
      have hkj : k ≠ j := by
        intro hkj
        subst k
        exact hx hxk
      exact Set.mem_iUnion.mpr ⟨⟨k, hkj⟩, hxk⟩
    · rintro hx hxu
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hdisj k.property) hxk hxu
  rw [hcompl]
  exact isOpen_iUnion fun k => hopen k

private lemma isConnected_of_image_subtype_val
    {X : Type*} [TopologicalSpace X] {s : Set X} {U : Set s}
    (hU : IsConnected (Subtype.val '' U)) :
    IsConnected U := by
  refine ⟨?_, ?_⟩
  · exact Set.image_nonempty.mp hU.nonempty
  · exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp hU.isPreconnected

private lemma sum_eq_zero_partitioned_by_equicardinal_predicates
    {X : Type*} [Fintype X] (P Q : X → Prop)
    (e : {x : X // P x} ≃ {x : X // Q x})
    (hcover : ∀ x, P x ∨ Q x) (hdisj : ∀ x, ¬(P x ∧ Q x))
    (hPnonempty : Nonempty {x : X // P x})
    (F : X → Real) (A B : Real)
    (hPA : ∀ x, P x → F x = A) (hQB : ∀ x, Q x → F x = B)
    (hsum : ∑ x, F x = 0) :
    A + B = 0 := by
  classical
  have hQiff : ∀ x, Q x ↔ ¬P x := by
    intro x
    constructor
    · intro hxQ hxP
      exact hdisj x ⟨hxP, hxQ⟩
    · intro hxP
      exact (hcover x).resolve_left hxP
  have hcard : (Finset.univ.filter P).card =
      (Finset.univ.filter fun x => ¬P x).card := by
    calc
      (Finset.univ.filter P).card = Fintype.card {x : X // P x} := by
        simpa using (Fintype.card_subtype P).symm
      _ = Fintype.card {x : X // Q x} := Fintype.card_congr e
      _ = (Finset.univ.filter Q).card := by
        simpa using Fintype.card_subtype Q
      _ = (Finset.univ.filter fun x => ¬P x).card := by
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hQiff x
  have hsumP : ∑ x ∈ Finset.univ with P x, F x =
      (Finset.univ.filter P).card * A := by
    calc
      ∑ x ∈ Finset.univ with P x, F x =
          ∑ _x ∈ Finset.univ with P _x, A := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hPA x (Finset.mem_filter.mp hx).2
      _ = (Finset.univ.filter P).card * A := by simp
  have hsumNotP : ∑ x ∈ Finset.univ with ¬P x, F x =
      (Finset.univ.filter fun x => ¬P x).card * B := by
    calc
      ∑ x ∈ Finset.univ with ¬P x, F x =
          ∑ _x ∈ Finset.univ with ¬P _x, B := by
            apply Finset.sum_congr rfl
            intro x hx
            exact hQB x ((hQiff x).2 (Finset.mem_filter.mp hx).2)
      _ = (Finset.univ.filter fun x => ¬P x).card * B := by simp
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ P F
  rw [hsumP, hsumNotP, ← hcard, hsum] at hsplit
  have hcardPos : 0 < (Finset.univ.filter P).card := by
    obtain ⟨x, hx⟩ := hPnonempty
    exact Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hcardReal : (0 : Real) < (Finset.univ.filter P).card := by
    exact_mod_cast hcardPos
  nlinarith

private lemma strictAntiOn_two_sub_mul_exp_sub_two_sub_mul_exp_neg_Iic_one :
    StrictAntiOn
      (fun x : Real => (2 - x) * Real.exp (x - 2) - x * Real.exp (-x))
      (Set.Iic 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic 1) (by fun_prop)
  intro x hx
  rw [interior_Iic] at hx
  change x < 1 at hx
  have hderivFirst : deriv
      (fun y : Real => (2 - y) * Real.exp (y - 2)) x =
      (1 - x) * Real.exp (x - 2) := by
    change deriv ((fun y : Real => 2 - y) * fun y : Real => Real.exp (y - 2)) x = _
    rw [deriv_mul (by fun_prop) (by fun_prop), deriv_const_sub_id,
      deriv_exp (by fun_prop), deriv_sub_const, deriv_id'']
    ring
  have hderivSecond : deriv
      (fun y : Real => y * Real.exp (-y)) x =
      (1 - x) * Real.exp (-x) := by
    have hexp : HasDerivAt (fun y : Real => Real.exp (-y))
        (-Real.exp (-x)) x := by
      simpa using! (hasDerivAt_neg x).exp
    have hmul := (hasDerivAt_id x).mul hexp
    change deriv (id * fun y : Real => Real.exp (-y)) x = _
    rw [hmul.deriv]
    simp only [id_eq]
    ring
  change deriv
    ((fun y : Real => (2 - y) * Real.exp (y - 2)) -
      fun y : Real => y * Real.exp (-y)) x < 0
  rw [deriv_sub (by fun_prop) (by fun_prop), hderivFirst, hderivSecond]
  rw [← mul_sub]
  apply mul_neg_of_pos_of_neg
  · exact sub_pos.mpr hx
  · exact sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem normalizedGradientRicciSoliton_metricScalarAt_ne_one_at_criticalPoint_of_finrank_eq_two_of_not_constant
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) (x : M)
    (hcrit : IsCriticalPointAt I f x) :
    metricScalarAt (I := I) (M := M) g x ≠ 1 := by
  intro hscalarx
  apply hnonconstant
  have hgradx : gradFun (I := I) g f x = 0 :=
    gradFun_eq_zero_of_mfderiv_eq_zero (I := I) g f hcrit
  have hf :=
    normalizedGradientRicciSoliton_potential_eq_one_of_finrank_eq_two_of_scalar_eq_one_of_gradient_eq_zero
      (I := I) h hdim x hscalarx hgradx
  intro y z
  rw [hf y, hf z]

theorem normalizedGradientRicciSoliton_isNondegenerateCriticalPointAt_of_finrank_eq_two_of_not_constant
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) (x : M)
    (hcrit : IsCriticalPointAt I f x) :
    IsNondegenerateCriticalPointAt I f x := by
  apply isNondegenerateCriticalPointAt_of_hessFun_eq_smul_metric
    (c := (1 - metricScalarAt (I := I) (M := M) g x) / 2) g f x hcrit
  · exact div_ne_zero
      (sub_ne_zero.mpr
        (normalizedGradientRicciSoliton_metricScalarAt_ne_one_at_criticalPoint_of_finrank_eq_two_of_not_constant
          (I := I) h hdim hnonconstant x hcrit).symm)
      (by norm_num)
  · intro v w
    exact normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two
      (I := I) h hdim x v w

theorem normalizedGradientRicciSoliton_finite_criticalPoints_of_compact_of_finrank_eq_two_of_not_constant
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) :
    (criticalPoints I f).Finite :=
  finite_criticalPoints_of_compact_of_isNondegenerate f f.contMDiff fun p hp =>
    normalizedGradientRicciSoliton_isNondegenerateCriticalPointAt_of_finrank_eq_two_of_not_constant
      h hdim hnonconstant p hp

private theorem exists_local_regularized_gradient_flux_limit
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) (p : M)
    (hcrit : IsCriticalPointAt I f p) :
    ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ b : M → Real,
      Continuous b → tsupport b ⊆ U →
        Tendsto
          (fun ε : Real => ∫ x,
            ε * (1 - metricScalarAt (I := I) (M := M) g x) * b x *
              (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2
                ∂riemannianVolumeMeasure (I := I) (M := M) g)
          (𝓝[>] 0)
          (𝓝 (4 * Real.pi /
            (1 - metricScalarAt (I := I) (M := M) g p) * b p)) := by
  let R : M → Real := fun x => metricScalarAt (I := I) (M := M) g x
  have hRne : R p ≠ 1 :=
    normalizedGradientRicciSoliton_metricScalarAt_ne_one_at_criticalPoint_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant p hcrit
  have hc : (1 - R p) / 2 ≠ 0 := by
    intro hzero
    apply hRne
    linarith
  obtain ⟨U, hU, hlim⟩ :=
    exists_nhds_tendsto_integral_regularized_normGradSqFun_inv_sq_mul_of_hessFun_eq_smul_metric_of_finrank_eq_two
      (I := I) hdim g f p hcrit hc
        (normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two
          (I := I) h hdim p)
  refine ⟨U, hU, ?_⟩
  intro b hb hbU
  let B : M → Real := fun x => (1 - R x) * b x
  have hB : Continuous B :=
    (continuous_const.sub (metricScalar_smooth (I := I) (M := M) g).continuous).mul hb
  have hBSupport : tsupport B ⊆ U :=
    tsupport_mul_subset_right.trans hbU
  have ht := hlim B hB hBSupport
  have hlimit :
      Real.pi / ((1 - R p) / 2) ^ 2 * B p =
        4 * Real.pi / (1 - R p) * b p := by
    dsimp only [B]
    field_simp [sub_ne_zero.mpr hRne.symm]
    ring
  rw [hlimit] at ht
  simpa only [B, R, mul_assoc] using ht

omit [I.Boundaryless] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [ConnectedSpace M] in
private theorem exists_finite_bumps
    {s : Set M} (hs : s.Finite)
    (U : ↥hs.toFinset → Set M)
    (hU : ∀ p : ↥hs.toFinset, U p ∈ 𝓝 (p : M)) :
    ∃ χ : ∀ p : ↥hs.toFinset, SmoothBumpFunction I (p : M),
      (∀ p, tsupport (χ p : M → Real) ⊆ U p) ∧
      ∀ q ∈ s,
        (fun x : M => 1 - ∑ p : ↥hs.toFinset, (χ p : M → Real) x) =ᶠ[𝓝 q] 0 := by
  classical
  have hnhds : ∀ p : ↥hs.toFinset,
      U p ∩ (s \ {(p : M)})ᶜ ∈ 𝓝 (p : M) := by
    intro p
    apply inter_mem (hU p)
    apply hs.sdiff.isClosed.isOpen_compl.mem_nhds
    exact fun hp => hp.2 rfl
  have hbump : ∀ p : ↥hs.toFinset,
      ∃ χ : SmoothBumpFunction I (p : M),
        tsupport (χ : M → Real) ⊆ U p ∩ (s \ {(p : M)})ᶜ := by
    intro p
    obtain ⟨χ, _, hχ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) (p : M)).mem_iff.mp
        (hnhds p)
    exact ⟨χ, hχ⟩
  choose χ hχ using hbump
  refine ⟨χ, fun p => (hχ p).trans inter_subset_left, ?_⟩
  intro q hq
  let q' : ↥hs.toFinset := ⟨q, hs.mem_toFinset.mpr hq⟩
  have hnear : ∀ p : ↥hs.toFinset,
      ∀ᶠ x in 𝓝 q, (χ p : M → Real) x = if p = q' then 1 else 0 := by
    intro p
    by_cases hp : p = q'
    · subst p
      filter_upwards [(χ q').eventuallyEq_one] with x hx
      simpa only [ite_eq_left, Pi.one_apply] using hx
    · have hqNotSupport : q ∉ tsupport (χ p : M → Real) := by
        intro hqSupport
        have hqAvoid := (hχ p hqSupport).2
        apply hqAvoid
        refine ⟨hq, ?_⟩
        intro hqp
        apply hp
        apply Subtype.ext
        simpa only [q'] using hqp.symm
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hqNotSupport] with x hx
      simpa only [hp, ite_false, Pi.zero_apply] using hx
  have hall : ∀ᶠ x in 𝓝 q, ∀ p ∈ (Finset.univ : Finset ↥hs.toFinset),
      (χ p : M → Real) x = if p = q' then 1 else 0 :=
    (eventually_all_finset (Finset.univ : Finset ↥hs.toFinset)).2
      (fun p _ => hnear p)
  filter_upwards [hall] with x hx
  have hsum : (∑ p : ↥hs.toFinset, (χ p : M → Real) x) =
      ∑ p : ↥hs.toFinset, if p = q' then 1 else 0 :=
    Finset.sum_congr rfl fun p hp => hx p hp
  rw [hsum]
  simp

private theorem sum_regularized_gradient_flux_at_criticalPoints_eq_zero
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z)
    (hfinite : (criticalPoints I f).Finite) :
    (∑ p : ↥hfinite.toFinset,
      4 * Real.pi /
        (1 - metricScalarAt (I := I) (M := M) g (p : M))) = 0 := by
  classical
  let C := hfinite.toFinset
  let R : M → Real := fun x => metricScalarAt (I := I) (M := M) g x
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  have hlocal : ∀ p : ↥C, ∃ U : Set M, U ∈ 𝓝 (p : M) ∧
      ∀ b : M → Real, Continuous b → tsupport b ⊆ U →
        Tendsto
          (fun ε : Real => ∫ x,
            ε * (1 - R x) * b x *
              (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 ∂μ)
          (𝓝[>] 0) (𝓝 (4 * Real.pi / (1 - R p) * b p)) := by
    intro p
    have hpcrit : (p : M) ∈ criticalPoints I f := by
      exact hfinite.mem_toFinset.mp p.property
    simpa only [R, μ] using
      exists_local_regularized_gradient_flux_limit
        (I := I) h hdim hnonconstant (p : M) hpcrit
  choose U hU hlimit using hlocal
  obtain ⟨χ, hχSupport, hχNear⟩ :=
    exists_finite_bumps (I := I) hfinite U hU
  let φ : M → Real := fun x => ∑ p : ↥C, (χ p : M → Real) x
  let B : M → Real := fun x => (1 - R x) * (1 - φ x)
  let s : Set M := tsupport B
  let localIntegral : ↥C → Real → Real := fun p ε => ∫ x,
    ε * (1 - R x) * (χ p : M → Real) x *
      (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 ∂μ
  let remainderIntegral : Real → Real := fun ε => ∫ x in s,
    (ε * (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2) • B x ∂μ
  have hφContinuous : Continuous φ := by
    exact continuous_finsetSum Finset.univ fun p _ => (χ p).continuous
  have hBContinuous : Continuous B := by
    exact (continuous_const.sub
      (metricScalar_smooth (I := I) (M := M) g).continuous).mul
        (continuous_const.sub hφContinuous)
  have hsCompact : IsCompact s := by
    exact (isClosed_tsupport B).isCompact
  have hsDisjoint : Disjoint s (criticalPoints I f) := by
    rw [Set.disjoint_left]
    intro x hxs hxcrit
    have hnear : ∀ᶠ y in 𝓝 x, B y = 0 := by
      filter_upwards [hχNear x hxcrit] with y hy
      change 1 - ∑ p, (χ p : M → Real) y = 0 at hy
      change (1 - R y) * (1 - ∑ p, (χ p : M → Real) y) = 0
      rw [hy, mul_zero]
    have hxNotSupport : x ∉ tsupport B :=
      notMem_tsupport_iff_eventuallyEq.mpr (by
        filter_upwards [hnear] with y hy
        simpa only [Pi.zero_apply] using hy)
    exact hxNotSupport hxs
  have hBIntegrable : Integrable B μ := by
    exact DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hBContinuous (HasCompactSupport.of_compactSpace B)
  have hremTendsto : Tendsto remainderIntegral (𝓝[>] 0) (𝓝 0) := by
    simpa only [remainderIntegral, μ] using
      tendsto_setIntegral_regularized_normGradSqFun_inv_sq_smul_of_compact_of_disjoint_criticalPoints
        (I := I) hsCompact g f hsDisjoint hBIntegrable.integrableOn
  have hlocalTendsto : ∀ p : ↥C,
      Tendsto (localIntegral p) (𝓝[>] 0)
        (𝓝 (4 * Real.pi / (1 - R p))) := by
    intro p
    simpa only [localIntegral, SmoothBumpFunction.eq_one, mul_one] using
      hlimit p (χ p : M → Real) (χ p).continuous (hχSupport p)
  have hsumTendsto : Tendsto
      (fun ε => ∑ p : ↥C, localIntegral p ε) (𝓝[>] 0)
      (𝓝 (∑ p : ↥C, 4 * Real.pi / (1 - R p))) :=
    tendsto_finsetSum Finset.univ fun p _ => hlocalTendsto p
  have hsumEqNegRemainder : ∀ᶠ ε in 𝓝[>] (0 : Real),
      (∑ p : ↥C, localIntegral p ε) = -remainderIntegral ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hdenNe : ∀ x : M,
        normGradSqFun (I := I) g f x + ε ≠ 0 := by
      intro x
      exact ne_of_gt (add_pos_of_nonneg_of_pos
        (normGradSqFun_nonneg (I := I) g f x) hε)
    have hdenContinuous : Continuous
        (fun x : M => (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2) :=
      ((normGradSqFun_continuous (I := I) g f.contMDiff).add
        continuous_const).inv₀ hdenNe |>.pow 2
    let A : ↥C → M → Real := fun p x =>
      ε * (1 - R x) * (χ p : M → Real) x *
        (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2
    let D : M → Real := fun x =>
      (ε * (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2) • B x
    have hAIntegrable : ∀ p ∈ (Finset.univ : Finset ↥C), Integrable (A p) μ := by
      intro p _
      apply DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        (I := I) g
      · exact (((continuous_const.mul
          (continuous_const.sub
            (metricScalar_smooth (I := I) (M := M) g).continuous)).mul
              (χ p).continuous).mul hdenContinuous)
      · exact HasCompactSupport.of_compactSpace (A p)
    have hASumIntegrable : Integrable (fun x => ∑ p : ↥C, A p x) μ :=
      integrable_finsetSum Finset.univ hAIntegrable
    have hDContinuous : Continuous D := by
      exact (continuous_const.mul hdenContinuous).smul hBContinuous
    have hDIntegrable : Integrable D μ := by
      exact DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        (I := I) g hDContinuous (HasCompactSupport.of_compactSpace D)
    have hdecomp :
        (∑ p : ↥C, localIntegral p ε) + ∫ x, D x ∂μ =
          ∫ x, ε * (1 - R x) *
            (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 ∂μ := by
      change (∑ p ∈ (Finset.univ : Finset ↥C), ∫ x, A p x ∂μ) +
          ∫ x, D x ∂μ = _
      rw [← MeasureTheory.integral_finsetSum Finset.univ hAIntegrable,
        ← integral_add hASumIntegrable hDIntegrable]
      apply integral_congr_ae
      filter_upwards with x
      calc
        (∑ p : ↥C, A p x) + D x =
            ε * (1 - R x) * (∑ p : ↥C, (χ p : M → Real) x) *
                (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 + D x := by
          congr 1
          simp only [A]
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.mul_sum]
        _ = ε * (1 - R x) *
            (normGradSqFun (I := I) g f x + ε)⁻¹ ^ 2 := by
          simp only [D, B, φ, smul_eq_mul]
          ring
    have hglobal :=
      normalizedGradientRicciSoliton_regularized_gradient_integral_eq_zero
        (I := I) h hdim ε hε
    have hdecompZero : (∑ p : ↥C, localIntegral p ε) + ∫ x, D x ∂μ = 0 := by
      rw [hdecomp]
      simpa only [R, μ] using hglobal
    have hremEq : ∫ x, D x ∂μ = remainderIntegral ε := by
      simp only [remainderIntegral]
      rw [← integral_indicator hsCompact.measurableSet]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        have hBx : B x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [D, hBx, smul_zero]
    rw [hremEq] at hdecompZero
    exact eq_neg_of_add_eq_zero_left hdecompZero
  have hsumTendstoZero : Tendsto
      (fun ε => ∑ p : ↥C, localIntegral p ε) (𝓝[>] 0) (𝓝 0) := by
    have hneg := hremTendsto.neg
    have heq :
        (fun ε => ∑ p : ↥C, localIntegral p ε) =ᶠ[𝓝[>] 0]
          (fun ε => -remainderIntegral ε) := hsumEqNegRemainder
    simpa only [neg_zero] using hneg.congr' heq.symm
  have hsumZero : (∑ p : ↥C, 4 * Real.pi / (1 - R p)) = 0 :=
    tendsto_nhds_unique hsumTendsto hsumTendstoZero
  simpa only [C, R] using hsumZero

theorem normalizedGradientRicciSoliton_metricScalarAt_lt_one_at_local_min_of_finrank_eq_two_of_not_constant
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) (x : M)
    (hmin : IsLocalMin f x) :
    metricScalarAt (I := I) (M := M) g x < 1 := by
  have hgradx : gradFun (I := I) g f x = 0 := by
    exact gradientFun_eq_zero_of_isLocalMin (I := I) g hmin
      ((f.contMDiff x).mdifferentiableAt (by simp))
  have hscalarNe : metricScalarAt (I := I) (M := M) g x ≠ 1 := by
    intro hscalarx
    apply hnonconstant
    have hf :=
      normalizedGradientRicciSoliton_potential_eq_one_of_finrank_eq_two_of_scalar_eq_one_of_gradient_eq_zero
        (I := I) h hdim x hscalarx hgradx
    intro y z
    rw [hf y, hf z]
  have hfinrank : Module.finrank Real (TangentSpace I x) = 2 := by
    rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
    exact hdim
  let _ : Nontrivial (TangentSpace I x) :=
    Module.nontrivial_of_finrank_pos (by rw [hfinrank]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have hhess := hessFun_apply_self_nonneg_at_spatial_min
    (I := I) g hmin f.contMDiff v
  rw [normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two
    (I := I) h hdim x v v] at hhess
  have hinner : 0 < g.inner x v v := g.pos x v hv
  have hle : metricScalarAt (I := I) (M := M) g x ≤ 1 := by
    nlinarith
  exact lt_of_le_of_ne hle hscalarNe

theorem normalizedGradientRicciSoliton_one_lt_metricScalarAt_at_local_max_of_finrank_eq_two_of_not_constant
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) (x : M)
    (hmax : IsLocalMax f x) :
    1 < metricScalarAt (I := I) (M := M) g x := by
  have hgradx : gradFun (I := I) g f x = 0 := by
    exact gradientFun_eq_zero_of_isLocalMax (I := I) g hmax
      ((f.contMDiff x).mdifferentiableAt (by simp))
  have hscalarNe : metricScalarAt (I := I) (M := M) g x ≠ 1 := by
    intro hscalarx
    apply hnonconstant
    have hf :=
      normalizedGradientRicciSoliton_potential_eq_one_of_finrank_eq_two_of_scalar_eq_one_of_gradient_eq_zero
        (I := I) h hdim x hscalarx hgradx
    intro y z
    rw [hf y, hf z]
  have hfinrank : Module.finrank Real (TangentSpace I x) = 2 := by
    rw [show Module.finrank Real (TangentSpace I x) = Module.finrank Real E from rfl]
    exact hdim
  let _ : Nontrivial (TangentSpace I x) :=
    Module.nontrivial_of_finrank_pos (by rw [hfinrank]; norm_num)
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have hhess := hessFun_apply_self_nonpos_at_spatial_max
    (I := I) g hmax f.contMDiff v
  rw [normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two
    (I := I) h hdim x v v] at hhess
  have hinner : 0 < g.inner x v v := g.pos x v hv
  have hle : 1 ≤ metricScalarAt (I := I) (M := M) g x := by
    nlinarith
  exact lt_of_le_of_ne hle hscalarNe.symm

theorem normalizedGradientRicciSoliton_exists_potential_extrema_with_scalar_lt_one_and_one_lt_of_compact_of_finrank_eq_two_of_not_constant
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) :
    ∃ xmin xmax : M,
      IsMinOn f univ xmin ∧ IsMaxOn f univ xmax ∧
      metricScalarAt (I := I) (M := M) g xmin < 1 ∧
      1 < metricScalarAt (I := I) (M := M) g xmax := by
  obtain ⟨xmin, _, hmin⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_isMinOn
      univ_nonempty f.contMDiff.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_isMaxOn
      univ_nonempty f.contMDiff.continuous.continuousOn
  refine ⟨xmin, xmax, hmin, hmax, ?_, ?_⟩
  · exact
      normalizedGradientRicciSoliton_metricScalarAt_lt_one_at_local_min_of_finrank_eq_two_of_not_constant
        (I := I) h hdim hnonconstant xmin (hmin.isLocalMin (by simp))
  · exact
      normalizedGradientRicciSoliton_one_lt_metricScalarAt_at_local_max_of_finrank_eq_two_of_not_constant
        (I := I) h hdim hnonconstant xmax (hmax.isLocalMax (by simp))

private theorem normalizedGradientRicciSoliton_critical_scalar_eq_extreme_scalar
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z)
    {xmin xmax p : M}
    (hmin : IsMinOn f univ xmin) (hmax : IsMaxOn f univ xmax)
    (hpcrit : IsCriticalPointAt I f p) :
    metricScalarAt (I := I) (M := M) g p =
        metricScalarAt (I := I) (M := M) g xmin ∨
      metricScalarAt (I := I) (M := M) g p =
        metricScalarAt (I := I) (M := M) g xmax := by
  let R : M → Real := fun x => metricScalarAt (I := I) (M := M) g x
  have hgradp : gradFun (I := I) g f p = 0 :=
    gradFun_eq_zero_of_mfderiv_eq_zero (I := I) g f hpcrit
  have hgradMin : gradFun (I := I) g f xmin = 0 :=
    gradientFun_eq_zero_of_isLocalMin (I := I) g
      (hmin.isLocalMin (by simp)) ((f.contMDiff xmin).mdifferentiableAt (by simp))
  have hgradMax : gradFun (I := I) g f xmax = 0 :=
    gradientFun_eq_zero_of_isLocalMax (I := I) g
      (hmax.isLocalMax (by simp)) ((f.contMDiff xmax).mdifferentiableAt (by simp))
  have hRmin : R xmin < 1 :=
    normalizedGradientRicciSoliton_metricScalarAt_lt_one_at_local_min_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant xmin (hmin.isLocalMin (by simp))
  have hRmax : 1 < R xmax :=
    normalizedGradientRicciSoliton_one_lt_metricScalarAt_at_local_max_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant xmax (hmax.isLocalMax (by simp))
  have hRpne : R p ≠ 1 :=
    normalizedGradientRicciSoliton_metricScalarAt_ne_one_at_criticalPoint_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant p hpcrit
  have hEqMin : R p * Real.exp (-R p) = R xmin * Real.exp (-R xmin) :=
    normalizedGradientRicciSoliton_metricScalarAt_mul_exp_neg_eq_of_finrank_eq_two_of_gradient_eq_zero
      (I := I) h hdim p xmin hgradp hgradMin
  have hEqMax : R p * Real.exp (-R p) = R xmax * Real.exp (-R xmax) :=
    normalizedGradientRicciSoliton_metricScalarAt_mul_exp_neg_eq_of_finrank_eq_two_of_gradient_eq_zero
      (I := I) h hdim p xmax hgradp hgradMax
  rcases lt_or_gt_of_ne hRpne with hRp | hRp
  · left
    apply strictMonoOn_mul_exp_neg_Iic_one.injOn
    · exact le_of_lt hRp
    · exact le_of_lt hRmin
    · exact hEqMin
  · right
    apply strictAntiOn_mul_exp_neg_Ici_one.injOn
    · exact le_of_lt hRp
    · exact le_of_lt hRmax
    · exact hEqMax

theorem normalizedGradientRicciSoliton_isMinOn_or_isMaxOn_at_criticalPoint_of_compact_of_finrank_eq_two_of_not_constant
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z)
    (p : M) (hpcrit : IsCriticalPointAt I f p) :
    IsMinOn f univ p ∨ IsMaxOn f univ p := by
  obtain ⟨xmin, xmax, hmin, hmax, _, _⟩ :=
    normalizedGradientRicciSoliton_exists_potential_extrema_with_scalar_lt_one_and_one_lt_of_compact_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant
  have hscalar :=
    normalizedGradientRicciSoliton_critical_scalar_eq_extreme_scalar
      (I := I) h hdim hnonconstant hmin hmax hpcrit
  have hgradp : gradFun (I := I) g f p = 0 :=
    gradFun_eq_zero_of_mfderiv_eq_zero (I := I) g f hpcrit
  have hgradMin : gradFun (I := I) g f xmin = 0 :=
    gradientFun_eq_zero_of_isLocalMin (I := I) g
      (hmin.isLocalMin (by simp)) ((f.contMDiff xmin).mdifferentiableAt (by simp))
  have hgradMax : gradFun (I := I) g f xmax = 0 :=
    gradientFun_eq_zero_of_isLocalMax (I := I) g
      (hmax.isLocalMax (by simp)) ((f.contMDiff xmax).mdifferentiableAt (by simp))
  have hfp :=
    normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
      (I := I) h p hgradp
  rcases hscalar with hscalar | hscalar
  · left
    have hfmin :=
      normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
        (I := I) h xmin hgradMin
    have hfpmin : f p = f xmin := hfp.trans (hscalar.trans hfmin.symm)
    intro x hx
    rw [hfpmin]
    exact hmin hx
  · right
    have hfmax :=
      normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
        (I := I) h xmax hgradMax
    have hfpmax : f p = f xmax := hfp.trans (hscalar.trans hfmax.symm)
    intro x hx
    rw [hfpmax]
    exact hmax hx

private theorem exists_low_regular_level_components_equiv_minima
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z)
    {xmin xmax : M} (hmin : IsMinOn f univ xmin)
    (hmax : IsMaxOn f univ xmax) :
    ∃ a : Real, f xmin < a ∧ a < (f xmin + f xmax) / 2 ∧
      Nonempty (ConnectedComponents (f ⁻¹' {a}) ≃
        {p : M // IsMinOn f univ p}) := by
  let _ : NeZero (Module.finrank Real E) := ⟨by omega⟩
  let P : Set M := {p | IsMinOn f univ p}
  have hfinite :=
    normalizedGradientRicciSoliton_finite_criticalPoints_of_compact_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant
  have hPcritical : P ⊆ criticalPoints I f := by
    intro p hp
    exact mfderiv_eq_zero_at_spatial_min (I := I)
      (hp.isLocalMin (by simp)) ((f.contMDiff p).mdifferentiableAt (by simp))
  have hPfinite : P.Finite := hfinite.subset hPcritical
  let _ : Fintype P := hPfinite.fintype
  obtain ⟨V, hV, hVdisj⟩ := hfinite.t2_separation
  obtain ⟨c, hc⟩ :=
    normalizedGradientRicciSoliton_exists_scalar_eq_const_mul_exp_of_finrank_eq_two
      (I := I) h hdim
  have hc0 : 0 ≤ c := by
    have hR := normalizedGradientRicciSoliton_scalar_nonneg (I := I) h xmin
    rw [hc xmin] at hR
    rw [mul_comm] at hR
    exact nonneg_of_mul_nonneg_right hR (Real.exp_pos _)
  let q : Real → Real := fun s => s - c * Real.exp s
  have hlocal : ∀ p : P, ∃ T : Real, f xmin < T ∧
      StrictMonoOn q (Set.Iic T) ∧
      ∃ e : OpenPartialHomeomorph M Plane,
        (p : M) ∈ e.source ∧ e p = 0 ∧
        (∀ x ∈ e.source, ‖e x‖ ^ 2 = normGradSqFun (I := I) g f x) ∧
        e.source ⊆ V p ∧ ∀ x ∈ e.source, f x < T := by
    intro p
    have hpmin : IsMinOn f univ p := p.property
    have hfp : f p = f xmin :=
      le_antisymm (hpmin (by simp)) (hmin (by simp))
    have hscalarLt :=
      normalizedGradientRicciSoliton_metricScalarAt_lt_one_at_local_min_of_finrank_eq_two_of_not_constant
        (I := I) h hdim hnonconstant p (hpmin.isLocalMin (by simp))
    have hRlt := hscalarLt
    rw [hc p] at hRlt
    obtain ⟨T, hpT, hmono⟩ :=
      exists_gt_strictMonoOn_sub_const_mul_exp hc0 hRlt
    have hpcrit : IsCriticalPointAt I f p := hPcritical p.property
    have hcoef :
        (1 - metricScalarAt (I := I) (M := M) g p) / 2 ≠ 0 := by
      exact div_ne_zero (sub_ne_zero.mpr (ne_of_gt hscalarLt)) (by norm_num)
    obtain ⟨e0, hpe0, he0p, he0norm⟩ :=
      exists_openPartialHomeomorph_norm_sq_eq_normGradSqFun_of_hessFun_eq_smul_metric_of_finrank_eq_two
        (I := I) hdim g f p hpcrit hcoef
          (normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two
            (I := I) h hdim p)
    let W : Set M := V p ∩ f ⁻¹' Set.Iio T
    have hWopen : IsOpen W :=
      (hV p).2.inter (isOpen_Iio.preimage f.contMDiff.continuous)
    let e : OpenPartialHomeomorph M Plane := e0.restrOpen W hWopen
    have hpe : (p : M) ∈ e.source := by
      change (p : M) ∈ e0.source ∩ W
      refine ⟨hpe0, (hV p).1, ?_⟩
      exact hpT
    have hxminT : f xmin < T := by rw [← hfp]; exact hpT
    refine ⟨T, hxminT, hmono, e, hpe, ?_, ?_, ?_, ?_⟩
    · simpa only [e, OpenPartialHomeomorph.coe_restrOpen] using he0p
    · intro x hx
      apply he0norm x
      change x ∈ e0.source ∩ W at hx
      exact hx.1
    · intro x hx
      change x ∈ e0.source ∩ W at hx
      exact hx.2.1
    · intro x hx
      change x ∈ e0.source ∩ W at hx
      exact hx.2.2
  choose T hminT hmono e hpe hep hnorm hsourceV hfT using hlocal
  have hlocalBall : ∀ p : P, ∃ R : Real, 0 < R ∧
      Metric.ball (0 : Plane) R ⊆ (e p).target := by
    intro p
    have hzeroTarget : (0 : Plane) ∈ (e p).target := by
      rw [← hep p]
      exact (e p).map_source (hpe p)
    exact Metric.mem_nhds_iff.mp ((e p).open_target.mem_nhds hzeroTarget)
  choose R hRpos hball using hlocalBall
  have hminmax : f xmin < f xmax := by
    have hle : f xmin ≤ f xmax := hmin (by simp)
    apply lt_of_le_of_ne hle
    intro heq
    apply hnonconstant
    intro y z
    apply le_antisymm
    · calc
        f y ≤ f xmax := hmax (by simp)
        _ = f xmin := heq.symm
        _ ≤ f z := hmin (by simp)
    · calc
        f z ≤ f xmax := hmax (by simp)
        _ = f xmin := heq.symm
        _ ≤ f y := hmin (by simp)
  have hqgrad : ∀ x : M,
      q (f x) = normGradSqFun (I := I) g f x := by
    intro x
    dsimp only [q]
    rw [← hc x]
    linarith [h.2.2 x]
  have hgradMin : gradFun (I := I) g f xmin = 0 :=
    gradientFun_eq_zero_of_isLocalMin (I := I) g
      (hmin.isLocalMin (by simp)) ((f.contMDiff xmin).mdifferentiableAt (by simp))
  have hqzero : q (f xmin) = 0 := by
    rw [hqgrad xmin]
    simp only [normGradSqFun_def, hgradMin, map_zero]
  let O : Set M := ⋃ p : P, (e p).source
  have hOopen : IsOpen O := isOpen_iUnion fun p => (e p).open_source
  let K : Set M := Oᶜ
  have hKcompact : IsCompact K := hOopen.isClosed_compl.isCompact
  have hfKcompact : IsCompact (f '' K) :=
    hKcompact.image f.contMDiff.continuous
  have hminNotImage : f xmin ∉ f '' K := by
    rintro ⟨x, hxK, hfx⟩
    have hxmin : IsMinOn f univ x := by
      intro y hy
      rw [hfx]
      exact hmin hy
    let p : P := ⟨x, hxmin⟩
    have hxO : x ∈ O := Set.mem_iUnion.mpr ⟨p, hpe p⟩
    exact hxK hxO
  have havoid : (f '' K)ᶜ ∈ nhds (f xmin) :=
    hfKcompact.isClosed.isOpen_compl.mem_nhds hminNotImage
  have hbelowMid : {s : Real | s < (f xmin + f xmax) / 2} ∈ nhds (f xmin) :=
    isOpen_Iio.mem_nhds (by
      change f xmin < (f xmin + f xmax) / 2
      linarith [hminmax])
  have hbelowT : ∀ p : P, {s : Real | s < T p} ∈ nhds (f xmin) := by
    intro p
    exact isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (hminT p))
  have hbelowTAll : ∀ᶠ s in nhds (f xmin), ∀ p : P, s < T p := by
    have hall :=
      (eventually_all_finset (Finset.univ : Finset P)).2
        (fun p _ => hbelowT p)
    simpa only [Finset.mem_univ, forall_const] using hall
  have hqcontinuous : Continuous q :=
    continuous_id.sub (continuous_const.mul Real.continuous_exp)
  have hbelowRadius : ∀ p : P,
      {s : Real | q s < (R p) ^ 2} ∈ nhds (f xmin) := by
    intro p
    have hmem : Set.Iio ((R p) ^ 2) ∈ nhds (q (f xmin)) := by
      apply isOpen_Iio.mem_nhds
      change q (f xmin) < (R p) ^ 2
      rw [hqzero]
      exact sq_pos_of_pos (hRpos p)
    change q ⁻¹' Set.Iio ((R p) ^ 2) ∈ nhds (f xmin)
    exact hqcontinuous.continuousAt hmem
  have hbelowRadiusAll :
      ∀ᶠ s in nhds (f xmin), ∀ p : P, q s < (R p) ^ 2 := by
    have hall :=
      (eventually_all_finset (Finset.univ : Finset P)).2
        (fun p _ => hbelowRadius p)
    simpa only [Finset.mem_univ, forall_const] using hall
  have hgood : {s : Real |
      s < (f xmin + f xmax) / 2 ∧ (∀ p : P, s < T p) ∧
        (∀ p : P, q s < (R p) ^ 2) ∧ s ∉ f '' K} ∈ nhds (f xmin) := by
    filter_upwards [hbelowMid, hbelowTAll, hbelowRadiusAll, havoid] with s hsmid hsT hsR hsK
    exact ⟨hsmid, hsT, hsR, hsK⟩
  obtain ⟨l, u, hminIoo, hIoo⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hgood
  let a : Real := (f xmin + u) / 2
  have haIoo : a ∈ Set.Ioo l u := by
    dsimp only [a]
    constructor <;> linarith [hminIoo.1, hminIoo.2]
  have haGood := hIoo haIoo
  have hmina : f xmin < a := by
    dsimp only [a]
    linarith [hminIoo.2]
  have hqapos : 0 < q a := by
    have hstrict := hmono (⟨xmin, hmin⟩ : P)
      (le_of_lt (hminT ⟨xmin, hmin⟩))
      (le_of_lt (haGood.2.1 ⟨xmin, hmin⟩)) hmina
    rwa [hqzero] at hstrict
  have hlevelCover : f ⁻¹' {a} ⊆ O := by
    intro x hx
    by_contra hxO
    apply haGood.2.2.2
    exact ⟨x, hxO, by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hx⟩
  let r : Real := Real.sqrt (q a)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = q a := by
    exact Real.sq_sqrt (le_of_lt hqapos)
  have hrR : ∀ p : P, r < R p := by
    intro p
    have hrnonneg : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [haGood.2.2.1 p, hRpos p]
  let L : Set M := f ⁻¹' {a}
  let U : P → Set L := fun p => {x | (x : M) ∈ (e p).source}
  have hUopen : ∀ p : P, IsOpen (U p) := by
    intro p
    exact (e p).open_source.preimage continuous_subtype_val
  have hUdisj : Pairwise fun p z : P => Disjoint (U p) (U z) := by
    intro p z hpz
    rw [Set.disjoint_left]
    intro x hxp hxz
    have hpzM : (p : M) ≠ (z : M) := fun hpz' => hpz (Subtype.ext hpz')
    exact Set.disjoint_left.mp
      (hVdisj (hPcritical p.property) (hPcritical z.property) hpzM)
      (hsourceV p hxp) (hsourceV z hxz)
  have hUcover : ⋃ p : P, U p = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hxO : (x : M) ∈ O := hlevelCover x.property
    obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hxO
    exact Set.mem_iUnion.mpr ⟨p, hxp⟩
  have hUconn : ∀ p : P, IsConnected (U p) := by
    intro p
    apply isConnected_of_image_subtype_val
    have himage : Subtype.val '' U p =
        (e p).source ∩ (e p) ⁻¹' Metric.sphere (0 : Plane) r := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hlevel : f (y : M) = a := by
          simpa only [L, Set.mem_preimage, Set.mem_singleton_iff] using y.property
        have hnormsq : ‖e p y‖ ^ 2 = q a := by
          calc
            ‖e p y‖ ^ 2 = normGradSqFun (I := I) g f y := hnorm p y hy
            _ = q (f y) := (hqgrad y).symm
            _ = q a := by rw [hlevel]
        have hnormeq : ‖e p y‖ = r := by
          nlinarith [norm_nonneg (e p y), hr0]
        exact ⟨hy, by
          change dist (e p y) 0 = r
          simpa only [dist_zero_right] using hnormeq⟩
      · rintro ⟨hxsource, hxsphere⟩
        have hnormeq : ‖e p x‖ = r := by
          change dist (e p x) 0 = r at hxsphere
          simpa only [dist_zero_right] using hxsphere
        have hqeq : q (f x) = q a := by
          calc
            q (f x) = normGradSqFun (I := I) g f x := hqgrad x
            _ = ‖e p x‖ ^ 2 := (hnorm p x hxsource).symm
            _ = r ^ 2 := by rw [hnormeq]
            _ = q a := hrsq
        have hfx : f x = a := by
          apply (hmono p).injOn
          · exact le_of_lt (hfT p x hxsource)
          · exact le_of_lt (haGood.2.1 p)
          · exact hqeq
        let y : L := ⟨x, by
          change f x ∈ ({a} : Set Real)
          simpa only [Set.mem_singleton_iff] using hfx⟩
        exact ⟨y, hxsource, rfl⟩
    rw [himage]
    exact isConnected_source_inter_preimage_sphere
      (e p) hr0 (hrR p) (hball p)
  let componentEquiv : ConnectedComponents L ≃ P :=
    connectedComponentsEquivOfPairwiseDisjointOpenConnectedCover
      U hUopen hUdisj hUcover hUconn
  refine ⟨a, hmina, haGood.1, ?_⟩
  change Nonempty (ConnectedComponents L ≃ P)
  exact ⟨componentEquiv⟩

private theorem exists_high_regular_level_components_equiv_maxima
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z)
    {xmin xmax : M} (hmin : IsMinOn f univ xmin)
    (hmax : IsMaxOn f univ xmax) :
    ∃ b : Real, (f xmin + f xmax) / 2 < b ∧ b < f xmax ∧
      Nonempty (ConnectedComponents (f ⁻¹' {b}) ≃
        {p : M // IsMaxOn f univ p}) := by
  let _ : NeZero (Module.finrank Real E) := ⟨by omega⟩
  let P : Set M := {p | IsMaxOn f univ p}
  have hfinite :=
    normalizedGradientRicciSoliton_finite_criticalPoints_of_compact_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant
  have hPcritical : P ⊆ criticalPoints I f := by
    intro p hp
    have hneg := mfderiv_eq_zero_at_spatial_min (I := I)
      ((hp.isLocalMax (by simp)).neg)
      ((f.contMDiff.neg p).mdifferentiableAt (by simp))
    have hnegfun : (fun x : M => -f x) = -(f : M → Real) := rfl
    rw [hnegfun, _root_.mfderiv_neg] at hneg
    exact neg_eq_zero.mp hneg
  have hPfinite : P.Finite := hfinite.subset hPcritical
  let _ : Fintype P := hPfinite.fintype
  obtain ⟨V, hV, hVdisj⟩ := hfinite.t2_separation
  obtain ⟨c, hc⟩ :=
    normalizedGradientRicciSoliton_exists_scalar_eq_const_mul_exp_of_finrank_eq_two
      (I := I) h hdim
  have hc0 : 0 ≤ c := by
    have hR := normalizedGradientRicciSoliton_scalar_nonneg (I := I) h xmin
    rw [hc xmin, mul_comm] at hR
    exact nonneg_of_mul_nonneg_right hR (Real.exp_pos _)
  let q : Real → Real := fun s => s - c * Real.exp s
  have hlocal : ∀ p : P, ∃ T : Real, T < f xmax ∧
      StrictAntiOn q (Set.Ici T) ∧
      ∃ e : OpenPartialHomeomorph M Plane,
        (p : M) ∈ e.source ∧ e p = 0 ∧
        (∀ x ∈ e.source, ‖e x‖ ^ 2 = normGradSqFun (I := I) g f x) ∧
        e.source ⊆ V p ∧ ∀ x ∈ e.source, T < f x := by
    intro p
    have hpmax : IsMaxOn f univ p := p.property
    have hfp : f p = f xmax :=
      le_antisymm (hmax (by simp)) (hpmax (by simp))
    have hscalarGt :=
      normalizedGradientRicciSoliton_one_lt_metricScalarAt_at_local_max_of_finrank_eq_two_of_not_constant
        (I := I) h hdim hnonconstant p (hpmax.isLocalMax (by simp))
    have hRGt := hscalarGt
    rw [hc p] at hRGt
    obtain ⟨T, hTp, hanti⟩ :=
      exists_lt_strictAntiOn_sub_const_mul_exp hc0 hRGt
    have hpcrit : IsCriticalPointAt I f p := hPcritical p.property
    have hcoef :
        (1 - metricScalarAt (I := I) (M := M) g p) / 2 ≠ 0 := by
      exact div_ne_zero (sub_ne_zero.mpr (ne_of_lt hscalarGt)) (by norm_num)
    obtain ⟨e0, hpe0, he0p, he0norm⟩ :=
      exists_openPartialHomeomorph_norm_sq_eq_normGradSqFun_of_hessFun_eq_smul_metric_of_finrank_eq_two
        (I := I) hdim g f p hpcrit hcoef
          (normalizedGradientRicciSoliton_hessFun_of_finrank_eq_two
            (I := I) h hdim p)
    let W : Set M := V p ∩ f ⁻¹' Set.Ioi T
    have hWopen : IsOpen W :=
      (hV p).2.inter (isOpen_Ioi.preimage f.contMDiff.continuous)
    let e : OpenPartialHomeomorph M Plane := e0.restrOpen W hWopen
    have hpe : (p : M) ∈ e.source := by
      change (p : M) ∈ e0.source ∩ W
      exact ⟨hpe0, (hV p).1, hTp⟩
    have hTmax : T < f xmax := by rw [← hfp]; exact hTp
    refine ⟨T, hTmax, hanti, e, hpe, ?_, ?_, ?_, ?_⟩
    · simpa only [e, OpenPartialHomeomorph.coe_restrOpen] using he0p
    · intro x hx
      apply he0norm x
      change x ∈ e0.source ∩ W at hx
      exact hx.1
    · intro x hx
      change x ∈ e0.source ∩ W at hx
      exact hx.2.1
    · intro x hx
      change x ∈ e0.source ∩ W at hx
      exact hx.2.2
  choose T hTmax hanti e hpe hep hnorm hsourceV hTf using hlocal
  have hlocalBall : ∀ p : P, ∃ R : Real, 0 < R ∧
      Metric.ball (0 : Plane) R ⊆ (e p).target := by
    intro p
    have hzeroTarget : (0 : Plane) ∈ (e p).target := by
      rw [← hep p]
      exact (e p).map_source (hpe p)
    exact Metric.mem_nhds_iff.mp ((e p).open_target.mem_nhds hzeroTarget)
  choose R hRpos hball using hlocalBall
  have hminmax : f xmin < f xmax := by
    have hle : f xmin ≤ f xmax := hmin (by simp)
    apply lt_of_le_of_ne hle
    intro heq
    apply hnonconstant
    intro y z
    apply le_antisymm
    · calc
        f y ≤ f xmax := hmax (by simp)
        _ = f xmin := heq.symm
        _ ≤ f z := hmin (by simp)
    · calc
        f z ≤ f xmax := hmax (by simp)
        _ = f xmin := heq.symm
        _ ≤ f y := hmin (by simp)
  have hqgrad : ∀ x : M,
      q (f x) = normGradSqFun (I := I) g f x := by
    intro x
    dsimp only [q]
    rw [← hc x]
    linarith [h.2.2 x]
  have hgradMax : gradFun (I := I) g f xmax = 0 :=
    gradientFun_eq_zero_of_isLocalMax (I := I) g
      (hmax.isLocalMax (by simp)) ((f.contMDiff xmax).mdifferentiableAt (by simp))
  have hqzero : q (f xmax) = 0 := by
    rw [hqgrad xmax]
    simp only [normGradSqFun_def, hgradMax, map_zero]
  let O : Set M := ⋃ p : P, (e p).source
  have hOopen : IsOpen O := isOpen_iUnion fun p => (e p).open_source
  let K : Set M := Oᶜ
  have hKcompact : IsCompact K := hOopen.isClosed_compl.isCompact
  have hfKcompact : IsCompact (f '' K) :=
    hKcompact.image f.contMDiff.continuous
  have hmaxNotImage : f xmax ∉ f '' K := by
    rintro ⟨x, hxK, hfx⟩
    have hxmax : IsMaxOn f univ x := by
      intro y hy
      rw [hfx]
      exact hmax hy
    let p : P := ⟨x, hxmax⟩
    have hxO : x ∈ O := Set.mem_iUnion.mpr ⟨p, hpe p⟩
    exact hxK hxO
  have havoid : (f '' K)ᶜ ∈ nhds (f xmax) :=
    hfKcompact.isClosed.isOpen_compl.mem_nhds hmaxNotImage
  have haboveMid : {s : Real | (f xmin + f xmax) / 2 < s} ∈ nhds (f xmax) :=
    isOpen_Ioi.mem_nhds (by
      change (f xmin + f xmax) / 2 < f xmax
      linarith [hminmax])
  have haboveT : ∀ p : P, {s : Real | T p < s} ∈ nhds (f xmax) := by
    intro p
    exact isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (hTmax p))
  have haboveTAll : ∀ᶠ s in nhds (f xmax), ∀ p : P, T p < s := by
    have hall :=
      (eventually_all_finset (Finset.univ : Finset P)).2
        (fun p _ => haboveT p)
    simpa only [Finset.mem_univ, forall_const] using hall
  have hqcontinuous : Continuous q :=
    continuous_id.sub (continuous_const.mul Real.continuous_exp)
  have hbelowRadius : ∀ p : P,
      {s : Real | q s < (R p) ^ 2} ∈ nhds (f xmax) := by
    intro p
    have hmem : Set.Iio ((R p) ^ 2) ∈ nhds (q (f xmax)) := by
      apply isOpen_Iio.mem_nhds
      change q (f xmax) < (R p) ^ 2
      rw [hqzero]
      exact sq_pos_of_pos (hRpos p)
    change q ⁻¹' Set.Iio ((R p) ^ 2) ∈ nhds (f xmax)
    exact hqcontinuous.continuousAt hmem
  have hbelowRadiusAll :
      ∀ᶠ s in nhds (f xmax), ∀ p : P, q s < (R p) ^ 2 := by
    have hall :=
      (eventually_all_finset (Finset.univ : Finset P)).2
        (fun p _ => hbelowRadius p)
    simpa only [Finset.mem_univ, forall_const] using hall
  have hgood : {s : Real |
      (f xmin + f xmax) / 2 < s ∧ (∀ p : P, T p < s) ∧
        (∀ p : P, q s < (R p) ^ 2) ∧ s ∉ f '' K} ∈ nhds (f xmax) := by
    filter_upwards [haboveMid, haboveTAll, hbelowRadiusAll, havoid] with s hsmid hsT hsR hsK
    exact ⟨hsmid, hsT, hsR, hsK⟩
  obtain ⟨l, u, hmaxIoo, hIoo⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hgood
  let b : Real := (l + f xmax) / 2
  have hbIoo : b ∈ Set.Ioo l u := by
    dsimp only [b]
    constructor <;> linarith [hmaxIoo.1, hmaxIoo.2]
  have hbGood := hIoo hbIoo
  have hbmax : b < f xmax := by
    dsimp only [b]
    linarith [hmaxIoo.1]
  have hqbpos : 0 < q b := by
    have hstrict := hanti (⟨xmax, hmax⟩ : P)
      (le_of_lt (hbGood.2.1 ⟨xmax, hmax⟩))
      (le_of_lt (hTmax ⟨xmax, hmax⟩)) hbmax
    rwa [hqzero] at hstrict
  have hlevelCover : f ⁻¹' {b} ⊆ O := by
    intro x hx
    by_contra hxO
    apply hbGood.2.2.2
    exact ⟨x, hxO, by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hx⟩
  let r : Real := Real.sqrt (q b)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = q b := by
    exact Real.sq_sqrt (le_of_lt hqbpos)
  have hrR : ∀ p : P, r < R p := by
    intro p
    have hrnonneg : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith [hbGood.2.2.1 p, hRpos p]
  let L : Set M := f ⁻¹' {b}
  let U : P → Set L := fun p => {x | (x : M) ∈ (e p).source}
  have hUopen : ∀ p : P, IsOpen (U p) := by
    intro p
    exact (e p).open_source.preimage continuous_subtype_val
  have hUdisj : Pairwise fun p z : P => Disjoint (U p) (U z) := by
    intro p z hpz
    rw [Set.disjoint_left]
    intro x hxp hxz
    have hpzM : (p : M) ≠ (z : M) := fun hpz' => hpz (Subtype.ext hpz')
    exact Set.disjoint_left.mp
      (hVdisj (hPcritical p.property) (hPcritical z.property) hpzM)
      (hsourceV p hxp) (hsourceV z hxz)
  have hUcover : ⋃ p : P, U p = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hxO : (x : M) ∈ O := hlevelCover x.property
    obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hxO
    exact Set.mem_iUnion.mpr ⟨p, hxp⟩
  have hUconn : ∀ p : P, IsConnected (U p) := by
    intro p
    apply isConnected_of_image_subtype_val
    have himage : Subtype.val '' U p =
        (e p).source ∩ (e p) ⁻¹' Metric.sphere (0 : Plane) r := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hlevel : f (y : M) = b := by
          simpa only [L, Set.mem_preimage, Set.mem_singleton_iff] using y.property
        have hnormsq : ‖e p y‖ ^ 2 = q b := by
          calc
            ‖e p y‖ ^ 2 = normGradSqFun (I := I) g f y := hnorm p y hy
            _ = q (f y) := (hqgrad y).symm
            _ = q b := by rw [hlevel]
        have hnormeq : ‖e p y‖ = r := by
          nlinarith [norm_nonneg (e p y), hr0]
        exact ⟨hy, by
          change dist (e p y) 0 = r
          simpa only [dist_zero_right] using hnormeq⟩
      · rintro ⟨hxsource, hxsphere⟩
        have hnormeq : ‖e p x‖ = r := by
          change dist (e p x) 0 = r at hxsphere
          simpa only [dist_zero_right] using hxsphere
        have hqeq : q (f x) = q b := by
          calc
            q (f x) = normGradSqFun (I := I) g f x := hqgrad x
            _ = ‖e p x‖ ^ 2 := (hnorm p x hxsource).symm
            _ = r ^ 2 := by rw [hnormeq]
            _ = q b := hrsq
        have hfx : f x = b := by
          apply (hanti p).injOn
          · exact le_of_lt (hTf p x hxsource)
          · exact le_of_lt (hbGood.2.1 p)
          · exact hqeq
        let y : L := ⟨x, by
          change f x ∈ ({b} : Set Real)
          simpa only [Set.mem_singleton_iff] using hfx⟩
        exact ⟨y, hxsource, rfl⟩
    rw [himage]
    exact isConnected_source_inter_preimage_sphere
      (e p) hr0 (hrR p) (hball p)
  let componentEquiv : ConnectedComponents L ≃ P :=
    connectedComponentsEquivOfPairwiseDisjointOpenConnectedCover
      U hUopen hUdisj hUcover hUconn
  refine ⟨b, hbGood.1, hbmax, ?_⟩
  change Nonempty (ConnectedComponents L ≃ P)
  exact ⟨componentEquiv⟩

private theorem normalizedGradientRicciSoliton_nonempty_equiv_minima_maxima_of_compact_of_finrank_eq_two_of_not_constant
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2)
    (hnonconstant : ¬ ∀ y z : M, f y = f z) :
    Nonempty ({p : M // IsMinOn f univ p} ≃
      {p : M // IsMaxOn f univ p}) := by
  obtain ⟨xmin, _, hmin⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_isMinOn
      univ_nonempty f.contMDiff.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ :=
    (isCompact_univ : IsCompact (univ : Set M)).exists_isMaxOn
      univ_nonempty f.contMDiff.continuous.continuousOn
  obtain ⟨a, hmina, hamid, ⟨emin⟩⟩ :=
    exists_low_regular_level_components_equiv_minima
      (I := I) h hdim hnonconstant hmin hmax
  obtain ⟨b, hmidb, hbmax, ⟨emax⟩⟩ :=
    exists_high_regular_level_components_equiv_maxima
      (I := I) h hdim hnonconstant hmin hmax
  have hab : a < b := lt_trans hamid hmidb
  have hcompact : IsCompact (f ⁻¹' Set.Icc a b) :=
    (isClosed_Icc.preimage f.contMDiff.continuous).isCompact
  have hregular : ∀ x ∈ f ⁻¹' Set.Icc a b,
      ¬ IsCriticalPointAt I f x := by
    intro x hx hxcrit
    have hextreme :=
      normalizedGradientRicciSoliton_isMinOn_or_isMaxOn_at_criticalPoint_of_compact_of_finrank_eq_two_of_not_constant
        (I := I) h hdim hnonconstant x hxcrit
    rcases hextreme with hxmin | hxmax
    · have hfx : f x = f xmin :=
        le_antisymm (hxmin (by simp)) (hmin (by simp))
      exact (not_lt_of_ge hx.1) (by simpa only [hfx] using hmina)
    · have hfx : f x = f xmax :=
        le_antisymm (hmax (by simp)) (hxmax (by simp))
      exact (not_lt_of_ge hx.2) (by simpa only [hfx] using hbmax)
  obtain ⟨v, _, hv, hsupp, hdfOn, hrate, _, _, _, _, _⟩ :=
    no_critical_value_transport (I := I) f f.contMDiff
      (le_of_lt hab) hcompact hregular
  let levelHome : (f ⁻¹' {a}) ≃ₜ (f ⁻¹' {b}) :=
    levelSetTransportHomeomorph I f f.contMDiff (le_of_lt hab)
      v hv hsupp hdfOn hrate
  have hfiber : ∀ y : f ⁻¹' {b},
      IsConnected (levelHome ⁻¹' {y}) := by
    intro y
    have heq : levelHome ⁻¹' {y} = {levelHome.symm y} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
      exact levelHome.toEquiv.eq_symm_apply.symm
    rw [heq]
    exact isConnected_singleton
  let componentHome : ConnectedComponents (f ⁻¹' {a}) ≃ₜ
      ConnectedComponents (f ⁻¹' {b}) :=
    levelHome.isQuotientMap.isCoinducing.connectedComponentsHomeomorph hfiber
  exact ⟨emin.symm.trans (componentHome.toEquiv.trans emax)⟩

theorem normalizedGradientRicciSoliton_potential_constant_of_compact_of_finrank_eq_two
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) :
    ∀ y z : M, f y = f z := by
  by_contra hnonconstant
  obtain ⟨xmin, xmax, hmin, hmax, hRmin, hRmax⟩ :=
    normalizedGradientRicciSoliton_exists_potential_extrema_with_scalar_lt_one_and_one_lt_of_compact_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant
  have hfinite :=
    normalizedGradientRicciSoliton_finite_criticalPoints_of_compact_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant
  let C := hfinite.toFinset
  let R : M → Real := fun x => metricScalarAt (I := I) (M := M) g x
  let P : ↥C → Prop := fun p => IsMinOn f univ (p : M)
  let Q : ↥C → Prop := fun p => IsMaxOn f univ (p : M)
  have hminCritical : ∀ p : M, IsMinOn f univ p → IsCriticalPointAt I f p := by
    intro p hp
    exact mfderiv_eq_zero_at_spatial_min (I := I)
      (hp.isLocalMin (by simp)) ((f.contMDiff p).mdifferentiableAt (by simp))
  have hmaxCritical : ∀ p : M, IsMaxOn f univ p → IsCriticalPointAt I f p := by
    intro p hp
    have hneg := mfderiv_eq_zero_at_spatial_min (I := I)
      ((hp.isLocalMax (by simp)).neg)
      ((f.contMDiff.neg p).mdifferentiableAt (by simp))
    have hnegfun : (fun x : M => -f x) = -(f : M → Real) := rfl
    rw [hnegfun, _root_.mfderiv_neg] at hneg
    exact neg_eq_zero.mp hneg
  obtain ⟨eminmax⟩ :=
    normalizedGradientRicciSoliton_nonempty_equiv_minima_maxima_of_compact_of_finrank_eq_two_of_not_constant
      (I := I) h hdim hnonconstant
  let emin : {p : ↥C // P p} ≃ {p : M // IsMinOn f univ p} :=
    { toFun := fun p => ⟨(p : M), p.property⟩
      invFun := fun p =>
        ⟨⟨p, hfinite.mem_toFinset.mpr (hminCritical p p.property)⟩, p.property⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  let emax : {p : ↥C // Q p} ≃ {p : M // IsMaxOn f univ p} :=
    { toFun := fun p => ⟨(p : M), p.property⟩
      invFun := fun p =>
        ⟨⟨p, hfinite.mem_toFinset.mpr (hmaxCritical p p.property)⟩, p.property⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  let e : {p : ↥C // P p} ≃ {p : ↥C // Q p} :=
    emin.trans (eminmax.trans emax.symm)
  have hcover : ∀ p : ↥C, P p ∨ Q p := by
    intro p
    exact
      normalizedGradientRicciSoliton_isMinOn_or_isMaxOn_at_criticalPoint_of_compact_of_finrank_eq_two_of_not_constant
        (I := I) h hdim hnonconstant p
          (hfinite.mem_toFinset.mp p.property)
  have hdisj : ∀ p : ↥C, ¬(P p ∧ Q p) := by
    intro p hp
    apply hnonconstant
    intro y z
    have hy : f y = f p := le_antisymm (hp.2 (by simp)) (hp.1 (by simp))
    have hz : f z = f p := le_antisymm (hp.2 (by simp)) (hp.1 (by simp))
    exact hy.trans hz.symm
  have hPnonempty : Nonempty {p : ↥C // P p} := by
    refine ⟨⟨⟨xmin, hfinite.mem_toFinset.mpr (hminCritical xmin hmin)⟩, hmin⟩⟩
  have hgradMin : gradFun (I := I) g f xmin = 0 :=
    gradientFun_eq_zero_of_isLocalMin (I := I) g
      (hmin.isLocalMin (by simp)) ((f.contMDiff xmin).mdifferentiableAt (by simp))
  have hgradMax : gradFun (I := I) g f xmax = 0 :=
    gradientFun_eq_zero_of_isLocalMax (I := I) g
      (hmax.isLocalMax (by simp)) ((f.contMDiff xmax).mdifferentiableAt (by simp))
  have hfmin : f xmin = R xmin :=
    normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
      (I := I) h xmin hgradMin
  have hfmax : f xmax = R xmax :=
    normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
      (I := I) h xmax hgradMax
  let F : ↥C → Real := fun p => 4 * Real.pi / (1 - R p)
  let A : Real := 4 * Real.pi / (1 - R xmin)
  let B : Real := 4 * Real.pi / (1 - R xmax)
  have hPA : ∀ p : ↥C, P p → F p = A := by
    intro p hp
    have hgradp : gradFun (I := I) g f p = 0 :=
      gradientFun_eq_zero_of_isLocalMin (I := I) g
        (hp.isLocalMin (by simp)) ((f.contMDiff p).mdifferentiableAt (by simp))
    have hfp : f p = R p :=
      normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
        (I := I) h p hgradp
    have hscalar : R p = R xmin := by
      calc
        R p = f p := hfp.symm
        _ = f xmin := le_antisymm (hp (by simp)) (hmin (by simp))
        _ = R xmin := hfmin
    simp only [F, A, hscalar]
  have hQB : ∀ p : ↥C, Q p → F p = B := by
    intro p hp
    have hgradp : gradFun (I := I) g f p = 0 :=
      gradientFun_eq_zero_of_isLocalMax (I := I) g
        (hp.isLocalMax (by simp)) ((f.contMDiff p).mdifferentiableAt (by simp))
    have hfp : f p = R p :=
      normalizedGradientRicciSoliton_potential_eq_metricScalarAt_of_gradient_eq_zero
        (I := I) h p hgradp
    have hscalar : R p = R xmax := by
      calc
        R p = f p := hfp.symm
        _ = f xmax := le_antisymm (hmax (by simp)) (hp (by simp))
        _ = R xmax := hfmax
    simp only [F, B, hscalar]
  have hsum : ∑ p : ↥C, F p = 0 := by
    simpa only [C, F, R] using
      sum_regularized_gradient_flux_at_criticalPoints_eq_zero
        (I := I) h hdim hnonconstant hfinite
  have hpair : A + B = 0 :=
    sum_eq_zero_partitioned_by_equicardinal_predicates
      P Q e hcover hdisj hPnonempty F A B hPA hQB hsum
  have hRminNe : 1 - R xmin ≠ 0 := sub_ne_zero.mpr (ne_of_gt hRmin)
  have hRmaxNe : 1 - R xmax ≠ 0 := sub_ne_zero.mpr (ne_of_lt hRmax)
  have hRsum : R xmin + R xmax = 2 := by
    dsimp only [A, B] at hpair
    field_simp [hRminNe, hRmaxNe, Real.pi_ne_zero] at hpair
    simp only [mul_zero] at hpair
    rcases mul_eq_zero.mp hpair with hpi | hlinear
    · exact False.elim ((mul_ne_zero (by norm_num) Real.pi_ne_zero) hpi)
    · linarith
  have hHamilton : R xmin * Real.exp (-R xmin) =
      R xmax * Real.exp (-R xmax) :=
    normalizedGradientRicciSoliton_metricScalarAt_mul_exp_neg_eq_of_finrank_eq_two_of_gradient_eq_zero
      (I := I) h hdim xmin xmax hgradMin hgradMax
  have hzero :
      (2 - R xmin) * Real.exp (R xmin - 2) -
        R xmin * Real.exp (-R xmin) = 0 := by
    have hRmaxEq : R xmax = 2 - R xmin := by linarith
    have hexpEq : R xmin - 2 = -R xmax := by linarith
    rw [← hRmaxEq, hexpEq]
    linarith
  have hstrict :=
    strictAntiOn_two_sub_mul_exp_sub_two_sub_mul_exp_neg_Iic_one
      (le_of_lt hRmin) (by simp) hRmin
  have hone :
      (2 - (1 : Real)) * Real.exp ((1 : Real) - 2) -
        (1 : Real) * Real.exp (-(1 : Real)) = 0 := by norm_num
  change
    (2 - (1 : Real)) * Real.exp ((1 : Real) - 2) -
        (1 : Real) * Real.exp (-(1 : Real)) <
      (2 - R xmin) * Real.exp (R xmin - 2) -
        R xmin * Real.exp (-R xmin) at hstrict
  rw [hone, hzero] at hstrict
  exact lt_irrefl 0 hstrict

theorem normalizedGradientRicciSoliton_scalar_eq_one_of_compact_of_finrank_eq_two
    [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; Real⟯}
    (h : normalizedGradientRicciSoliton (I := I) g f)
    (hdim : Module.finrank Real E = 2) :
    ∀ x : M, metricScalarAt (I := I) (M := M) g x = 1 := by
  have hconstant :=
    normalizedGradientRicciSoliton_potential_constant_of_compact_of_finrank_eq_two
      (I := I) (E := E) h hdim
  let c : Real := f (Classical.arbitrary M)
  have hf : f = ContMDiffMap.const (I := I) (I' := 𝓘(Real, Real))
      (M := M) c := by
    apply ContMDiffMap.ext
    intro x
    exact hconstant x (Classical.arbitrary M)
  have hlap : ∀ x : M, ΔG (I := I) g f x = 0 := by
    intro x
    rw [hf]
    exact Δ_g_const (I := I) g c x
  intro x
  have htrace := gradientRicciSoliton_trace (I := I) h.2.1 x
  rw [hlap x, hdim] at htrace
  norm_num at htrace ⊢
  linarith

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RicciSoliton/SurfaceMorse.lean ======
