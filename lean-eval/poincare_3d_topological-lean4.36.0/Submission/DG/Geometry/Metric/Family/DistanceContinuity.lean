-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/FunctionalAnalysis/SeminormBounds.lean, DifferentialGeometry/Geometry/Metric/Convergence/Metric/DistanceUpper.lean, DifferentialGeometry/Geometry/Metric/Convergence/Metric/Parameter.lean, DifferentialGeometry/Geometry/Metric/Family/DistanceContinuity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Compactness.Compact
import Submission.DG.Geometry.Comparison.DistanceHessianLocal
import Mathlib.Topology.Order.Compact
import Submission.DG.Geometry.Metric.Convergence.Metric.TensorError
import Submission.DG.Analysis.Calculus.MapConvergence.Parameter
import Submission.DG.Geometry.Metric.Convergence.CovariantDerivative.Norm.ChartConvergence
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Submission.DG.Geometry.Metric.Family.JointSmoothness
import Submission.DG.Geometry.Metric.BilinearPerturbation
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Geometry.Metric.SmoothMapLipschitz
import Submission.DG.Geometry.Metric.Family.Basic
import Submission.DG.Geometry.Metric.Distance.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/FunctionalAnalysis/SeminormBounds.lean ======
section


noncomputable section

open Filter Set
open scoped Topology

namespace SeminormFamily

variable {𝕜 P E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace P]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

theorem exists_eventually_le_mul_norm
    (q : P → Seminorm 𝕜 E) {p₀ : P}
    (hq : ContinuousAt (fun p : P × E => q p.1 p.2) (p₀, 0)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in 𝓝 p₀, ∀ v, q p v ≤ C * ‖v‖ := by
  have hsmall : ∀ᶠ p : P × E in 𝓝 (p₀, 0), q p.1 p.2 < 1 :=
    hq.eventually_lt_const (by simp)
  rw [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hsmall
  obtain ⟨U, hU, V, hV, hUV⟩ := hsmall
  obtain ⟨ε, hεpos, hε⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.mem_iff.mp hV
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hratio : 0 < ‖c‖ / ε := div_pos (zero_lt_one.trans hc) hεpos
  refine ⟨max 1 (‖c‖ / ε), le_max_left _ _, ?_⟩
  filter_upwards [hU] with p hp
  intro v
  have hqp : Continuous (q p) := by
    apply Seminorm.continuous (r := 1)
    filter_upwards [hV] with w hw
    exact (q p).mem_ball_zero.mpr (hUV (show (p, w) ∈ U ×ˢ V from ⟨hp, hw⟩))
  by_cases hvnorm : ‖v‖ = 0
  · rw [hvnorm, mul_zero, (q p).map_eq_zero_of_norm_eq_zero hqp hvnorm]
  have hvnorm' : (normSeminorm 𝕜 E) v ≠ 0 := hvnorm
  have hbound : q p v ≤ (‖c‖ / ε) * ‖v‖ := by
    apply (normSeminorm 𝕜 E).bound_of_shell (q p) hεpos hc (fun w hlower hupper => ?_) hvnorm'
    have hsmallw : q p w < 1 := hUV (show (p, w) ∈ U ×ˢ V from
      ⟨hp, hε (show ‖w‖ < ε from hupper)⟩)
    apply hsmallw.le.trans
    rwa [← div_le_iff₀' hratio, one_div_div]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))

theorem exists_le_mul_norm_of_compact [CompactSpace P]
    (q : P → Seminorm 𝕜 E) (hq : Continuous (fun p : P × E => q p.1 p.2)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p v, q p v ≤ C * ‖v‖ := by
  have hsmall : ∀ᶠ v : E in 𝓝 0, ∀ p : P, q p v < 1 := by
    have h := (isCompact_univ : IsCompact (univ : Set P)).eventually_forall_of_forall_eventually
      (x₀ := (0 : E)) (P := fun v p => q p v < 1) (fun p _ => ?_)
    · exact h.mono fun v hv p => hv p (mem_univ p)
    · have hc := (hq.comp continuous_swap).continuousAt (x := (0, p))
      exact hc.eventually_lt_const (by simp)
  obtain ⟨ε, hεpos, hε⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.mem_iff.mp hsmall
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hratio : 0 < ‖c‖ / ε := div_pos (zero_lt_one.trans hc) hεpos
  refine ⟨max 1 (‖c‖ / ε), le_max_left _ _, fun p v => ?_⟩
  have hqp : Continuous (q p) := hq.comp (continuous_const.prodMk continuous_id)
  by_cases hvnorm : ‖v‖ = 0
  · rw [hvnorm, mul_zero, (q p).map_eq_zero_of_norm_eq_zero hqp hvnorm]
  have hvnorm' : (normSeminorm 𝕜 E) v ≠ 0 := hvnorm
  have hbound : q p v ≤ (‖c‖ / ε) * ‖v‖ := by
    apply (normSeminorm 𝕜 E).bound_of_shell (q p) hεpos hc (fun w hlower hupper => ?_) hvnorm'
    apply (hε hupper p).le.trans
    rwa [← div_le_iff₀' hratio, one_div_div]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))

end SeminormFamily
end
end
-- ====== end DifferentialGeometry/Analysis/FunctionalAnalysis/SeminormBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Metric/DistanceUpper.lean ======
section


noncomputable section

open Filter Set Bundle Manifold MeasureTheory
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Riemannian

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {l : Filter ι}

theorem eventually_riemannianEDistOf_lt_of_compact_metric_upper
    (g : SmoothRiemannianMetric I M) (g' : ι → SmoothRiemannianMetric I M)
    (hupper : ∀ K : Set M, IsCompact K → ∀ B : ℝ, 1 < B →
      ∀ᶠ i in l, ∀ z ∈ K, ∀ v : TangentSpace I z,
        (g' i).inner z v v ≤ B ^ 2 * g.inner z v v)
    (x y : M) {R : ℝ} (hxy : riemannianEDistOf g x y < ENNReal.ofReal R) :
    ∀ᶠ i in l, riemannianEDistOf (g' i) x y < ENNReal.ofReal R := by
  have hR : 0 < R := ENNReal.ofReal_pos.mp (bot_le.trans_lt hxy)
  obtain ⟨S, hds, hSR⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hxy)
  have hS : 0 < S := ENNReal.toReal_nonneg.trans_lt hds
  have hxyS : riemannianEDistOf g x y < ENNReal.ofReal S :=
    (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hxy)).mpr hds
  have hratio : (1 : ℝ) < R / S :=
    (lt_div_iff₀ hS).mpr (by simpa only [one_mul] using hSR)
  obtain ⟨B, hB, hBR⟩ := exists_between hratio
  have hBpos : 0 < B := zero_lt_one.trans hB
  have hBS : B * S < R := (lt_div_iff₀ hS).mp hBR
  obtain ⟨γ, hzero, hone, hγ, hlength⟩ := exists_lt_of_edistOf_lt g hxyS
  have hK : IsCompact (γ '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn hγ.continuousOn
  filter_upwards [hupper _ hK B hB] with i hi
  have hlength' : metricPathELength (g' i) γ 0 1 ≤
      ENNReal.ofReal B * metricPathELength g γ 0 1 := by
    rw [metricPathELength_eq, metricPathELength_eq, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [← ENNReal.ofReal_mul hBpos.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Real.sqrt (B ^ 2 * g.inner (γ t)
          (mfderiv 𝓘(ℝ) I γ t 1) (mfderiv 𝓘(ℝ) I γ t 1)) :=
        Real.sqrt_le_sqrt (hi (γ t) ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ _)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hBpos.le]
  have hd := edistOf_le_metricPathELength (g' i) zero_le_one hγ
  rw [hzero, hone] at hd
  calc
    _ ≤ ENNReal.ofReal B * metricPathELength g γ 0 1 := hd.trans hlength'
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal S := mul_le_mul_right hlength.le _
    _ = ENNReal.ofReal (B * S) := (ENNReal.ofReal_mul hBpos.le).symm
    _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr hBS

end DifferentialGeometry.Geometry.Riemannian
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Metric/DistanceUpper.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Convergence/Metric/Parameter.lean ======
section


set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

open Filter Set DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped _root_.Topology
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [I.Boundaryless]

private theorem metricDerivNorm_tendsto_of_joint_chart_smooth
    (g h R : P → SmoothRiemannianMetric I M) (x : M)
    {A : Set P} {V : Set E} (hV : IsOpen V) (hVt : V ⊆ (extChartAt I x).target)
    (hg : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ V))
    (hh : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (h q.1) x i j q.2) (A ×ˢ V))
    (hR : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (R q.1) x i j q.2) (A ×ˢ V))
    (τ : ℕ → P) (hτ : ∀ n, τ n ∈ A) {p : P} (hp : p ∈ A)
    (hτp : Tendsto τ atTop (𝓝 p))
    {K : Set E} (hK : IsCompact K) (hKV : K ⊆ V)
    (z : ℕ → E) (hzK : ∀ n, z n ∈ K) {z₀ : E} (hz₀ : z₀ ∈ K)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℕ) :
    Tendsto (fun n => metricDerivNorm (I := I) r (g (τ n)) (h (τ n)) (R (τ n))
      ((extChartAt I x).symm (z n))) atTop
      (𝓝 (metricDerivNorm (I := I) r (g p) (h p) (R p) ((extChartAt I x).symm z₀))) := by
  let T (q : P) := metricTensorField (I := I) (g q) - metricTensorField (I := I) (h q)
  have hT (slots : Fin 2 → Fin (Module.finrank ℝ E)) : MapCInfConvergenceOnCompacts V
      (fun n y => T (τ n) ((extChartAt I x).symm y)
        (fun j => chartBasisVecFiber (I := I) x (slots j) ((extChartAt I x).symm y)))
      (fun y => T p ((extChartAt I x).symm y)
        (fun j => chartBasisVecFiber (I := I) x (slots j) ((extChartAt I x).symm y))) := by
    have hc := mapCInfConvergenceOnCompacts_of_tendsto_parameter
      (G := fun q y => chartGramOnE (g q) x (slots 0) (slots 1) y -
        chartGramOnE (h q) x (slots 0) (slots 1) y)
      hV ((hg (slots 0) (slots 1)).sub (hh (slots 0) (slots 1))) τ hτ hp hτp
    simpa only [T, ContMDiffSection.coe_sub, Pi.sub_apply,
      Tensor0SSpace.sub_apply, metricTensorField_apply, chartGramOnE,
      chartGramMatrix_apply] using hc
  have hn := tensor02_covariant_norm_tendsto_of_smooth_chart_convergence
      (fun n => R (τ n)) (R p) (fun n => T (τ n)) (T p) x hV hVt
      (fun i j => mapCInfConvergenceOnCompacts_of_tendsto_parameter
        (G := fun q y => chartGramOnE (R q) x i j y) hV (hR i j) τ hτ hp hτp)
      hT hK hKV z hzK hz₀ hz r
  simpa only [T, tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm] using hn

private theorem metricDerivNorm_continuousOn_of_joint_chart_smooth
    (g h R : P → SmoothRiemannianMetric I M) (x : M)
    {A : Set P} {V : Set E} (hV : IsOpen V) (hVt : V ⊆ (extChartAt I x).target)
    (hg : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ V))
    (hh : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (h q.1) x i j q.2) (A ×ˢ V))
    (hR : ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
      (fun q : P × E => chartGramOnE (R q.1) x i j q.2) (A ×ˢ V)) (r : ℕ) :
    ContinuousOn (fun q : P × E => metricDerivNorm (I := I) r
      (g q.1) (h q.1) (R q.1) ((extChartAt I x).symm q.2)) (A ×ˢ V) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_seqContinuous.mpr
  intro q q₀ hq
  have hval := continuous_subtype_val.tendsto q₀ |>.comp hq
  have hp := continuous_fst.tendsto q₀.val |>.comp hval
  have hz := continuous_snd.tendsto q₀.val |>.comp hval
  exact metricDerivNorm_tendsto_of_joint_chart_smooth g h R x hV hVt hg hh hR
    (fun n => (q n).val.1) (fun n => (q n).property.1) q₀.property.1 hp
    hz.isCompact_insert_range
    (by
      rintro y (rfl | ⟨n, rfl⟩)
      · exact q₀.property.2
      · exact (q n).property.2)
    (fun n => (q n).val.2) (fun n => mem_insert_of_mem _ (mem_range_self n))
    (mem_insert _ _) hz r

theorem metricDerivNorm_joint_continuousOn
    (g h R : P → SmoothRiemannianMetric I M) {A : Set P} {U : Set M}
    (hlocal : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
      V ⊆ (extChartAt I x).target ∧ ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (h q.1) x i j q.2) (A ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (R q.1) x i j q.2) (A ×ˢ V)) (r : ℕ) :
    ContinuousOn (fun q : P × M => metricDerivNorm (I := I) r (g q.1) (h q.1) (R q.1) q.2)
      (A ×ˢ U) := by
  intro q hq
  obtain ⟨V, hV, hxV, hVt, hc⟩ := hlocal q.2 hq.2
  have hchart := metricDerivNorm_continuousOn_of_joint_chart_smooth g h R q.2 hV hVt
    (fun i j => (hc i j).1) (fun i j => (hc i j).2.1) (fun i j => (hc i j).2.2) r
  have harg : ContinuousAt (fun w : P × M => (w.1, extChartAt I q.2 w.2)) q :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt q.2).comp continuousAt_snd)
  have hmem : (fun w : P × M => (w.1, extChartAt I q.2 w.2)) ⁻¹' (A ×ˢ V) ∈
      𝓝[A ×ˢ U] q := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (harg.snd.preimage_mem_nhds (hV.mem_nhds hxV))] with w hw hwy
    exact ⟨hw.1, hwy⟩
  have hn := (hchart (q.1, extChartAt I q.2 q.2) ⟨hq.1, hxV⟩).comp_of_preimage_mem_nhdsWithin
    (f := fun w : P × M => (w.1, extChartAt I q.2 w.2)) harg.continuousWithinAt hmem
  apply hn.congr_of_eventuallyEq_of_mem _ hq
  have hs : ∀ᶠ w : P × M in 𝓝[A ×ˢ U] q, w.2 ∈ (extChartAt I q.2).source :=
    nhdsWithin_le_nhds (continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := I) q.2).mem_nhds (mem_extChartAt_source q.2)))
  filter_upwards [hs] with w hw
  simp only [Function.comp_apply, (extChartAt I q.2).left_inv hw]

theorem metricDerivNorm_tendstoUniformlyOn
    (g h R : P → SmoothRiemannianMetric I M) {A : Set P} {U : Set M}
    (hlocal : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
      V ⊆ (extChartAt I x).target ∧ ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (h q.1) x i j q.2) (A ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (R q.1) x i j q.2) (A ×ˢ V))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) {p : P} (hp : p ∈ A) (r : ℕ) :
    TendstoUniformlyOn (fun q x => metricDerivNorm (I := I) r (g q) (h q) (R q) x)
      (fun x => metricDerivNorm (I := I) r (g p) (h p) (R p) x) (𝓝[A] p) K := by
  have hc := metricDerivNorm_joint_continuousOn g h R hlocal r
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨W, hW, hsmall⟩ := hK.mem_uniformity_of_prod
    (f := fun q x => metricDerivNorm (I := I) r (g q) (h q) (R q) x)
    (hc.mono (prod_mono_right hKU)) hp (Metric.dist_mem_uniformity hε)
  filter_upwards [hW] with q hq
  intro x hx
  simpa only [Set.mem_ofPred_eq, dist_comm] using hsmall q hq x hx

theorem metricDerivNormSupOn_continuousOn
    (g h R : P → SmoothRiemannianMetric I M) {A : Set P} {U : Set M}
    (hlocal : ∀ x ∈ U, ∃ V : Set E, IsOpen V ∧ extChartAt I x x ∈ V ∧
      V ⊆ (extChartAt I x).target ∧ ∀ i j : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (h q.1) x i j q.2) (A ×ˢ V) ∧
        ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (R q.1) x i j q.2) (A ×ˢ V))
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    ContinuousOn (fun q => metricDerivNormSupOn (I := I) K r (g q) (h q) (R q)) A := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc (a : Fin (r + 1)) : Continuous (fun q : A × K =>
      metricDerivNorm (I := I) a.val (g q.1.val) (h q.1.val) (R q.1.val) q.2.val) := by
    have hnorm := metricDerivNorm_joint_continuousOn g h R hlocal a.val
    have harg : Continuous (fun q : A × K => ((q.1 : P), (q.2 : M))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)
    exact hnorm.comp_continuous (f := fun q : A × K => ((q.1 : P), (q.2 : M))) harg
      (fun q => ⟨q.1.property, hKU q.2.property⟩)
  have hc₀ : Continuous (fun q : Fin (r + 1) × (A × K) =>
      metricDerivNorm (I := I) q.1.val (g q.2.1.val) (h q.2.1.val) (R q.2.1.val) q.2.2.val) :=
    continuous_prod_of_discrete_left.mpr hc
  let f (q : A) (w : Fin (r + 1) × K) :=
    metricDerivNorm (I := I) w.1.val (g q.val) (h q.val) (R q.val) w.2.val
  have hperm : Continuous (fun q : A × (Fin (r + 1) × K) => (q.2.1, (q.1, q.2.2))) :=
    continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
  have hf : Continuous (Function.uncurry f) := by
    have hh := hc₀.comp hperm
    exact hh
  have hsup := (isCompact_univ : IsCompact (univ : Set (Fin (r + 1) × K))).continuous_sSup (f := f) hf
  have heq (q : A) : metricDerivNormSupOn (I := I) K r (g q.val) (h q.val) (R q.val) =
      sSup (f q '' univ) := by
    apply congrArg sSup
    ext z
    constructor
    · rintro ⟨a, ha, x, hx, heq⟩
      exact ⟨(⟨a, by omega⟩, ⟨x, hx⟩), mem_univ _, heq⟩
    · rintro ⟨⟨a, x⟩, _, heq⟩
      exact ⟨a.val, by omega, x.val, x.property, heq⟩
  exact continuousOn_iff_continuous_domRestrict.mpr (hsup.congr fun q => (heq q).symm)

end DifferentialGeometry.CheegerGromovCompactness
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Convergence/Metric/Parameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Family/DistanceContinuity.lean ======
section


noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology Bundle

namespace DifferentialGeometry

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private def pullbackSeminormWithin (g : SmoothRiemannianMetric I M) (ψ : F → M) (s : Set F) (x : F) :
    Seminorm ℝ F :=
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  (normSeminorm ℝ (TangentSpace I (ψ x))).comp
    (mfderivWithin 𝓘(ℝ, F) I ψ s x).toLinearMap

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem pullbackSeminormWithin_apply (g : SmoothRiemannianMetric I M) (ψ : F → M) (s : Set F)
    (x v : F) :
    pullbackSeminormWithin g ψ s x v = Real.sqrt (g.inner (ψ x)
      (mfderivWithin 𝓘(ℝ, F) I ψ s x v) (mfderivWithin 𝓘(ℝ, F) I ψ s x v)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  change ‖mfderivWithin 𝓘(ℝ, F) I ψ s x v‖ = _
  rw [norm_eq_sqrt_real_inner]
  rfl

private theorem continuous_pullbackSeminormWithin
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ}
    (hquad : Continuous (metricTimeBundleQuad g K))
    {ψ : F → M} {s : Set F} (hψ : ContMDiffOn 𝓘(ℝ, F) I 1 ψ s)
    (hs : UniqueDiffOn ℝ s) :
    Continuous (fun q : ({t : ℝ // t ∈ K} × s) × F =>
      pullbackSeminormWithin (g q.1.1.1) ψ s q.1.2.1 q.2) := by
  let Q := ({t : ℝ // t ∈ K} × s) × F
  let lift : Q → TangentBundle 𝓘(ℝ, F) F := fun q => ⟨q.1.2.1, q.2⟩
  have hlift : Continuous lift :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have hunique : UniqueMDiffOn 𝓘(ℝ, F) s := by
    intro x hx
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact hs x hx
  have htan := hψ.continuousOn_tangentMapWithin (le_refl 1) hunique
  have hc : Continuous (fun q : Q => tangentMapWithin 𝓘(ℝ, F) I ψ s (lift q)) :=
    htan.comp_continuous hlift (fun q => q.1.2.2)
  have hpull : Continuous (fun q : Q =>
      (q.1.1, tangentMapWithin 𝓘(ℝ, F) I ψ s (lift q))) :=
    (continuous_fst.comp continuous_fst).prodMk hc
  have hspeed := Real.continuous_sqrt.comp (hquad.comp hpull)
  refine hspeed.congr fun q => ?_
  exact (pullbackSeminormWithin_apply (g q.1.1.1) ψ s q.1.2.1 q.2).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_sqrt_inner_mfderivWithin_le_of_isCompact
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ}
    (hK : IsCompact K) (hquad : Continuous (metricTimeBundleQuad g K))
    {ψ : F → M} {s B : Set F} (hψ : ContMDiffOn 𝓘(ℝ, F) I 1 ψ s)
    (hs : UniqueDiffOn ℝ s) (hB : B ⊆ s) (hBcompact : IsCompact B) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t ∈ K, ∀ w ∈ B, ∀ v : F,
      Real.sqrt ((g t).inner (ψ w)
        (mfderivWithin 𝓘(ℝ, F) I ψ s w v) (mfderivWithin 𝓘(ℝ, F) I ψ s w v)) ≤ L * ‖v‖ := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace B := isCompact_iff_compactSpace.mp hBcompact
  let q : K × B → Seminorm ℝ F := fun p =>
    pullbackSeminormWithin (g p.1.1) ψ s p.2.1
  have hm : Continuous (fun w : B => (⟨w.1, hB w.2⟩ : s)) :=
    continuous_subtype_val.subtype_mk _
  let j : (K × B) × F → (K × s) × F := fun p =>
    ((p.1.1, ⟨p.1.2.1, hB p.1.2.2⟩), p.2)
  have hj : Continuous j :=
    ((continuous_fst.comp continuous_fst).prodMk
      (hm.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd
  have hall : Continuous (fun p : (K × s) × F =>
      pullbackSeminormWithin (g p.1.1.1) ψ s p.1.2.1 p.2) :=
    continuous_pullbackSeminormWithin g hquad hψ hs
  have hcomp := hall.comp hj
  have hc : Continuous (fun p : (K × B) × F => q p.1 p.2) := by
    simpa only [q, j, Function.comp_def] using hcomp
  obtain ⟨L, hL, hb⟩ := SeminormFamily.exists_le_mul_norm_of_compact q hc
  refine ⟨L, hL, fun t ht w hw v => ?_⟩
  simpa only [q, pullbackSeminormWithin_apply] using
    hb (⟨⟨t, ht⟩, ⟨w, hw⟩⟩ : K × B) v

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuousAt_riemannianEDistOf_center
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {t : ℝ}
    (ht : K ∈ 𝓝 t) (hquad : Continuous (metricTimeBundleQuad g K)) (O : M) :
    ContinuousAt (fun p : ℝ × M => riemannianEDistOf (g p.1) O p.2) (t, O) := by
  let e := extChartAt I O
  let s : Set E := e.target
  let y : E := e O
  have hy : y ∈ s := mem_extChartAt_target O
  have htK : t ∈ K := mem_of_mem_nhds ht
  let P := {t : ℝ // t ∈ K} × s
  let qnorm : P → Seminorm ℝ E := fun p =>
    pullbackSeminormWithin (g p.1.1) e.symm s p.2.1
  have hψ : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm s := contMDiffOn_extChartAt_symm O
  have hqcont : Continuous (fun q : P × E => qnorm q.1 q.2) :=
    continuous_pullbackSeminormWithin g hquad hψ (uniqueDiffOn_extChartAt_target O)
  obtain ⟨L, hL, hbound⟩ := SeminormFamily.exists_eventually_le_mul_norm qnorm
    (p₀ := (⟨t, htK⟩, ⟨y, hy⟩)) hqcont.continuousAt
  rw [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hbound
  obtain ⟨U, hU, V, hV, hUV⟩ := hbound
  obtain ⟨T, hT, hTU⟩ := (mem_nhds_subtype K ⟨t, htK⟩ U).mp hU
  obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype s ⟨y, hy⟩ V).mp hV
  have htime : K ∩ T ∈ 𝓝 t := inter_mem ht hT
  have hcontrol (τ : ℝ) (hτ : τ ∈ K ∩ T) (w : E) (hw : w ∈ s ∩ W) (v : E) :
      Real.sqrt ((g τ).inner (e.symm w)
        (mfderivWithin 𝓘(ℝ, E) I e.symm s w v)
        (mfderivWithin 𝓘(ℝ, E) I e.symm s w v)) ≤ L * ‖v‖ := by
    have hp : (⟨τ, hτ.1⟩, ⟨w, hw.1⟩) ∈ U ×ˢ V :=
      ⟨hTU hτ.2, hWV hw.2⟩
    have hb := hUV hp v
    simpa only [qnorm, pullbackSeminormWithin_apply] using hb
  have hlocal : s ∩ W ∈ 𝓝[range I] y :=
    inter_mem (extChartAt_target_mem_nhdsWithin O) (nhdsWithin_le_nhds hW)
  obtain ⟨r, hr, hrcontrol⟩ := Metric.mem_nhdsWithin_iff.mp hlocal
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  change Tendsto (fun p : ℝ × M => riemannianEDistOf (g p.1) O p.2)
    (𝓝 (t, O)) (𝓝 (riemannianEDistOf (g t) O O))
  rw [riemannianEDistOf_self]
  apply ENNReal.tendsto_nhds_zero.2
  intro eps heps
  by_cases hepstop : eps = ⊤
  · exact Eventually.of_forall fun _ => by simp [hepstop]
  have hepsreal : 0 < eps.toReal := ENNReal.toReal_pos heps.ne' hepstop
  let delta : ℝ := min (r / 2) (eps.toReal / (2 * L))
  have hdelta : 0 < delta := lt_min (half_pos hr)
    (div_pos hepsreal (mul_pos (by norm_num) hLpos))
  have hdelta_r : delta < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hball : Metric.ball y delta ∩ range I ∈ 𝓝[range I] y :=
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds y hdelta)) self_mem_nhdsWithin
  have hspace : e ⁻¹' (Metric.ball y delta ∩ range I) ∈ 𝓝 O :=
    extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (I := I)
      (x := O) (mem_extChartAt_source (I := I) O) hball
  filter_upwards [prod_mem_nhds htime
    (inter_mem hspace (extChartAt_source_mem_nhds (I := I) O))] with p hp
  let z : E := e p.2
  have hz : z ∈ Metric.ball y delta ∩ range I := hp.2.1
  let A : Set E := Metric.ball y r ∩ range I
  have hzA : z ∈ A := ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hz.1).trans hdelta_r), hz.2⟩
  have hyA : y ∈ A := ⟨Metric.mem_ball_self hr, extChartAt_target_subset_range O hy⟩
  have hseg : segment ℝ y z ⊆ A := ((convex_ball y r).inter I.convex_range).segment_subset hyA hzA
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g p.1).toRiemannianMetric⟩
  have hspeed : ∀ w ∈ A, ∀ v : E,
      ‖mfderivWithin 𝓘(ℝ, E) I e.symm s w v‖ₑ ≤ ENNReal.ofReal (L * ‖v‖) := by
    intro w hw v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    exact ENNReal.ofReal_le_ofReal (hcontrol p.1 hp.1 w (hrcontrol hw) v)
  have hdist := riemannianEDist_le_of_mfderivWithin_le
    hψ (fun _ hw => (hrcontrol hw).1) hspeed hseg
  have hcenter : e.symm y = O := e.left_inv (mem_extChartAt_source O)
  have hend : e.symm z = p.2 := e.left_inv hp.2.2
  change Manifold.riemannianEDist I O p.2 ≤ eps
  rw [← hcenter, ← hend]
  apply hdist.trans
  have hzdist : dist y z < delta := by simpa only [Metric.mem_ball, dist_comm] using hz.1
  have hmul : L * dist y z < eps.toReal := by
    calc
      L * dist y z < L * delta := mul_lt_mul_of_pos_left hzdist hLpos
      _ ≤ L * (eps.toReal / (2 * L)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hLpos.le
      _ = eps.toReal / 2 := by field_simp
      _ < eps.toReal := by linarith
  exact ((ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hLpos.le dist_nonneg) hepstop).2 hmul).le

end DifferentialGeometry

end

noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : RealTimeInterval}
  {g : ℝ → SmoothRiemannianMetric I M}

private theorem metric_deriv_sup_continuousAt
    (hg : MetricFamilySmoothOn D g) {t : ℝ} (ht : t ∈ D.regular)
    {K : Set M} (hK : IsCompact K) (n : ℕ) :
    ContinuousAt (fun s => metricDerivNormSupOn K n (g s)
      (g t) (g t)) t := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : ContinuousOn (fun s => metricDerivNormSupOn K n (g s)
      (g t) (g t)) D.regular := by
    apply metricDerivNormSupOn_continuousOn g (fun _ => g t)
      (fun _ => g t) (U := univ) _ hK (subset_univ _) n
    intro x _
    refine ⟨(extChartAt I x).target, isOpen_extChartAt_target x, mem_extChartAt_target x, Subset.rfl, ?_⟩
    intro i j
    have hmain := chartGramOnE_joint_contDiffOn g D.regular
      (hg.metricCLMSection_contMDiffOn Subset.rfl) x i j
    have hfixed : ContDiffOn ℝ ∞ (fun z : ℝ × E => chartGramOnE (g t) x i j z.2)
        (D.regular ×ˢ (extChartAt I x).target) :=
      (chartGramOnE_contDiffOn (g t) x i j).comp contDiffOn_snd (fun _ hz => hz.2)
    exact ⟨hmain,hfixed,hfixed⟩
  exact hc.continuousAt (D.regular_isOpen.mem_nhds ht)

private theorem eventually_metric_upper_on_compact
    (hg : MetricFamilySmoothOn D g) {t : ℝ} (ht : t ∈ D.regular)
    (K : Set M) (hK : IsCompact K) {B : ℝ} (hB : 1 < B) :
    ∀ᶠ s in 𝓝 t, ∀ z ∈ K, ∀ v : TangentSpace I z,
      (g s).inner z v v ≤ B^2 * (g t).inner z v v := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hsmall : 0 < B^2-1 := by nlinarith
  have hc := metric_deriv_sup_continuousAt hg ht hK 0
  have hev : ∀ᶠ s in 𝓝 t,
      metricDerivNormSupOn K 0 (g s) (g t) (g t) < B^2-1 := by
    have hzero : metricDerivNormSupOn K 0 (g t) (g t) (g t) < B^2-1 := by
      simpa only [metricDerivNormSupOn_self] using hsmall
    exact hc.eventually (Iio_mem_nhds hzero)
  filter_upwards [hev] with s hs
  intro z hz v
  have hnorm := derivNorm_le_sup hK (show (0:ℕ) ≤ 0 by rfl)
    (g s) (g t) (g t) hz
  have hbound := (Geometry.Metric.inner_bounds_of_metricDerivNorm_le
    (g t) (g s) z (hnorm.trans hs.le) v).2
  simpa only [add_sub_cancel] using hbound


private theorem eventually_edist_lt_of_lt
    (hg : MetricFamilySmoothOn D g) {t : ℝ} (ht : t ∈ D.regular) (x z : M)
    {R : ℝ} (hR : riemannianEDistOf (g t) x z < ENNReal.ofReal R) :
    ∀ᶠ q : (ℝ × M) × M in 𝓝 ((t,x),z),
      riemannianEDistOf (g q.1.1) q.1.2 q.2 < ENNReal.ofReal R := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let d := (riemannianEDistOf (g t) x z).toReal
  have hd : d < R := ENNReal.toReal_lt_of_lt_ofReal hR
  let e := (R-d)/4
  have he : 0 < e := div_pos (sub_pos.mpr hd) (by norm_num)
  have hinner : riemannianEDistOf (g t) x z < ENNReal.ofReal (R-2*e) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt (ne_top_of_lt hR)).mpr
    change d < R-2*e
    dsimp only [e]
    linarith
  have hmiddle := Geometry.Riemannian.eventually_riemannianEDistOf_lt_of_compact_metric_upper
    (g t) g (fun K hK B hB => eventually_metric_upper_on_compact hg ht K hK hB)
    x z hinner
  have hquad := metricTimeBundleQuad_cont_of_metricFamilySmoothOn g hg (subset_refl D.carrier)
  have hcenterX := continuousAt_riemannianEDistOf_center g
    (D.regular_mem_nhds ht) hquad x
  have hcenterZ := continuousAt_riemannianEDistOf_center g
    (D.regular_mem_nhds ht) hquad z
  have hX : ∀ᶠ p : ℝ × M in 𝓝 (t,x),
      riemannianEDistOf (g p.1) x p.2 < ENNReal.ofReal e := by
    have hzero : riemannianEDistOf (g t) x x < ENNReal.ofReal e := by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr he
    exact hcenterX.eventually (Iio_mem_nhds hzero)
  have hZ : ∀ᶠ p : ℝ × M in 𝓝 (t,z),
      riemannianEDistOf (g p.1) z p.2 < ENNReal.ofReal e := by
    have hzero : riemannianEDistOf (g t) z z < ENNReal.ofReal e := by
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr he
    exact hcenterZ.eventually (Iio_mem_nhds hzero)
  have hparam : Continuous (fun q : (ℝ × M) × M => (q.1.1,q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hmiddlet : ∀ᶠ q : (ℝ × M) × M in 𝓝 ((t,x),z),
      riemannianEDistOf (g q.1.1) x z < ENNReal.ofReal (R-2*e) :=
    ((continuous_fst.comp continuous_fst).tendsto ((t,x),z)).eventually hmiddle
  filter_upwards [(continuous_fst.tendsto ((t,x),z)).eventually hX,
    hparam.continuousAt.eventually hZ, hmiddlet] with q hx hz hm
  have heq : ENNReal.ofReal e + ENNReal.ofReal (R-2*e) + ENNReal.ofReal e = ENNReal.ofReal R := by
    have hmid : 0 ≤ R-2*e := by dsimp only [e,d]; linarith [ENNReal.toReal_nonneg (a := riemannianEDistOf (g t) x z)]
    rw [← ENNReal.ofReal_add he.le hmid, ← ENNReal.ofReal_add (by positivity) he.le]
    congr 1
    ring
  have hb := (riemannianEDistOf_triangle (g q.1.1) q.1.2 x q.2).trans
    (add_le_add le_rfl (riemannianEDistOf_triangle (g q.1.1) x z q.2))
  rw [riemannianEDistOf_comm (g q.1.1) q.1.2 x] at hb
  exact hb.trans_lt ((ENNReal.add_lt_add hx (ENNReal.add_lt_add hm hz)).trans_eq (by rw [← add_assoc, heq]))

theorem MetricFamilySmoothOn.eventually_compact_subset_ball
    (hg : MetricFamilySmoothOn D g) {t : ℝ} (ht : t ∈ D.regular) (x : M)
    {K : Set M} (hK : IsCompact K) {R : ℝ}
    (hball : K ⊆ riemannianBallOf (g t) x R) :
    ∀ᶠ p : ℝ × M in 𝓝 (t,x), K ⊆ riemannianBallOf (g p.1) p.2 R := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  exact eventually_edist_lt_of_lt hg ht x z (hball hz)

end DifferentialGeometry.Geometry.Curvature

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Family/DistanceContinuity.lean ======
