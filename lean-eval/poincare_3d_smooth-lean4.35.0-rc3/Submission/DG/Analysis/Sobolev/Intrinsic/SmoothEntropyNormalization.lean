-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakEmbedding.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/SmoothSobolevBound.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakSmoothDensity.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakEntropyApprox.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/SmoothEntropyNormalization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Intrinsic.WeakChartSobolev
import Submission.DG.Analysis.Sobolev.Manifold.Embedding.Subcritical
import Submission.DG.Analysis.Integration.EntropyUniform
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.ComponentNormBound
import Mathlib.Analysis.SpecificLimits.Basic
import Submission.DG.Analysis.Sobolev.Intrinsic.WeakGradientClosed
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.NormEquivalence
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Gradient
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakEmbedding.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]


theorem MemW1pIntrinsicLp.memLp_subcritical [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {p : ℝ} (hp : 1 ≤ p)
    (hpdim : p < (Module.finrank ℝ E : ℝ)) {u : M → ℝ}
    (hu : MemW1pIntrinsicLp g (ENNReal.ofReal p) u) :
    MemLp u (ENNReal.ofReal
      ((Module.finrank ℝ E : ℝ) * p / ((Module.finrank ℝ E : ℝ) - p)))
      (riemannianVolumeMeasure I M g) := by
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  obtain ⟨hu, G, hG, hGn⟩ := hu
  let v : M → ℝ := hu.aestronglyMeasurable.mk u
  have huv : u =ᵐ[riemannianVolumeMeasure I M g] v := hu.aestronglyMeasurable.ae_eq_mk
  have hvmeas : Measurable v := hu.aestronglyMeasurable.measurable_mk
  have hv : MemW1pIntrinsicLp g (ENNReal.ofReal p) v :=
    ⟨hu.ae_eq huv, G, hG.congr_fun_ae huv, hGn⟩
  have hchart := hv.memWkpChart hpE
  obtain ⟨C, _hC, hbound⟩ := Chart.sobolev_closed g hp hpdim
  have hvLp : MemLp v (ENNReal.ofReal
      ((Module.finrank ℝ E : ℝ) * p / ((Module.finrank ℝ E : ℝ) - p)))
      (riemannianVolumeMeasure I M g) := by
    exact (hbound hvmeas hchart).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Chart.wkpNormChart_lt_top_of_memWkpChart hpE hchart))
  exact hvLp.ae_eq huv.symm


theorem MemW1pIntrinsicLp.exists_memLp_gt_two
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} (hu : MemW1pIntrinsicLp g 2 u) :
    ∃ q : ℝ, 2 < q ∧ MemLp u (ENNReal.ofReal q) (riemannianVolumeMeasure I M g) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 2 ≤ n := by
    change (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hdim
  let p : ℝ := 2 * n / (n + 1)
  have hden : 0 < n + 1 := by linarith
  have hp : 1 ≤ p := (le_div_iff₀ hden).2 (by nlinarith)
  have hp2 : p ≤ 2 := (div_le_iff₀ hden).2 (by nlinarith)
  have hpdim : p < n := (div_lt_iff₀ hden).2 (by nlinarith)
  have hnd : 0 < n - p := sub_pos.mpr hpdim
  have hq : 2 < n * p / (n - p) := by
    apply (lt_div_iff₀ hnd).2
    have hpgt : 2 * n / (n + 2) < p := by
      dsimp only [p]
      apply (div_lt_div_iff₀ (by linarith) hden).2
      nlinarith
    have := (div_lt_iff₀ (by linarith : 0 < n + 2)).1 hpgt
    nlinarith
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hpE : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2
  obtain ⟨hu, G, hG, hGn⟩ := hu
  have hup : MemW1pIntrinsicLp g (ENNReal.ofReal p) u :=
    ⟨hu.mono_exponent hpE, G, hG, hGn.mono_exponent hpE⟩
  exact ⟨_, hq, hup.memLp_subcritical hp hpdim⟩


theorem MemW1pIntrinsicLp.integrable_sq_mul_log_sq
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} (hu : MemW1pIntrinsicLp g 2 u) :
    Integrable (fun x => u x ^ 2 * Real.log (u x ^ 2)) (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  obtain ⟨q, hq, huq⟩ := hu.exists_memLp_gt_two hdim
  exact Integration.integrable_sq_mul_log_sq_of_memLp hq huq

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakEmbedding.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/SmoothSobolevBound.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]


theorem eLpNorm_subcritical_le_metricL2_smooth [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {p : ℝ} (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hpdim : p < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u →
      eLpNorm u (ENNReal.ofReal
        ((Module.finrank ℝ E : ℝ) * p / ((Module.finrank ℝ E : ℝ) - p)))
          (riemannianVolumeMeasure I M g) ≤ C *
        (eLpNorm u 2 (riemannianVolumeMeasure I M g) +
          eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x))) 2
            (riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hpE2 : ENNReal.ofReal p ≤ (2 : ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp2
  let a : ℝ := 1 / (ENNReal.ofReal p).toReal - 1 / (2 : ℝ≥0∞).toReal
  have ha : 0 ≤ a := by
    dsimp only [a]
    rw [ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofNat]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hp2)
  let V : ℝ≥0∞ := μ univ ^ a
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top μ univ)
  obtain ⟨Cs, _hCs, hSobolev⟩ := Chart.sobolev_closed g hp hpdim
  obtain ⟨Cr, _hCr, hReverse⟩ :=
    EquivalenceReverse.wkpNormChart_le_const_mul_intrinsicLpComponents_smooth_uniform
      g hpE ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal Cs * ENNReal.ofReal Cr * V,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hV,
    fun {u} hu => ?_⟩
  have hchart := Equivalence.MemWkpChart_of_contMDiff hpE hu
  have hscalar : eLpNorm u (ENNReal.ofReal p) μ ≤ eLpNorm u 2 μ * V :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpE2 hu.continuous.aestronglyMeasurable
  have hgradient : eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
      (ENNReal.ofReal p) μ ≤
      eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x))) 2 μ * V :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpE2
      (Equivalence.continuous_g_norm_gradFun g hu).aestronglyMeasurable
  calc
    _ ≤ ENNReal.ofReal Cs * Chart.wkpNormChart (I := I) 1 (ENNReal.ofReal p) u :=
      hSobolev hu.continuous.measurable hchart
    _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal Cr *
        (eLpNorm u (ENNReal.ofReal p) μ + eLpNorm (fun x => Real.sqrt
          (g.inner x (gradFun g u x) (gradFun g u x))) (ENNReal.ofReal p) μ)) := by
      gcongr
      exact hReverse hu
    _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal Cr *
        (eLpNorm u 2 μ * V + eLpNorm (fun x => Real.sqrt
          (g.inner x (gradFun g u x) (gradFun g u x))) 2 μ * V)) :=
      mul_le_mul_right (mul_le_mul_right (add_le_add hscalar hgradient) _) _
    _ = _ := by rw [← add_mul]; ac_rfl


theorem exists_eLpNorm_gt_two_bound_smooth
    (g : SmoothRiemannianMetric I M) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ q : ℝ, 2 < q ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u →
        eLpNorm u (ENNReal.ofReal q) (riemannianVolumeMeasure I M g) ≤ C *
          (eLpNorm u 2 (riemannianVolumeMeasure I M g) +
            eLpNorm (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x))) 2
              (riemannianVolumeMeasure I M g)) := by
  let n : ℝ := Module.finrank ℝ E
  have hn : 2 ≤ n := by
    change (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast hdim
  let p : ℝ := 2 * n / (n + 1)
  have hden : 0 < n + 1 := by linarith
  have hp : 1 ≤ p := (le_div_iff₀ hden).2 (by nlinarith)
  have hp2 : p ≤ 2 := (div_le_iff₀ hden).2 (by nlinarith)
  have hpdim : p < n := (div_lt_iff₀ hden).2 (by nlinarith)
  have hq : 2 < n * p / (n - p) := by
    apply (lt_div_iff₀ (sub_pos.mpr hpdim)).2
    have hpgt : 2 * n / (n + 2) < p := by
      dsimp only [p]
      apply (div_lt_div_iff₀ (by linarith) hden).2
      nlinarith
    have := (div_lt_iff₀ (by linarith : 0 < n + 2)).1 hpgt
    nlinarith
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨C, hC, hbound⟩ := eLpNorm_subcritical_le_metricL2_smooth g hp hp2 hpdim
  exact ⟨_, hq, C, hC, hbound⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/SmoothSobolevBound.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakSmoothDensity.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

private lemma chart_norm_sub_le_errors {u : M → ℝ} {f : ℕ → M → ℝ}
    (hu : Chart.MemWkpChart (I := I) 1 2 u)
    (hf : ∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n)) (n m : ℕ) :
    Chart.wkpNormChart (I := I) 1 2 (fun x => f n x - f m x) ≤
      Chart.wkpNormChart (I := I) 1 2 (fun x => u x - f n x) +
      Chart.wkpNormChart (I := I) 1 2 (fun x => u x - f m x) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hfn := Equivalence.MemWkpChart_of_contMDiff hp (hf n)
  have hfm := Equivalence.MemWkpChart_of_contMDiff hp (hf m)
  have hen := Chart.MemWkpChart_sub hp hu hfn
  have hem := Chart.MemWkpChart_sub hp hu hfm
  have hdecomp : (fun x => f n x - f m x) =
      fun x => -(u x - f n x) + (u x - f m x) := by funext x; ring
  rw [hdecomp]
  refine (Chart.wkpNormChart_add_le hp (Chart.MemWkpChart_neg hp hen) hem).trans ?_
  have hneg := Chart.wkpNormChart_const_smul hp (-1) hen
  simpa only [neg_one_mul, enorm_neg, enorm_one, one_mul] using
    (congrArg (fun a => a + Chart.wkpNormChart (I := I) 1 2 (fun x => u x - f m x)) hneg).le


theorem HasWeakRiemannianGradLp.exists_smooth_metricL2_approx
    [NeZero (Module.finrank ℝ E)] {g : SmoothRiemannianMetric I M}
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    ∃ f : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n)) ∧
      Tendsto (fun n => eLpNorm (fun x => f n x - u x) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        Tendsto (fun n => gradFun g (f n) x) atTop (𝓝 (G x))) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt
        (g.inner x (gradFun g (f n) x - G x) (gradFun g (f n) x - G x))) 2
        (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  classical
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let u₀ : M → ℝ := hu.aestronglyMeasurable.mk u
  have huu₀ : u =ᵐ[μ] u₀ := hu.aestronglyMeasurable.ae_eq_mk
  have hu₀ : MemLp u₀ 2 μ := hu.ae_eq huu₀
  have hu₀meas : Measurable u₀ := hu.aestronglyMeasurable.measurable_mk
  have hG₀ : HasWeakRiemannianGradLp g u₀ G := hG.congr_fun_ae huu₀
  have hu₀W : MemW1pIntrinsicLp g 2 u₀ := ⟨hu₀, G, hG₀, hGn⟩
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hu₀chart := hu₀W.memWkpChart hp
  let δ : ℕ → ℝ≥0∞ := fun n => (2 : ℝ≥0∞)⁻¹ ^ n
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hδmono : Antitone δ := fun _ _ h =>
    pow_le_pow_of_le_one (by positivity) (by norm_num) h
  have hex (n : ℕ) : ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧
      Chart.wkpNormChart (I := I) 1 2 (fun x => u₀ x - v x) ≤ δ n := by
    obtain ⟨v, hv, hbound⟩ := Chart.contMDiff_dense_in_WkpChart hp hp_top hu₀chart
      (show 0 < (2 : ℝ)⁻¹ ^ n by positivity)
    refine ⟨v, hv, ?_⟩
    simpa only [δ, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat] using hbound
  choose f hf herr using hex
  have hfn (n : ℕ) : MemLp (f n) 2 μ :=
    (MemW1pIntrinsicLp_of_contMDiff g 2 (hf n)).1
  obtain ⟨C₀, _hC₀, hscalarBound⟩ :=
    Equivalence.eLpNorm_riemannianVolumeMeasure_le_const_mul_wkpNormChart_uniform g hp hp_top
  have hscalar : Tendsto (fun n => eLpNorm (fun x => f n x - u₀ x) 2 μ) atTop (𝓝 0) := by
    have hboundlim : Tendsto (fun n => ENNReal.ofReal C₀ * δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hδlim (Or.inr ENNReal.ofReal_ne_top)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundlim (fun _ => bot_le)
    intro n
    change eLpNorm (fun x => f n x - u₀ x) 2 μ ≤ ENNReal.ofReal C₀ * δ n
    have heq : eLpNorm (fun x => f n x - u₀ x) 2 μ =
        eLpNorm (fun x => u₀ x - f n x) 2 μ := eLpNorm_sub_comm (f n) u₀ 2 μ
    rw [heq]
    exact (hscalarBound (hu₀meas.sub (hf n).continuous.measurable)).trans (by
      gcongr
      exact herr n)
  let V (n : ℕ) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨f n, hf n⟩
  have hV (n : ℕ) (x : M) : V n x = gradFun g (f n) x := grad_g_apply g ⟨f n, hf n⟩ x
  have hsub (n m : ℕ) (x : M) :
      V n x - V m x = gradFun g (fun y => f n y - f m y) x := by
    rw [hV, hV]
    exact (Geometry.Connection.gradFun_sub g
      ((hf n).mdifferentiable (by simp) x) ((hf m).mdifferentiable (by simp) x)).symm
  let d (n m : ℕ) : ℝ≥0∞ := eLpNorm (fun x => Real.sqrt
    (g.inner x (V n x - V m x) (V n x - V m x))) 2 μ
  obtain ⟨C, _hC, hgradientBound⟩ :=
    Equivalence.eLpNorm_g_norm_gradFun_le_const_mul_wkpNormChart_smooth_uniform g hp hp_top
  have hdbound (n m : ℕ) : d n m ≤ ENNReal.ofReal C * (δ n + δ m) := by
    dsimp only [d]
    simp_rw [hsub]
    exact (hgradientBound ((hf n).sub (hf m))).trans (by
      gcongr
      exact (chart_norm_sub_le_errors hu₀chart hf n m).trans (add_le_add (herr n) (herr m)))
  have hdmeas (n m : ℕ) : AEStronglyMeasurable (fun x => Real.sqrt
      (g.inner x (V n x - V m x) (V n x - V m x))) μ := by
    simp_rw [hsub]
    exact (Equivalence.continuous_g_norm_gradFun g ((hf n).sub (hf m))).aestronglyMeasurable
  let r : ℕ → ℝ≥0∞ := fun n => (ENNReal.ofReal C * 2) * δ n
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hδlim
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))
  have hstep (n : ℕ) : d (n + 1) n ≤ r n := by
    calc
      d (n + 1) n ≤ ENNReal.ofReal C * (δ (n + 1) + δ n) := hdbound _ _
      _ ≤ ENNReal.ofReal C * (δ n + δ n) := by gcongr; exact hδmono (Nat.le_succ n)
      _ = r n := by dsimp only [r]; rw [← two_mul, mul_assoc]
  have hsum : (∑' n, d (n + 1) n) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hstep)
    dsimp only [r, δ]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) (by norm_num)
  have htail (n : ℕ) : ∀ᶠ m in atTop, d n m ≤ r n := by
    filter_upwards [eventually_ge_atTop n] with m hm
    calc
      d n m ≤ ENNReal.ofReal C * (δ n + δ m) := hdbound _ _
      _ ≤ ENNReal.ofReal C * (δ n + δ n) := by gcongr; exact hδmono hm
      _ = r n := by dsimp only [r]; rw [← two_mul, mul_assoc]
  obtain ⟨G', hpoint, hmetric⟩ := exists_metricL2_limit_of_summable_steps g (fun n x => V n x)
    hdmeas hsum hr htail
  have hweak (n : ℕ) : HasWeakRiemannianGradLp g (f n) (fun x => V n x) := by
    simpa only [hV] using Equivalence.hasWeakRiemannianGradLp_gradFun g (hf n)
  have hG' : HasWeakRiemannianGradLp g u₀ G' :=
    HasWeakRiemannianGradLp.of_metricL2_limit V hfn hu₀ hweak hpoint hscalar hmetric
  have hG'n := memLp_metric_norm_of_smooth_limit g V hmetric
  have heq : G' =ᵐ[μ] G := hG'.ae_eq hG₀
    (hG'n.mono_exponent hp) (hGn.mono_exponent hp)
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · convert hscalar using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [huu₀] with x hx
    rw [hx]
  · filter_upwards [hpoint, heq] with x hx heqx
    simpa only [hV, heqx] using hx
  · convert hmetric using 1
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [heq] with x hx
    rw [hV, hx]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakSmoothDensity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakEntropyApprox.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]


theorem HasWeakRiemannianGradLp.exists_smooth_entropy_integrals_approx
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    {R : M → ℝ} (hR : Continuous R) :
    ∃ f : ℕ → M → ℝ, (∀ n, ContMDiff I 𝓘(ℝ) ∞ (f n)) ∧
      Tendsto (fun n => ∫ x, f n x ^ 2 ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, g.inner x (gradFun g (f n) x) (gradFun g (f n) x)
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, g.inner x (G x) (G x) ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, R x * f n x ^ 2 ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, R x * u x ^ 2 ∂riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, f n x ^ 2 * Real.log (f n x ^ 2)
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨f, hf, hscalar, _, hmetric⟩ := hG.exists_smooth_metricL2_approx hu hGn
  have hfn (n : ℕ) : MemLp (f n) 2 μ := (MemW1pIntrinsicLp_of_contMDiff g 2 (hf n)).1
  have hgrad (n : ℕ) : MemLp (fun x => Real.sqrt
      (g.inner x (gradFun g (f n) x) (gradFun g (f n) x))) 2 μ :=
    Equivalence.memLp_g_norm_gradFun_smooth g 2 (hf n)
  obtain ⟨Cv, hCv, hvbound⟩ := Integration.exists_eLpNorm_bound_of_tendsto_two hfn hu hscalar
  have hnorm := tendsto_eLpNorm_metric_norm_sub_of_metricL2_tendsto g
    (fun n => (hgrad n).aestronglyMeasurable) hmetric
  obtain ⟨Cg, hCg, hgbound⟩ := Integration.exists_eLpNorm_bound_of_tendsto_two hgrad hGn hnorm
  obtain ⟨q, hq, C, hC, hSobolev⟩ := exists_eLpNorm_gt_two_bound_smooth g hdim
  let B : ℝ≥0∞ := C * (Cv + Cg)
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.mpr ⟨hCv, hCg⟩)
  have hqbound (n : ℕ) : eLpNorm (f n) (ENNReal.ofReal q) μ ≤ B :=
    (hSobolev (hf n)).trans (mul_le_mul_right (add_le_add (hvbound n) (hgbound n)) C)
  have hInMeasure : TendstoInMeasure μ f atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (f := f) (g := u) (p := (2 : ℝ≥0∞))
      (by norm_num) hscalar
  obtain ⟨s, hs, hpoint⟩ := hInMeasure.exists_seq_tendsto_ae
  have huq : MemLp u (ENNReal.ofReal q) μ := by
    exact (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n => hqbound (s n))
      (fun n => (hf (s n)).continuous.aestronglyMeasurable) hu.aestronglyMeasurable hpoint).trans_lt hB.lt_top
  have hentropy := Integration.tendsto_integral_sq_mul_log_sq_of_eLpNorm_bdd hq
    (fun n => (hf (s n)).continuous.aestronglyMeasurable) huq hB
    (fun n => hqbound (s n)) hpoint
  have hmass := Integration.tendsto_integral_sq_of_eLpNorm_two hfn hu hscalar
  have hRtop : MemLp R ⊤ μ := hR.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact μ
  have hweighted := Integration.tendsto_integral_weighted_sq_of_eLpNorm_two hfn hu hRtop hscalar
  let V (n : ℕ) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨f n, hf n⟩
  have hV (n : ℕ) (x : M) : V n x = gradFun g (f n) x := grad_g_apply g ⟨f n, hf n⟩ x
  have hmetricV : Tendsto (fun n => eLpNorm (fun x => Real.sqrt
      (g.inner x (V n x - G x) (V n x - G x))) 2 μ) atTop (𝓝 0) := by
    simpa only [hV] using hmetric
  have henergy : Tendsto (fun n => ∫ x, g.inner x (gradFun g (f n) x) (gradFun g (f n) x) ∂μ)
      atTop (𝓝 (∫ x, g.inner x (G x) (G x) ∂μ)) := by
    simpa only [hV] using tendsto_integral_metric_energy_of_smooth_limit g V hmetricV
  exact ⟨fun n => f (s n), fun n => hf (s n), hmass.comp hs.tendsto_atTop,
    henergy.comp hs.tendsto_atTop, hweighted.comp hs.tendsto_atTop, hentropy⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakEntropyApprox.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/SmoothEntropyNormalization.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (metric_inner_smul_self)

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


theorem integrable_metric_energy_of_memLp [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {G : ∀ x : M, TangentSpace I x}
    (hG : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) := by
  exact hG.integrable_sq.congr (Eventually.of_forall fun x =>
    Real.sq_sqrt (metric_inner_self_nonneg g x (G x)))

private lemma sq_mul_log_sq_const_mul (c x : ℝ) :
    (c * x) ^ 2 * Real.log ((c * x) ^ 2) =
      c ^ 2 * (x ^ 2 * Real.log (x ^ 2)) + c ^ 2 * Real.log (c ^ 2) * x ^ 2 := by
  have h := Real.negMulLog_mul (c ^ 2) (x ^ 2)
  simp only [Real.negMulLog] at h
  rw [mul_pow]
  nlinarith only [h]

private lemma integral_wform_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u e R : α → ℝ} (he : Integrable e μ)
    (hR : Integrable (fun x => R x * u x ^ 2) μ)
    (hH : Integrable (fun x => u x ^ 2 * Real.log (u x ^ 2)) μ) (tau : ℝ) :
    (∫ x, 4 * tau * e x + tau * R x * u x ^ 2 - u x ^ 2 * Real.log (u x ^ 2) ∂μ) =
      4 * tau * (∫ x, e x ∂μ) + tau * (∫ x, R x * u x ^ 2 ∂μ) -
        (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ) := by
  simp_rw [mul_assoc tau]
  have hsum : Integrable (fun x => 4 * tau * e x + tau * (R x * u x ^ 2)) μ :=
    (he.const_mul (4 * tau)).add (hR.const_mul tau)
  rw [integral_sub hsum hH,
    integral_add (he.const_mul (4 * tau)) (hR.const_mul tau),
    integral_const_mul, integral_const_mul]

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

private lemma integrable_smooth_wform (g : SmoothRiemannianMetric I M)
    {f R : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hR : Continuous R) (tau : ℝ) :
    Integrable (fun x => 4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
      tau * R x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2)) (riemannianVolumeMeasure I M g) := by
  have he := integrable_metric_energy_of_memLp g
    (Equivalence.memLp_g_norm_gradFun_smooth g 2 hf)
  have hRs : Integrable (fun x => R x * f x ^ 2) (riemannianVolumeMeasure I M g) :=
    integrable_of_continuous_compactSpace g (hR.mul (hf.continuous.pow 2))
  have hH : Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2))
      (riemannianVolumeMeasure I M g) :=
    integrable_of_continuous_compactSpace g (Real.continuous_mul_log.comp (hf.continuous.pow 2))
  have hInt : Integrable (fun x => 4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
      tau * (R x * f x ^ 2) - f x ^ 2 * Real.log (f x ^ 2)) (riemannianVolumeMeasure I M g) :=
    ((he.const_mul (4 * tau)).add (hRs.const_mul tau)).sub hH
  simpa only [mul_assoc tau] using hInt


theorem integral_wform_const_smul (g : SmoothRiemannianMetric I M)
    {f R : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hR : Continuous R) (tau c : ℝ) :
    (∫ x, 4 * tau * g.inner x (gradFun g (c • f) x) (gradFun g (c • f) x) +
      tau * R x * (c * f x) ^ 2 - (c * f x) ^ 2 * Real.log ((c * f x) ^ 2)
      ∂riemannianVolumeMeasure I M g) =
    c ^ 2 * (∫ x, 4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
      tau * R x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2) ∂riemannianVolumeMeasure I M g) -
        c ^ 2 * Real.log (c ^ 2) * (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  have hmass : Integrable (fun x => f x ^ 2) μ :=
    (MemW1pIntrinsicLp_of_contMDiff g 2 hf).1.integrable_sq
  calc
    _ = ∫ x, c ^ 2 * (4 * tau * g.inner x (gradFun g f x) (gradFun g f x) +
        tau * R x * f x ^ 2 - f x ^ 2 * Real.log (f x ^ 2)) -
          (c ^ 2 * Real.log (c ^ 2)) * f x ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Geometry.Connection.gradFun_const_smul g c (hf.mdifferentiableAt (by norm_num)),
        metric_inner_smul_self, sq_mul_log_sq_const_mul, mul_pow]
      ring
    _ = _ := by
      rw [integral_sub ((integrable_smooth_wform g hf hR tau).const_mul (c ^ 2))
          (hmass.const_mul (c ^ 2 * Real.log (c ^ 2))),
        integral_const_mul, integral_const_mul]


theorem HasWeakRiemannianGradLp.exists_smooth_normalized_wform_le
    {g : SmoothRiemannianMetric I M} (hdim : 2 ≤ Module.finrank ℝ E)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g))
    (hmass : (∫ x, u x ^ 2 ∂riemannianVolumeMeasure I M g) = 1)
    {R : M → ℝ} (hR : Continuous R) (tau : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ v ∧
      (∫ x, v x ^ 2 ∂riemannianVolumeMeasure I M g) = 1 ∧
      (∫ x, 4 * tau * g.inner x (gradFun g v x) (gradFun g v x) +
        tau * R x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2)
        ∂riemannianVolumeMeasure I M g) ≤
      (∫ x, 4 * tau * g.inner x (G x) (G x) +
        tau * R x * u x ^ 2 - u x ^ 2 * Real.log (u x ^ 2)
        ∂riemannianVolumeMeasure I M g) + ε := by
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨f, hf, hmasslim, henergy, hweighted, hentropy⟩ :=
    hG.exists_smooth_entropy_integrals_approx hdim hu hGn hR
  let m : ℕ → ℝ := fun n => ∫ x, f n x ^ 2 ∂μ
  have hm : Tendsto m atTop (𝓝 1) := by simpa only [hmass] using hmasslim
  let c : ℕ → ℝ := fun n => (Real.sqrt (m n))⁻¹
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [c, Function.comp_apply, Real.sqrt_one, inv_one] using ((Real.continuous_sqrt.tendsto 1).comp hm).inv₀
      (by norm_num : Real.sqrt (1 : ℝ) ≠ 0)
  let v : ℕ → M → ℝ := fun n => c n • f n
  have hv (n : ℕ) : ContMDiff I 𝓘(ℝ) ∞ (v n) := contMDiff_const.mul (hf n)
  let W : ℝ := ∫ x, 4 * tau * g.inner x (G x) (G x) +
    tau * R x * u x ^ 2 - u x ^ 2 * Real.log (u x ^ 2) ∂μ
  let F : ℕ → ℝ := fun n => ∫ x, 4 * tau * g.inner x (gradFun g (f n) x) (gradFun g (f n) x) +
    tau * R x * f n x ^ 2 - f n x ^ 2 * Real.log (f n x ^ 2) ∂μ
  have hRtop : MemLp R ⊤ μ := hR.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact μ
  have hRu : Integrable (fun x => R x * u x ^ 2) μ := by
    have hRu₂ : MemLp (fun x => R x * u x) 2 μ := hRtop.fun_mul hu
    convert hRu₂.integrable_mul hu using 1
    funext x
    simp only [Pi.mul_apply, pow_two, mul_assoc]
  have hHu := (show MemW1pIntrinsicLp g 2 u from ⟨hu, G, hG, hGn⟩).integrable_sq_mul_log_sq hdim
  have hW : W = 4 * tau * (∫ x, g.inner x (G x) (G x) ∂μ) +
      tau * (∫ x, R x * u x ^ 2 ∂μ) - (∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ) :=
    integral_wform_eq (integrable_metric_energy_of_memLp g hGn) hRu hHu tau
  have hF (n : ℕ) : F n =
      4 * tau * (∫ x, g.inner x (gradFun g (f n) x) (gradFun g (f n) x) ∂μ) +
        tau * (∫ x, R x * f n x ^ 2 ∂μ) - (∫ x, f n x ^ 2 * Real.log (f n x ^ 2) ∂μ) :=
    integral_wform_eq (integrable_metric_energy_of_memLp g
      (Equivalence.memLp_g_norm_gradFun_smooth g 2 (hf n)))
      (integrable_of_continuous_compactSpace g (hR.mul ((hf n).continuous.pow 2)))
      (integrable_of_continuous_compactSpace g
        (Real.continuous_mul_log.comp ((hf n).continuous.pow 2))) tau
  have hFlim : Tendsto F atTop (𝓝 W) := by
    rw [hW]
    exact (((henergy.const_mul (4 * tau)).add (hweighted.const_mul tau)).sub hentropy).congr'
      (Eventually.of_forall fun n => (hF n).symm)
  have hclog : Tendsto (fun n => c n ^ 2 * Real.log (c n ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_pow, Real.log_one, mul_zero] using
      Real.continuous_mul_log.continuousAt.tendsto.comp (hc.pow 2)
  have hlim : Tendsto (fun n => c n ^ 2 * F n - (c n ^ 2 * Real.log (c n ^ 2)) * m n)
      atTop (𝓝 W) := by
    simpa only [one_pow, one_mul, zero_mul, sub_zero] using
      ((hc.pow 2).mul hFlim).sub (hclog.mul hm)
  obtain ⟨n, hn, hnW⟩ := ((hm.eventually (Ioi_mem_nhds zero_lt_one)).and
    (hlim.eventually (Iio_mem_nhds (show W < W + ε by linarith)))).exists
  have hnormalized : (∫ x, v n x ^ 2 ∂μ) = 1 := by
    have hc2 : c n ^ 2 = (m n)⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hn.le]
    calc
      _ = c n ^ 2 * (∫ x, f n x ^ 2 ∂μ) := by
        simp only [v, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
      _ = 1 := by rw [hc2]; exact inv_mul_cancel₀ hn.ne'
  refine ⟨v n, hv n, hnormalized, ?_⟩
  change (∫ x, 4 * tau * g.inner x (gradFun g (c n • f n) x) (gradFun g (c n • f n) x) +
    tau * R x * (c n * f n x) ^ 2 - (c n * f n x) ^ 2 * Real.log ((c n * f n x) ^ 2) ∂μ) ≤ W + ε
  rw [integral_wform_const_smul g (hf n) hR tau (c n)]
  exact hnW.le

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/SmoothEntropyNormalization.lean ======
