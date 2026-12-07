-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/FDeriv/ParametricMeasurability.lean, DifferentialGeometry/Analysis/Integration/Measure/GradientPairing.lean, DifferentialGeometry/Analysis/Integration/Measure/GradientPairingFamily.lean, DifferentialGeometry/Analysis/Integration/Measure/Riemannian/TimeIntegral.lean, DifferentialGeometry/Analysis/Integration/Measure/Riemannian/GradientFlux.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Submission.DG.Geometry.Operator.Gradient.ChartPairing
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Submission.DG.Analysis.Integration.Measure.VolumeDensityContinuity
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/FDeriv/ParametricMeasurability.lean ======
section


noncomputable section

namespace DifferentialGeometry.Analysis.Calculus

open Filter MeasureTheory Set Metric
open scoped Topology

variable {T E F : Type*}
  [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem exists_local_cutoff {U : Set E} (hU : IsOpen U) (x : U) :
    ∃ (V : Set E) (β : C(E, ℝ)), IsOpen V ∧ (x : E) ∈ V ∧
      EqOn β 1 V ∧ tsupport β ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds x.2)
  obtain ⟨β, hβ, _, hβU, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_closedBall (x : E) r) hU hrU
  exact ⟨ball (x : E) r, β, isOpen_ball, mem_ball_self hr,
    hβ.mono ball_subset_closedBall, hβU⟩

omit [MeasurableSpace T] [OpensMeasurableSpace T] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [CompleteSpace F] in
private theorem continuous_parametric_cutoff {U : Set E} {f : T → E → F}
    (hU : IsOpen U) (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ U))
    (β : C(E, ℝ)) (hβ : tsupport β ⊆ U) :
    Continuous (fun z : T × E => β z.2 • f z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.2 ∈ tsupport β
  · have hzf : ContinuousAt (Function.uncurry f) z :=
      (hf z ⟨mem_univ _, hβ hz⟩).continuousAt
        ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hβ hz⟩)
    exact (β.continuous.comp continuous_snd).continuousAt.smul hzf
  · have hβzero : (fun w : T × E => β w.2) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto continuous_snd.continuousAt
    have hzero : (fun w : T × E => β w.2 • f w.1 w.2) =ᶠ[𝓝 z] fun _ => (0 : F) := by
      filter_upwards [hβzero] with w hw
      rw [hw, zero_smul]
    exact continuousAt_const.congr hzero.symm

theorem measurable_fderiv_with_param_on_open
    {U : Set E} {f : T → E → F}
    (hU : IsOpen U) (hf : ContinuousOn (Function.uncurry f) (univ ×ˢ U)) :
    Measurable (fun z : T × U => fderiv ℝ (f z.1) z.2) := by
  classical
  choose V β hV hxV hβone hβU using fun x : U => exists_local_cutoff hU x
  have hcover : U ⊆ ⋃ x : U, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨c, hc, hcU⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V hV hcover
  let G : U → T → E → F := fun i t x => β i x • f t x
  have hG : ∀ i : U, Measurable (fun z : T × E => fderiv ℝ (G i z.1) z.2) := by
    intro i
    exact measurable_fderiv_with_param ℝ (continuous_parametric_cutoff hU hf (β i) (hβU i))
  have hG_eq : ∀ (i : U) (t : T) (x : E), x ∈ V i →
      fderiv ℝ (G i t) x = fderiv ℝ (f t) x := by
    intro i t x hx
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(hV i).mem_nhds hx] with y hy
    change β i y • f t y = f t y
    simp only [hβone i hy, Pi.one_apply, one_smul]
  let pull : T × U → T × E := fun z => (z.1, z.2)
  have hpull : Measurable pull :=
    measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
  intro K hK
  have hpre : (fun z : T × U => fderiv ℝ (f z.1) z.2) ⁻¹' K =
      ⋃ i ∈ c, {z : T × U | (z.2 : E) ∈ V i} ∩
        (fun z : T × U => fderiv ℝ (G i z.1) z.2) ⁻¹' K := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hic, hi⟩ := mem_iUnion₂.mp (hcU z.2.2)
      exact mem_iUnion₂.mpr ⟨i, hic, hi, by simpa only [mem_preimage, hG_eq i z.1 z.2 hi] using hz⟩
    · intro hz
      obtain ⟨i, _, hi, hzK⟩ := mem_iUnion₂.mp hz
      simpa only [mem_preimage, hG_eq i z.1 z.2 hi] using hzK
  rw [hpre]
  exact MeasurableSet.biUnion hc fun i _ =>
    ((measurable_subtype_coe.comp measurable_snd) (hV i).measurableSet).inter
      (((hG i).comp hpull) hK)

end DifferentialGeometry.Analysis.Calculus
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/FDeriv/ParametricMeasurability.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/GradientPairing.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Set MeasureTheory
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem inner_gradientFun_eq_chartGradientBilin_of_mem_source
    (g : SmoothRiemannianMetric I M) (alpha : M) (f h : M → ℝ) {x : M}
    (hx : x ∈ (chartAt H alpha).source) :
    g.inner x (gradientFun g f x) (gradientFun g h x) =
      chartGradientBilin g alpha x
        (fderiv ℝ (scalarOnE (I := I) alpha f) (extChartAt I alpha x))
        (fderiv ℝ (scalarOnE (I := I) alpha h) (extChartAt I alpha x)) := by
  have hdiff (u : M → ℝ) : MDifferentiableAt I 𝓘(ℝ, ℝ) u x ↔
      DifferentiableAt ℝ (scalarOnE (I := I) alpha u) (extChartAt I alpha x) := by
    rw [mdifferentiableAt_iff_source_of_mem_source hx,
      mdifferentiableWithinAt_iff_differentiableWithinAt,
      I.range_eq_univ, differentiableWithinAt_univ]
    rfl
  by_cases hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x
  · by_cases hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x
    · exact inner_gradientFun_eq_chartGradientBilin g alpha hf hh hx
    · have hgrad := gradientFun_eq_zero_of_mfderiv_eq_zero g h
        (mfderiv_zero_of_not_mdifferentiableAt hh)
      have hderiv := fderiv_zero_of_not_differentiableAt ((hdiff h).not.mp hh)
      simp only [hgrad, hderiv, map_zero]
  · have hgrad := gradientFun_eq_zero_of_mfderiv_eq_zero g f
      (mfderiv_zero_of_not_mdifferentiableAt hf)
    have hderiv := fderiv_zero_of_not_differentiableAt ((hdiff f).not.mp hf)
    simp only [hgrad, hderiv, map_zero, zero_apply]

variable [MeasurableSpace M] [OpensMeasurableSpace M]

private theorem measurable_inner_gradientFun_on_chart
    (g : SmoothRiemannianMetric I M) (alpha : M) (f h : M → ℝ) :
    Measurable (fun x : (chartAt H alpha).source =>
      g.inner x (gradientFun g f x) (gradientFun g h x)) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hchart : Measurable (fun x : (chartAt H alpha).source => extChartAt I alpha x) := by
    have hc : ContinuousOn (extChartAt I alpha) (chartAt H alpha).source := by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) alpha
    exact hc.domRestrict.measurable
  have hinv (i j : Fin (Module.finrank ℝ E)) :
      Measurable (fun x : (chartAt H alpha).source => chartInvGramMatrix g alpha x i j) := by
    have hc : ContinuousOn (fun x : M => chartInvGramMatrix g alpha x i j)
        (chartAt H alpha).source := by
      simpa only [trivializationAt_baseSet_eq_chartAt_source] using
        (chartInvGramMatrix_entry_contMDiffOn g alpha i j).continuousOn
    exact hc.domRestrict.measurable
  have hpartial (u : M → ℝ) (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun x : (chartAt H alpha).source =>
        fderiv ℝ (scalarOnE (I := I) alpha u) (extChartAt I alpha x)
          (chartModelBasis E i)) :=
    (measurable_fderiv_apply_const ℝ (scalarOnE (I := I) alpha u)
      (chartModelBasis E i)).comp hchart
  have heq : (fun x : (chartAt H alpha).source =>
      g.inner x (gradientFun g f x) (gradientFun g h x)) =
      (fun x : (chartAt H alpha).source =>
        ∑ i, ∑ j, chartInvGramMatrix g alpha x i j *
          fderiv ℝ (scalarOnE (I := I) alpha f) (extChartAt I alpha x)
            (chartModelBasis E j) *
          fderiv ℝ (scalarOnE (I := I) alpha h) (extChartAt I alpha x)
            (chartModelBasis E i)) := by
    funext x
    rw [inner_gradientFun_eq_chartGradientBilin_of_mem_source g alpha f h x.property,
      chartGradientBilin_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hinv i j).mul (hpartial f j)).mul (hpartial h i)

theorem measurable_inner_gradientFun [LindelofSpace M]
    (g : SmoothRiemannianMetric I M) (f h : M → ℝ) :
    Measurable (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) := by
  obtain ⟨S, hSc, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun alpha : M => (chartAt H alpha).source)
    (fun alpha => (chartAt H alpha).open_source)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  intro A hA
  have heq : (fun x => g.inner x (gradientFun g f x) (gradientFun g h x)) ⁻¹' A =
      ⋃ alpha ∈ S, ((↑) : (chartAt H alpha).source → M) ''
        ((fun x : (chartAt H alpha).source =>
          g.inner x (gradientFun g f x) (gradientFun g h x)) ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      obtain ⟨alpha, hS, hsource⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
      exact mem_iUnion₂.mpr ⟨alpha, hS, ⟨⟨x, hsource⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨alpha, _, y, hy, rfl⟩ := mem_iUnion₂.mp hx
      exact hy
  rw [heq]
  exact MeasurableSet.biUnion hSc fun alpha _ =>
    (chartAt H alpha).open_source.measurableSet.subtype_image
      ((measurable_inner_gradientFun_on_chart g alpha f h) hA)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/GradientPairing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/GradientPairingFamily.lean ======
section


noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Set MeasureTheory
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

private theorem measurable_inner_gradientFun_family_on_chart
    (g : T → SmoothRiemannianMetric I M) (alpha : M) (f h : T → M → ℝ)
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (hgram : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (chartAt H alpha).source)) :
    Measurable (fun z : T × (chartAt H alpha).source =>
      (g z.1).inner z.2 (gradientFun (g z.1) (f z.1) z.2)
        (gradientFun (g z.1) (h z.1) z.2)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology (chartAt H alpha).source :=
    (chartAt H alpha).secondCountableTopology_source
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  have hchart : Measurable (fun x : (chartAt H alpha).source => extChartAt I alpha x) := by
    have hc : ContinuousOn (extChartAt I alpha) (chartAt H alpha).source := by
      simpa only [extChartAt_source] using continuousOn_extChartAt (I := I) alpha
    exact hc.domRestrict.measurable
  have hcoord : Measurable (fun z : T × (chartAt H alpha).source =>
      (z.1, (⟨extChartAt I alpha z.2, (extChartAt I alpha).map_source
        (by simpa only [extChartAt_source] using z.2.property)⟩ :
        (extChartAt I alpha).target))) :=
    measurable_fst.prodMk ((hchart.comp measurable_snd).subtype_mk)
  have hpartial (u : T → M → ℝ) (hu : Continuous (Function.uncurry u))
      (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun z : T × (chartAt H alpha).source =>
        fderiv ℝ (scalarOnE (I := I) alpha (u z.1)) (extChartAt I alpha z.2)
          (chartModelBasis E i)) := by
    have hc : ContinuousOn
        (Function.uncurry (fun t => scalarOnE (I := I) alpha (u t)))
        (univ ×ˢ (extChartAt I alpha).target) := by
      change ContinuousOn (fun z : T × E => u z.1 ((extChartAt I alpha).symm z.2)) _
      exact hu.comp_continuousOn (continuousOn_fst.prodMk
        ((continuousOn_extChartAt_symm alpha).comp continuousOn_snd (fun _ (hz : _ ∈ univ ×ˢ (extChartAt I alpha).target) => hz.2)))
    exact (ContinuousLinearMap.measurable_apply (chartModelBasis E i)).comp
      ((DifferentialGeometry.Analysis.Calculus.measurable_fderiv_with_param_on_open
        (isOpen_extChartAt_target (I := I) alpha) hc).comp hcoord)
  have hmatrix : Continuous (fun z : T × (chartAt H alpha).source =>
      chartGramMatrix (g z.1) alpha z.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (hgram i j).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, z.2.property⟩)
  have hinv (i j : Fin (Module.finrank ℝ E)) :
      Measurable (fun z : T × (chartAt H alpha).source =>
        chartInvGramMatrix (g z.1) alpha z.2 i j) := by
    have hadj : Continuous (fun z : T × (chartAt H alpha).source =>
        (chartGramMatrix (g z.1) alpha z.2).adjugate i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hmatrix.matrix_adjugate)
    have hprod : Measurable (fun z : T × (chartAt H alpha).source =>
        (chartGramMatrix (g z.1) alpha z.2).det⁻¹ *
          (chartGramMatrix (g z.1) alpha z.2).adjugate i j) :=
      hmatrix.matrix_det.measurable.inv.mul hadj.measurable
    convert hprod using 1
    ext z
    rw [chartInvGramMatrix, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv,
      smul_eq_mul]
  have heq : (fun z : T × (chartAt H alpha).source =>
      (g z.1).inner z.2 (gradientFun (g z.1) (f z.1) z.2)
        (gradientFun (g z.1) (h z.1) z.2)) =
      (fun z : T × (chartAt H alpha).source =>
        ∑ i, ∑ j, chartInvGramMatrix (g z.1) alpha z.2 i j *
          fderiv ℝ (scalarOnE (I := I) alpha (f z.1)) (extChartAt I alpha z.2)
            (chartModelBasis E j) *
          fderiv ℝ (scalarOnE (I := I) alpha (h z.1)) (extChartAt I alpha z.2)
            (chartModelBasis E i)) := by
    funext z
    rw [inner_gradientFun_eq_chartGradientBilin_of_mem_source
      (g z.1) alpha (f z.1) (h z.1) z.2.property, chartGradientBilin_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((hinv i j).mul (hpartial f hf j)).mul (hpartial h hh i)

theorem measurable_inner_gradientFun_family [LindelofSpace M]
    (g : T → SmoothRiemannianMetric I M) (f h : T → M → ℝ)
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (hgram : ∀ (alpha : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (chartAt H alpha).source)) :
    Measurable (fun z : T × M =>
      (g z.1).inner z.2 (gradientFun (g z.1) (f z.1) z.2)
        (gradientFun (g z.1) (h z.1) z.2)) := by
  obtain ⟨S, hSc, hcover⟩ := isLindelof_univ.elim_countable_subcover
    (fun alpha : M => (chartAt H alpha).source)
    (fun alpha => (chartAt H alpha).open_source)
    (by
      intro x _
      exact mem_iUnion.mpr ⟨x, mem_chart_source H x⟩)
  intro A hA
  have heq : (fun z : T × M =>
      (g z.1).inner z.2 (gradientFun (g z.1) (f z.1) z.2)
        (gradientFun (g z.1) (h z.1) z.2)) ⁻¹' A =
      ⋃ alpha ∈ S, (Prod.map id ((↑) : (chartAt H alpha).source → M)) ''
        ((fun z : T × (chartAt H alpha).source =>
          (g z.1).inner z.2 (gradientFun (g z.1) (f z.1) z.2)
            (gradientFun (g z.1) (h z.1) z.2)) ⁻¹' A) := by
    ext z
    constructor
    · intro hz
      obtain ⟨alpha, hS, hsource⟩ := mem_iUnion₂.mp (hcover (mem_univ z.2))
      exact mem_iUnion₂.mpr ⟨alpha, hS, ⟨(z.1, ⟨z.2, hsource⟩), hz, rfl⟩⟩
    · intro hz
      obtain ⟨alpha, _, w, hw, rfl⟩ := mem_iUnion₂.mp hz
      exact hw
  rw [heq]
  refine MeasurableSet.biUnion hSc ?_
  intro alpha _
  have hemb : MeasurableEmbedding
      (Prod.map (id : T → T) ((↑) : (chartAt H alpha).source → M)) :=
    (MeasurableEmbedding.id).prodMap
    (MeasurableEmbedding.subtype_coe (chartAt H alpha).open_source.measurableSet)
  exact hemb.measurableSet_image.mpr
    ((measurable_inner_gradientFun_family_on_chart g alpha f h hf hh (hgram alpha)) hA)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/GradientPairingFamily.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Riemannian/TimeIntegral.lean ======
section


noncomputable section

namespace DifferentialGeometry.Integral.Measure

open Set MeasureTheory
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {T : Type*} [MeasurableSpace T]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem aestronglyMeasurable_integral_riemannianVolumeMeasure
    (q : SmoothRiemannianMetric I M) (g : T → SmoothRiemannianMetric I M)
    (μ : Measure T) {f : T × M → V}
    (hf : AEStronglyMeasurable
      (fun z : T × M => riemannianVolumeDensity q (g z.1) z.2 • f z)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := M) q))) :
    AEStronglyMeasurable
      (fun t => ∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ := by
  let : SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) q) :=
    riemannianVolumeMeasure_sigmaFinite q
  have heq (t : T) :=
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g t)
      (fun x => f (t, x))
  exact hf.integral_prod_right'.congr (Filter.Eventually.of_forall fun t => (heq t).symm)


theorem aestronglyMeasurable_integral_riemannianVolumeMeasure_of_continuous_chartGram
    [TopologicalSpace T] [OpensMeasurableSpace T]
    (q : SmoothRiemannianMetric I M) (g : T → SmoothRiemannianMetric I M)
    (μ : Measure T) {f : T × M → V}
    (hgram : ∀ (alpha : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : T × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (trivializationAt E (TangentSpace I) alpha).baseSet))
    (hf : AEStronglyMeasurable f
      (μ.prod (riemannianVolumeMeasure (I := I) (M := M) q))) :
    AEStronglyMeasurable
      (fun t => ∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hrho : Continuous
      (fun z : T × M => riemannianVolumeDensity q (g z.1) z.2) := by
    rw [← continuousOn_univ]
    simpa only [univ_prod_univ] using
      riemannianVolumeDensity_family_continuousOn q g hgram
  exact aestronglyMeasurable_integral_riemannianVolumeMeasure q g μ
    (hrho.aestronglyMeasurable.smul hf)

theorem integrable_integral_riemannianVolumeMeasure_of_integral_norm_le
    (q : SmoothRiemannianMetric I M) (g : T → SmoothRiemannianMetric I M)
    (μ : Measure T) {f : T × M → V}
    (hf : AEStronglyMeasurable
      (fun z : T × M => riemannianVolumeDensity q (g z.1) z.2 • f z)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := M) q)))
    {B : T → ℝ} (hB : Integrable B μ)
    (hbound : ∀ᵐ t ∂μ,
      (∫ x, ‖f (t, x)‖ ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ B t) :
    Integrable
      (fun t => ∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
      ‖∫ t, ∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ‖ ≤
        ∫ t, B t ∂μ := by
  have hnorm : ∀ᵐ t ∂μ,
      ‖∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t)‖ ≤ B t := by
    filter_upwards [hbound] with t ht
    exact (norm_integral_le_integral_norm _).trans ht
  exact ⟨hB.mono' (aestronglyMeasurable_integral_riemannianVolumeMeasure q g μ hf) hnorm,
    norm_integral_le_of_norm_le hB hnorm⟩

theorem integrable_integral_riemannianVolumeMeasure_of_uniform_integral_norm_bound
    (q : SmoothRiemannianMetric I M) (g : T → SmoothRiemannianMetric I M)
    (μ : Measure T) [IsFiniteMeasure μ] {f : T × M → V}
    (hf : AEStronglyMeasurable
      (fun z : T × M => riemannianVolumeDensity q (g z.1) z.2 • f z)
      (μ.prod (riemannianVolumeMeasure (I := I) (M := M) q)))
    {C : ℝ} (hbound : ∀ᵐ t ∂μ,
      (∫ x, ‖f (t, x)‖ ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ C) :
    Integrable
      (fun t => ∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
      ‖∫ t, ∫ x, f (t, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ‖ ≤
        C * μ.real univ := by
  obtain ⟨hi, hb⟩ := integrable_integral_riemannianVolumeMeasure_of_integral_norm_le
    q g μ hf (integrable_const C) hbound
  exact ⟨hi, by simpa only [integral_const, smul_eq_mul, mul_comm] using hb⟩

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Riemannian/TimeIntegral.lean ======

-- ====== begin DifferentialGeometry/Analysis/Integration/Measure/Riemannian/GradientFlux.lean ======
section


noncomputable section

namespace DifferentialGeometry.Integral.Measure

open Set MeasureTheory
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {T : Type*} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integrable_integral_mul_inner_gradientFun_family
    (q : SmoothRiemannianMetric I M) (g : T → SmoothRiemannianMetric I M)
    (μ : Measure T) (f h : T → M → ℝ) (w : T × M → ℝ)
    (hf : Continuous (Function.uncurry f)) (hh : Continuous (Function.uncurry h))
    (hgram : ∀ (alpha : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) alpha z.2 i j)
        (univ ×ˢ (chartAt H alpha).source))
    (hw : AEStronglyMeasurable w
      (μ.prod (riemannianVolumeMeasure (I := I) (M := M) q)))
    {B : T → ℝ} (hB : Integrable B μ)
    (hbound : ∀ᵐ t ∂μ,
      (∫ x, |w (t, x) * (g t).inner x
        (gradientFun (g t) (f t) x) (gradientFun (g t) (h t) x)|
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ B t) :
    Integrable (fun t => ∫ x, w (t, x) * (g t).inner x
      (gradientFun (g t) (f t) x) (gradientFun (g t) (h t) x)
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) μ ∧
      |∫ t, ∫ x, w (t, x) * (g t).inner x
        (gradientFun (g t) (f t) x) (gradientFun (g t) (h t) x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t) ∂μ| ≤ ∫ t, B t ∂μ := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hrho : Continuous
      (fun z : T × M => riemannianVolumeDensity q (g z.1) z.2) := by
    rw [← continuousOn_univ]
    simpa only [univ_prod_univ, trivializationAt_baseSet_eq_chartAt_source] using
      riemannianVolumeDensity_family_continuousOn q g (J := (univ : Set T))
        (fun alpha i j => by
          simpa only [trivializationAt_baseSet_eq_chartAt_source] using hgram alpha i j)
  have hpair := measurable_inner_gradientFun_family g f h hf hh hgram
  have hflux := hw.mul hpair.aestronglyMeasurable
  simpa only [Real.norm_eq_abs, Pi.mul_apply] using
    integrable_integral_riemannianVolumeMeasure_of_integral_norm_le q g μ
      (hrho.aestronglyMeasurable.smul hflux) hB hbound

end DifferentialGeometry.Integral.Measure
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Measure/Riemannian/GradientFlux.lean ======
