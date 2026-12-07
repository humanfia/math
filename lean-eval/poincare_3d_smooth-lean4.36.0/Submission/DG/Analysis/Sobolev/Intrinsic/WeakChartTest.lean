-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakProduct.lean, DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakChartTest.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Intrinsic.Lp.Basic
import Submission.DG.Analysis.Sobolev.Intrinsic.Equivalence.IntrinsicToChart.GradientProduct
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Analysis.Sobolev.Chart.ChartTransition.ChartPullbackSmooth

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakProduct.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M]


theorem HasWeakRiemannianGradLp.congr_fun_ae
    {g : SmoothRiemannianMetric I M} {u v : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (huv : u =ᵐ[riemannianVolumeMeasure I M g] v) :
    HasWeakRiemannianGradLp g v G := by
  refine ⟨hG.1, fun X hX => ?_⟩
  rw [hG.pairing_eq X hX]
  congr 1
  apply integral_congr_ae
  filter_upwards [huv] with x hx
  rw [hx]

omit [T2Space M] in
private lemma integrable_mul_continuous {μ : Measure M} {u f : M → ℝ}
    (hu : Integrable u μ) (hf : Continuous f) :
    Integrable (fun x => u x * f x) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact hu.mul_bdd hf.aestronglyMeasurable
    (Eventually.of_forall fun x => hC x (mem_univ x))


theorem HasWeakRiemannianGradLp.pairing_integrable
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : Integrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Integrable (fun x => g.inner x (G x) (X x))
      (riemannianVolumeMeasure I M g) := by
  have hX : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  refine (integrable_mul_continuous hGn hX).mono' (hG.pairing_aestronglyMeasurable X) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)


theorem HasWeakRiemannianGradLp.pairing_memLp
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : M → E} {p : ℝ≥0∞}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    MemLp (fun x => g.inner x (G x) (X x)) p (riemannianVolumeMeasure I M g) := by
  have hX : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  have hdom : MemLp (fun x => Real.sqrt (g.inner x (X x) (X x)) *
      Real.sqrt (g.inner x (G x) (G x))) p (riemannianVolumeMeasure I M g) :=
    (hX.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact
      (riemannianVolumeMeasure I M g)).fun_mul hGn
  refine hdom.mono (hG.pairing_aestronglyMeasurable X) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  simpa only [mul_comm] using
    EquivalenceReverse.abs_g_inner_le_sqrt_mul_sqrt g x (G x) (X x)


theorem HasWeakRiemannianGradLp.smooth_mul [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : Integrable u (riemannianVolumeMeasure I M g))
    (hGn : Integrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    HasWeakRiemannianGradLp g (fun x => φ x * u x)
      (fun x => φ x • G x + u x • gradFun (I := I) g φ x) := by
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨φ, hφ⟩
  have hpair (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
      g.inner x (φ x • G x + u x • gradFun (I := I) g φ x) (X x) =
        φ x * g.inner x (G x) (X x) + u x * g.inner x (Z x) (X x) := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rfl
  have hZ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      Continuous (fun x => g.inner x (Z x) (X x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z X
  refine ⟨?_, ?_⟩
  · intro X
    have hm := (hφ.continuous.aestronglyMeasurable.mul
        (hG.pairing_aestronglyMeasurable X)).add
      (hu.aestronglyMeasurable.mul (hZ X).aestronglyMeasurable)
    exact hm.congr (Eventually.of_forall fun x => (hpair X x).symm)
  · intro X _hX
    let Y := smoothSmul φ hφ X
    have hY : HasCompactSupport (fun x : M => (Y x : E)) :=
      (isClosed_tsupport _).isCompact
    have hweak := hG.pairing_eq Y hY
    have hleft : Integrable (fun x => φ x * g.inner x (G x) (X x))
        (riemannianVolumeMeasure I M g) := by
      simpa only [mul_comm] using
        integrable_mul_continuous (hG.pairing_integrable hGn X) hφ.continuous
    have hright : Integrable (fun x => u x * g.inner x (Z x) (X x))
        (riemannianVolumeMeasure I M g) :=
      integrable_mul_continuous hu (hZ X)
    have hdiv : Integrable (fun x => φ x * u x * divergenceG g X x)
        (riemannianVolumeMeasure I M g) := by
      simpa only [Pi.mul_apply, mul_left_comm, mul_assoc] using
        integrable_mul_continuous hu
          (hφ.continuous.mul (divergence_g_contMDiff g X).continuous)
    have hact (x : M) : tangentSectionAction X φ x = g.inner x (Z x) (X x) := by
      rw [g.symm x (Z x) (X x)]
      exact tangentSectionAction_eq_inner_grad_g g ⟨φ, hφ⟩ X x
    have hleft_eq : (fun x => g.inner x (G x) (Y x)) =
        (fun x => φ x * g.inner x (G x) (X x)) := by
      funext x
      change g.inner x (G x) (φ x • X x) = _
      rw [map_smul, smul_eq_mul]
    have hright_eq : (fun x => u x * divergenceG g Y x) =
        (fun x => φ x * u x * divergenceG g X x +
          u x * g.inner x (Z x) (X x)) := by
      funext x
      rw [show divergenceG g Y x =
          φ x * divergenceG g X x + tangentSectionAction X φ x from
        divergence_g_smoothSmul g φ hφ X x, hact x]
      ring
    rw [hleft_eq, hright_eq, integral_add hdiv hright] at hweak
    rw [integral_congr_ae (Eventually.of_forall (hpair X)), integral_add hleft hright]
    linarith


theorem HasWeakRiemannianGradLp.smooth_mul_witness [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u φ : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u p (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    MemLp (fun x => φ x * u x) p (riemannianVolumeMeasure I M g) ∧
      HasWeakRiemannianGradLp g (fun x => φ x * u x)
        (fun x => φ x • G x + u x • gradFun (I := I) g φ x) ∧
      MemLp (fun x => Real.sqrt
        (g.inner x (φ x • G x + u x • gradFun (I := I) g φ x)
          (φ x • G x + u x • gradFun (I := I) g φ x))) p
        (riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨φ, hφ⟩
  have hφtop : MemLp φ ⊤ μ :=
    hφ.continuous.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact μ
  refine ⟨hφtop.fun_mul hu, ?_, ?_⟩
  · exact hG.smooth_mul (memLp_one_iff_integrable.mp (hu.mono_exponent hp))
      (memLp_one_iff_integrable.mp (hGn.mono_exponent hp)) hφ
  · change MemLp (fun x => Real.sqrt
      (g.inner x (φ x • G x + u x • Z x) (φ x • G x + u x • Z x))) p μ
    have hZ : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
      Real.continuous_sqrt.comp
        (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
    have hZtop : MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) ⊤ μ :=
      hZ.memLp_top_of_hasCompactSupport (isClosed_tsupport _).isCompact μ
    have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x)) μ := by
      have hmeas := hGn.aestronglyMeasurable.pow 2
      refine hmeas.congr (Eventually.of_forall fun x => ?_)
      apply Real.sq_sqrt
      by_cases hx : G x = 0
      · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
      · exact (g.pos x (G x) hx).le
    have hZself : AEStronglyMeasurable (fun x => g.inner x (Z x) (Z x)) μ :=
      (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z).aestronglyMeasurable
    have hcross : AEStronglyMeasurable (fun x => g.inner x (G x) (Z x)) μ :=
      hG.pairing_aestronglyMeasurable Z
    have hφmeas : AEStronglyMeasurable φ μ := hφ.continuous.aestronglyMeasurable
    have humeas : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
    have hself : AEStronglyMeasurable (fun x =>
        g.inner x (φ x • (G x : TangentSpace I x) + u x • Z x) (φ x • (G x : TangentSpace I x) + u x • Z x)) μ := by
      have hm := (((hφmeas.pow 2).mul hGself).add
          (((hφmeas.const_mul 2).mul humeas).mul hcross)).add
        ((humeas.pow 2).mul hZself)
      refine hm.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
        map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [g.symm x (Z x) (G x)]
      ring
    have hnorm : AEStronglyMeasurable (fun x =>
        Real.sqrt (g.inner x (φ x • (G x : TangentSpace I x) + u x • Z x)
          (φ x • (G x : TangentSpace I x) + u x • Z x))) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hself
    have hdom : MemLp (fun x =>
        ‖φ x‖ * Real.sqrt (g.inner x (G x) (G x)) +
          Real.sqrt (g.inner x (Z x) (Z x)) * ‖u x‖) p μ :=
      (hφtop.norm.fun_mul hGn).add (hZtop.fun_mul hu.norm)
    refine hdom.mono hnorm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
      (add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
    have hb := Geometry.Riemannian.sqrt_inner_add_le g x (φ x • (G x : TangentSpace I x)) (u x • Z x)
    rw [Geometry.Riemannian.sqrt_inner_smul, Geometry.Riemannian.sqrt_inner_smul] at hb
    simpa only [Real.norm_eq_abs, mul_comm] using hb


theorem MemW1pIntrinsicLp.smooth_mul [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u φ : M → ℝ} (hu : MemW1pIntrinsicLp g p u)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    MemW1pIntrinsicLp g p (fun x => φ x * u x) := by
  obtain ⟨hu, G₀, hG₀, hGn₀⟩ := hu
  let G : ∀ x : M, TangentSpace I x := fun x => G₀ x
  have hG : HasWeakRiemannianGradLp g u G := hG₀
  obtain ⟨hprod, hweak, hnorm⟩ := hG.smooth_mul_witness hp hu hGn₀ hφ
  exact ⟨hprod, _, hweak, hnorm⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakProduct.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakChartTest.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


def weightedChartTest (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hsupp : tsupport φ ⊆ (chartAt H α).source) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := by
  let T := trivializationAt E (TangentSpace I) α
  have hsupport : tsupport φ ⊆ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet] using hsupp
  have hlocal : ContMDiffOn I I.tangent ∞
      (T% fun x => (chartDensity g α x)⁻¹ • chartBasisVecFiber (I := I) α i x)
      T.baseSet :=
    ((chartDensity_contMDiffOn g α).inv₀ (fun x hx => (chartDensity_pos g α hx).ne')).smul_section
      (chartBasisVec_contMDiffOn α i)
  exact ⟨fun x => φ x • ((chartDensity g α x)⁻¹ • chartBasisVecFiber (I := I) α i x),
    hφ.contMDiffOn.smul_section_of_tsupport T.open_baseSet hsupport hlocal⟩

@[simp] theorem weightedChartTest_apply (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hsupp : tsupport φ ⊆ (chartAt H α).source) (x : M) :
    weightedChartTest g α i φ hφ hsupp x =
      (φ x / chartDensity g α x) • chartBasisVecFiber (I := I) α i x := by
  change φ x • ((chartDensity g α x)⁻¹ • chartBasisVecFiber (I := I) α i x) = _
  rw [smul_smul, div_eq_mul_inv]

theorem tsupport_weightedChartTest_subset (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hsupp : tsupport φ ⊆ (chartAt H α).source) :
    tsupport (weightedChartTest g α i φ hφ hsupp) ⊆ tsupport φ := by
  apply closure_mono
  intro x hx
  contrapose! hx
  apply Function.notMem_support.mpr
  rw [weightedChartTest_apply, Function.notMem_support.mp hx, zero_div, zero_smul]
  rfl

theorem chartCoeff_weightedChartTest (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hsupp : tsupport φ ⊆ (chartAt H α).source)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    chartCoeff α (weightedChartTest g α i φ hφ hsupp) j x =
      if j = i then φ x / chartDensity g α x else 0 := by
  classical
  have hxT : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hx
  have htriv : (trivializationAt E (TangentSpace I) α
      ⟨x, weightedChartTest g α i φ hφ hsupp x⟩).2 =
        (φ x / chartDensity g α x) • chartModelBasis E i := by
    rw [weightedChartTest_apply]
    rw [((trivializationAt E (TangentSpace I) α).linear ℝ hxT).map_smul,
      trivializationAt_chartBasisVec_snd α i hxT]
  rw [chartCoeff_def, htriv]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases hji : j = i
  · subst j
    simp
  · simp only [hji, Ne.symm hji, ite_false, mul_zero]


theorem divergence_weightedChartTest [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hsupp : tsupport φ ⊆ (chartAt H α).source)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    divergenceG g (weightedChartTest g α i φ hφ hsupp) x =
      partialDeriv i (scalarOnE (I := I) α φ) (extChartAt I α x) / chartDensity g α x := by
  classical
  rw [voss_weyl_divergence_formula g α _ hx, localDivergence_def]
  congr 1
  have hxT : extChartAt I α x ∈ (extChartAt I α).target := by
    apply (extChartAt I α).map_source
    simpa only [extChartAt_source_eq_chartAt_source] using hx
  have hcoeff (j : Fin (Module.finrank ℝ E)) :
      (fun y => chartCoeffOnE α (weightedChartTest g α i φ hφ hsupp) j y *
        chartDensityOnE g α y) =ᶠ[𝓝 (extChartAt I α x)]
          (fun y => if j = i then scalarOnE (I := I) α φ y else 0) := by
    filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hxT] with y hy
    have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
    have hyB : (extChartAt I α).symm y ∈
        (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hyM
    dsimp only [chartCoeffOnE, chartDensityOnE, scalarOnE]
    rw [chartCoeff_weightedChartTest g α i j φ hφ hsupp hyM]
    split_ifs
    · exact div_mul_cancel₀ _ (chartDensity_pos g α hyB).ne'
    · exact zero_mul _
  have hpartial (j : Fin (Module.finrank ℝ E)) :
      partialDeriv j (fun y =>
          chartCoeffOnE α (weightedChartTest g α i φ hφ hsupp) j y *
            chartDensityOnE g α y) (extChartAt I α x) =
        if j = i then partialDeriv i (scalarOnE (I := I) α φ) (extChartAt I α x) else 0 := by
    unfold partialDeriv
    rw [(hcoeff j).fderiv_eq]
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
    · simp only [hji, ite_false, fderiv_const_apply, zero_apply]
  simp_rw [hpartial]
  simp

private lemma integral_eq_chart_of_support [CompactSpace M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ}
    (hf : Integrable f (riemannianVolumeMeasure I M g))
    (hsupp : ∀ x, x ∉ (chartAt H α).source → f x = 0) :
    (∫ x, f x ∂riemannianVolumeMeasure I M g) =
      ∫ y in (extChartAt I α).target,
        chartDensityOnE g α y * f ((extChartAt I α).symm y) ∂modelHaar (E := E) := by
  have hfchart : Integrable f (chartLocalMeasure g α) := by
    have hlocal : IntegrableOn f (chartAt H α).source (chartLocalMeasure g α) := by
      change Integrable f ((chartLocalMeasure g α).restrict (chartAt H α).source)
      rw [← Chart.volume_restrict_eq g α]
      exact hf.integrableOn
    exact hlocal.integrable_of_forall_notMem_eq_zero hsupp
  rw [(Chart.chart_int_eq_global g α hfchart hsupp).2]
  exact integral_chart_ae g α f hfchart.aestronglyMeasurable


theorem HasWeakRiemannianGradLp.chart_pairing [CompactSpace M] [T2Space M] [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : Integrable u (riemannianVolumeMeasure I M g))
    (hGn : Integrable (fun x => Real.sqrt (g.inner x (G x) (G x)))
      (riemannianVolumeMeasure I M g))
    (α : M) (i : Fin (Module.finrank ℝ E)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hsupp : tsupport φ ⊆ (chartAt H α).source) :
    (∫ y in (extChartAt I α).target,
      g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
        (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) * scalarOnE (I := I) α φ y
      ∂modelHaar (E := E)) =
      -∫ y in (extChartAt I α).target,
        scalarOnE (I := I) α u y * partialDeriv i (scalarOnE (I := I) α φ) y ∂modelHaar (E := E) := by
  let X := weightedChartTest g α i φ hφ hsupp
  have hXsupport : tsupport X ⊆ (chartAt H α).source :=
    (tsupport_weightedChartTest_subset g α i φ hφ hsupp).trans hsupp
  have hleft := hG.pairing_integrable hGn X
  have hright : Integrable (fun x => u x * divergenceG g X x)
      (riemannianVolumeMeasure I M g) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (divergence_g_contMDiff g X).continuous.continuousOn
    exact hu.mul_bdd (divergence_g_contMDiff g X).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => hC x (mem_univ x))
  have hleftsupp : ∀ x, x ∉ (chartAt H α).source → g.inner x (G x) (X x) = 0 := by
    intro x hx
    have hXx : X x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hXsupport h))
    rw [hXx, map_zero]
  have hrightsupp : ∀ x, x ∉ (chartAt H α).source → u x * divergenceG g X x = 0 := by
    intro x hx
    have hdivx : divergenceG g X x = 0 := by
      apply Function.notMem_support.mp
      exact fun h => hx (hXsupport (support_divergence_g_subset g X h))
    rw [hdivx, mul_zero]
  have hweak := hG.pairing_eq X ((isClosed_tsupport _).isCompact)
  rw [integral_eq_chart_of_support g α hleft hleftsupp,
    integral_eq_chart_of_support g α hright hrightsupp] at hweak
  have hleft_eq : (∫ y in (extChartAt I α).target,
      chartDensityOnE g α y * g.inner ((extChartAt I α).symm y)
        (G ((extChartAt I α).symm y)) (X ((extChartAt I α).symm y)) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        g.inner ((extChartAt I α).symm y) (G ((extChartAt I α).symm y))
          (chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y)) * scalarOnE (I := I) α φ y
        ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyB : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source_eq_chartAt_source]
        using (extChartAt I α).map_target hy
    simp only [X, weightedChartTest_apply, map_smul, smul_eq_mul, chartDensityOnE, scalarOnE]
    rw [← mul_assoc, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne', mul_comm]
  have hright_eq : (∫ y in (extChartAt I α).target,
      chartDensityOnE g α y * (u ((extChartAt I α).symm y) *
        divergenceG g X ((extChartAt I α).symm y)) ∂modelHaar (E := E)) =
      ∫ y in (extChartAt I α).target,
        scalarOnE (I := I) α u y * partialDeriv i (scalarOnE (I := I) α φ) y ∂modelHaar (E := E) := by
    apply setIntegral_congr_fun (measurableSet_extChartAt_target (I := I) α)
    intro y hy
    have hyM : (extChartAt I α).symm y ∈ (chartAt H α).source := by
      simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target hy
    have hyB : (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      simpa only [TangentBundle.trivializationAt_baseSet] using hyM
    dsimp only
    rw [show divergenceG g X ((extChartAt I α).symm y) = _ from
      divergence_weightedChartTest g α i φ hφ hsupp hyM,
      (extChartAt I α).right_inv hy]
    dsimp only [chartDensityOnE, scalarOnE]
    rw [mul_left_comm, mul_div_cancel₀ _ (chartDensity_pos g α hyB).ne']
  rw [hleft_eq, hright_eq] at hweak
  exact hweak

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Intrinsic/WeakChartTest.lean ======
