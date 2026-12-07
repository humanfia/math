-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/DivergenceForm.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/VolumeDensity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Distribution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Viscosity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.LipschitzConvolution
import Submission.DG.Analysis.Integration.Integral.LocalIntegrationByParts
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Analysis.Integration.Measure.Family.Decomposition
import Submission.DG.Geometry.Connection.ChartBridge.Metric.InverseGram
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Analysis.Integration.Measure.VolumeDensityFamily
import Submission.DG.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import Submission.DG.Geometry.Operator.Hessian.TraceFormula
import Submission.DG.Analysis.Viscosity.Parabolic
import Submission.DG.Analysis.Integration.Lp.Lipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/DivergenceForm.lean ======
section


noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem integral_mul_add_fderiv_nonneg_of_contDiff_test
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : IsOpen Ω) {b : E → ℝ} {V : E → E}
    (hb : LocallyIntegrableOn b Ω μ) (hV : LocallyIntegrableOn V Ω μ)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∀ x, 0 ≤ ψ x) → 0 ≤ ∫ x, b x * ψ x + fderiv ℝ ψ x (V x) ∂μ)
    {φ : E → ℝ} (hφ : LocallyLipschitzOn Ω φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, b x * φ x + fderiv ℝ φ x (V x) ∂μ := by
  obtain ⟨C, hφL⟩ := hφ.exists_lipschitzWith_of_hasCompactSupport hΩ hφc hφs
  obtain ⟨K, hK, hKΩ, hφK, g, hgs, hgL, hgK, hg0, hgu, hgd⟩ :=
    hφL.exists_contDiff_nonneg_tsupport_subset_tendstoUniformly_fderiv (μ := μ) hφ0 hφc hΩ hφs
  have hbK := hb.integrableOn_compact_subset hKΩ hK
  have hVK := hV.integrableOn_compact_subset hKΩ hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hφL.continuous.continuousOn
  have hgnorm : ∀ᶠ n in atTop, ∀ x ∈ K, ‖g n x‖ ≤ max B 0 + 1 := by
    filter_upwards [(Metric.tendstoUniformly_iff.mp hgu) 1 zero_lt_one] with n hn x hx
    calc
      ‖g n x‖ ≤ ‖g n x - φ x‖ + ‖φ x‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + B := add_le_add (by simpa only [dist_eq_norm, norm_sub_rev] using (hn x).le) (hB x hx)
      _ ≤ max B 0 + 1 := by linarith [le_max_left B 0]
  have hzero {ψ : E → ℝ} (hψ : tsupport ψ ⊆ K) :
      (∫ x in K, b x * ψ x + fderiv ℝ ψ x (V x) ∂μ) =
        ∫ x, b x * ψ x + fderiv ℝ ψ x (V x) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ h)),
      fderiv_of_notMem_tsupport ℝ (fun h => hx (hψ h))]
    simp
  have hconv : Tendsto (fun n => ∫ x in K, b x * g n x + fderiv ℝ (g n) x (V x) ∂μ)
      atTop (𝓝 (∫ x in K, b x * φ x + fderiv ℝ φ x (V x) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x => ‖b x‖ * (max B 0 + 1) + (C : ℝ) * ‖V x‖)
    · filter_upwards [] with n
      exact (hbK.aestronglyMeasurable.mul (hgs n).continuous.aestronglyMeasurable).add
        ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          ((measurable_fderiv ℝ (g n)).aestronglyMeasurable.prodMk hVK.aestronglyMeasurable))
    · filter_upwards [hgnorm] with n hn
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      calc
        ‖b x * g n x + fderiv ℝ (g n) x (V x)‖ ≤
            ‖b x * g n x‖ + ‖fderiv ℝ (g n) x (V x)‖ := norm_add_le _ _
        _ ≤ ‖b x‖ * (max B 0 + 1) + (C : ℝ) * ‖V x‖ := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (hn x hx) (norm_nonneg _))
            (((fderiv ℝ (g n) x).le_opNorm (V x)).trans
              (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hgL n)) (norm_nonneg _)))
    · exact (hbK.norm.mul_const _).add (hVK.norm.const_mul _)
    · filter_upwards [ae_restrict_of_ae hgd] with x hx
      exact ((hgu.tendsto_at x).const_mul (b x)).add
        (((ContinuousLinearMap.apply ℝ ℝ (V x)).continuous.tendsto _).comp hx)
  rw [← hzero hφK]
  apply ge_of_tendsto hconv
  filter_upwards [] with n
  rw [hzero (hgK n)]
  exact hweak (g n) (hgs n) (hK.of_isClosed_subset (isClosed_tsupport (g n)) (hgK n))
    ((hgK n).trans hKΩ) (hg0 n)

theorem sum_integral_mul_fderiv_nonneg_of_contDiff_test
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Fintype ι]
    {Ω : Set E} (hΩ : IsOpen Ω) {b : ι → E → ℝ}
    (hb : ∀ i, LocallyIntegrableOn (b i) Ω μ) (v : ι → E)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∀ x, 0 ≤ ψ x) → 0 ≤ ∑ i, ∫ x, b i x * fderiv ℝ ψ x (v i) ∂μ)
    {φ : E → ℝ} (hφ : LocallyLipschitzOn Ω φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∑ i, ∫ x, b i x * fderiv ℝ φ x (v i) ∂μ := by
  let V : E → E := fun x => ∑ i, b i x • v i
  have hV : LocallyIntegrableOn V Ω μ := by
    apply (locallyIntegrableOn_iff hΩ.isLocallyClosed).mpr
    intro K hKΩ hK
    exact integrable_finsetSum Finset.univ fun i _ =>
      ((hb i).integrableOn_compact_subset hKΩ hK).smul_const (v i)
  have heq {ψ : E → ℝ} (hψ : LocallyLipschitzOn Ω ψ)
      (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
      (∫ x, fderiv ℝ ψ x (V x) ∂μ) = ∑ i, ∫ x, b i x * fderiv ℝ ψ x (v i) ∂μ := by
    simp only [V, map_sum, map_smul, smul_eq_mul]
    exact integral_finsetSum Finset.univ fun i _ =>
      (hb i).integrable_mul_fderiv_of_hasCompactSupport hΩ hψ hψc hψs (v i)
  have h := integral_mul_add_fderiv_nonneg_of_contDiff_test hΩ
    (b := fun _ => 0) (continuousOn_const.locallyIntegrableOn hΩ.measurableSet) hV
    (fun ψ hψ hψc hψs hψ0 => by
      simp only [zero_mul, zero_add]
      rw [heq (hψ.of_le (by norm_num)).locallyLipschitz.locallyLipschitzOn hψc hψs]
      exact hweak ψ hψ hψc hψs hψ0) hφ hφc hφs hφ0
  simpa only [zero_mul, zero_add, heq hφ hφc hφs] using h

private theorem integral_mul_fderiv_eq_neg_lineDeriv_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u ψ : E → ℝ} {Ω : Set E} (hu : LocallyLipschitzOn Ω u)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (v : E) :
    (∫ x, u x * fderiv ℝ ψ x v ∂μ) = -∫ x, lineDeriv ℝ u x v * ψ x ∂μ := by
  have h := integral_mul_fderiv_eq_neg_lineDeriv_mul_of_locallyLipschitzOn (μ := μ) hu hψ hψc hψs v
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h
  · exact h
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := ψ) (fun h => hx (hψs h)), mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hψs h)), zero_apply, mul_zero]

theorem integral_second_order_adjoint_eq_divergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype ι] [Fintype κ] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u)
    {A : ι → κ → E → ℝ} {b : κ → E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (A i j) Ω)
    (v : ι → E) (w : κ → E)
    (hdiv : ∀ x ∈ Ω, ∀ j, (∑ i, fderiv ℝ (A i j) x (v i)) + b j x = 0)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    -(∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y))
      x (w j) (v i) ∂μ) -
      (∑ j, ∫ x, u x * fderiv ℝ (fun y => b j y * φ y) x (w j) ∂μ) =
        ∑ i, ∑ j, ∫ x, A i j x * lineDeriv ℝ u x (w j) * fderiv ℝ φ x (v i) ∂μ := by
  have htestA (i : ι) (j : κ) : ContDiff ℝ 2 (fun x => A i j x * φ x) :=
    ((hA i j).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  let ψ : ι → κ → E → ℝ := fun i j x => fderiv ℝ (fun y => A i j y * φ y) x (v i)
  have hψ (i : ι) (j : κ) : ContDiff ℝ 1 (ψ i j) :=
    ((htestA i j).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hψc (i : ι) (j : κ) : HasCompactSupport (ψ i j) := hφc.mul_left.fderiv_apply ℝ (v i)
  have hψs (i : ι) (j : κ) : tsupport (ψ i j) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ (v i)).trans (tsupport_mul_subset_right.trans hφs)
  have hb (j : κ) : ContDiffOn ℝ 1 (b j) Ω := by
    have h : ContDiffOn ℝ 1 (fun x => -(∑ i, fderiv ℝ (A i j) x (v i))) Ω :=
      (ContDiffOn.sum fun i _ => ((hA i j).fderiv_of_isOpen hΩ (by norm_num)).clm_apply
        contDiffOn_const).neg
    apply h.congr
    intro x hx
    linarith only [hdiv x hx j]
  have htestb (j : κ) : ContDiff ℝ 1 (fun x => b j x * φ x) :=
    ((hb j).mul (hφ.of_le (by norm_num)).contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)
  have hsecond (i : ι) (j : κ) :
      (∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y)) x (w j) (v i) ∂μ) =
        -∫ x, lineDeriv ℝ u x (w j) * ψ i j x ∂μ := by
    have h := integral_mul_fderiv_eq_neg_lineDeriv_mul (μ := μ) hu (hψ i j) (hψc i j) (hψs i j) (w j)
    have hd (x : E) : fderiv ℝ (ψ i j) x (w j) =
        fderiv ℝ (fderiv ℝ (fun y => A i j y * φ y)) x (w j) (v i) := by
      rw [fderiv_clm_apply (((htestA i j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
        (differentiableAt_const (v i))]
      simp
    simpa only [hd] using h
  have hfirst (j : κ) : (∫ x, u x * fderiv ℝ (fun y => b j y * φ y) x (w j) ∂μ) =
      -∫ x, lineDeriv ℝ u x (w j) * (b j x * φ x) ∂μ :=
    integral_mul_fderiv_eq_neg_lineDeriv_mul hu (htestb j) hφc.mul_left
      (tsupport_mul_subset_right.trans hφs) (w j)
  have hψint (i : ι) (j : κ) : Integrable (fun x => lineDeriv ℝ u x (w j) * ψ i j x) μ :=
    hu.integrable_lineDeriv_mul_of_hasCompactSupport (hψ i j).continuous (hψc i j) (hψs i j) (w j)
  have hbint (j : κ) : Integrable (fun x => lineDeriv ℝ u x (w j) * (b j x * φ x)) μ :=
    hu.integrable_lineDeriv_mul_of_hasCompactSupport (htestb j).continuous hφc.mul_left
      (tsupport_mul_subset_right.trans hφs) (w j)
  have hfluxc (i : ι) (j : κ) : Continuous (fun x => A i j x * fderiv ℝ φ x (v i)) :=
    ((hA i j).continuousOn.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply
      continuous_const).continuousOn).continuous_of_tsupport_subset hΩ
        (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (v i)).trans hφs))
  have hfluxint (i : ι) (j : κ) :
      Integrable (fun x => lineDeriv ℝ u x (w j) * (A i j x * fderiv ℝ φ x (v i))) μ :=
    hu.integrable_lineDeriv_mul_of_hasCompactSupport (hfluxc i j)
      (hφc.fderiv_apply ℝ (v i)).mul_left
      (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ (v i)).trans hφs)) (w j)
  have hcancel (x : E) (j : κ) :
      (∑ i, ψ i j x) + b j x * φ x = ∑ i, A i j x * fderiv ℝ φ x (v i) := by
    by_cases hx : x ∈ Ω
    · have hexp (i : ι) : ψ i j x = fderiv ℝ (A i j) x (v i) * φ x +
          A i j x * fderiv ℝ φ x (v i) := by
        dsimp only [ψ]
        rw [fderiv_fun_mul (((hA i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
          (hφ.differentiable (by norm_num) x)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h := hdiv x hx j
      linear_combination φ x * h
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
      have hdz : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hx (hφs h))
      have hψz (i : ι) : ψ i j x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψs i j h))
      simp only [hψz, Finset.sum_const_zero, hz, hdz, zero_apply, mul_zero, add_zero]
  simp_rw [hsecond, hfirst, Finset.sum_neg_distrib, neg_neg, sub_neg_eq_add]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib, Finset.sum_comm (f := fun i j =>
    ∫ x, A i j x * lineDeriv ℝ u x (w j) * fderiv ℝ φ x (v i) ∂μ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← integral_finsetSum Finset.univ (fun i _ => hψint i j),
    ← integral_add (integrable_finsetSum Finset.univ (fun i _ => hψint i j)) (hbint j)]
  calc
    _ = ∫ x, ∑ i, lineDeriv ℝ u x (w j) * (A i j x * fderiv ℝ φ x (v i)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [← Finset.mul_sum, ← mul_add, hcancel]
    _ = ∑ i, ∫ x, lineDeriv ℝ u x (w j) * (A i j x * fderiv ℝ φ x (v i)) ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => hfluxint i j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ext x
      ring

theorem integral_weighted_parabolic_adjoint_eq_divergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype ι] [Fintype κ] {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u)
    {A : ι → κ → E → ℝ} {b : κ → E → ℝ} {ρ c : E → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun x => A i j x * ρ x) Ω)
    (hρ : ContDiffOn ℝ 1 ρ Ω) (v : ι → E) (w : κ → E) (t : E)
    (hdiv : ∀ x ∈ Ω, ∀ j, (∑ i, fderiv ℝ (fun y => A i j y * ρ y) x (v i)) + b j x * ρ x = 0)
    (ht : ∀ x ∈ Ω, fderiv ℝ ρ x t = c x * ρ x)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    -(∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y)))
      x (w j) (v i) ∂μ) - (∫ x, u x * fderiv ℝ (fun y => ρ y * φ y) x t ∂μ) -
      (∑ j, ∫ x, u x * fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j) ∂μ) +
      (∫ x, c x * u x * (ρ x * φ x) ∂μ) =
        (∑ i, ∑ j, ∫ x, (A i j x * ρ x) * lineDeriv ℝ u x (w j) * fderiv ℝ φ x (v i) ∂μ) -
          ∫ x, ρ x * u x * fderiv ℝ φ x t ∂μ := by
  have hs := integral_second_order_adjoint_eq_divergence (μ := μ) hΩ hu hA v w hdiv hφ hφc hφs
  simp only [mul_assoc] at hs
  have hdρ : ContinuousOn (fun x => fderiv ℝ ρ x t) Ω :=
    (hρ.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hi₁ : Integrable (fun x => ρ x * u x * fderiv ℝ φ x t) μ :=
    (((hρ.continuousOn.mul hu.continuousOn).mul
      ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn).continuous_of_tsupport_subset
      hΩ (tsupport_mul_subset_right.trans ((tsupport_fderiv_apply_subset ℝ t).trans hφs))).integrable_of_hasCompactSupport
        (hφc.fderiv_apply ℝ t).mul_left
  have hi₂ : Integrable (fun x => u x * fderiv ℝ ρ x t * φ x) μ :=
    (((hu.continuousOn.mul hdρ).mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left
  have hpotential (x : E) : c x * u x * (ρ x * φ x) = u x * fderiv ℝ ρ x t * φ x := by
    by_cases hx : x ∈ Ω
    · rw [ht x hx]
      ring
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφs h))]
      ring
  have hproduct (x : E) : u x * fderiv ℝ (fun y => ρ y * φ y) x t =
      ρ x * u x * fderiv ℝ φ x t + u x * fderiv ℝ ρ x t * φ x := by
    by_cases hx : x ∈ Ω
    · rw [fderiv_fun_mul ((hρ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
        (hφ.differentiable (by norm_num) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hx ((tsupport_mul_subset_right.trans hφs) h)),
        fderiv_of_notMem_tsupport ℝ (fun h => hx (hφs h)),
        image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφs h))]
      simp
  have htime : (∫ x, u x * fderiv ℝ (fun y => ρ y * φ y) x t ∂μ) =
      (∫ x, ρ x * u x * fderiv ℝ φ x t ∂μ) + ∫ x, c x * u x * (ρ x * φ x) ∂μ := by
    simp_rw [hproduct, hpotential]
    exact integral_add hi₁ hi₂
  have hs' :
      -(∑ i, ∑ j, ∫ x, u x * fderiv ℝ (fderiv ℝ (fun y => A i j y * (ρ y * φ y)))
        x (w j) (v i) ∂μ) -
        (∑ j, ∫ x, u x * fderiv ℝ (fun y => b j y * (ρ y * φ y)) x (w j) ∂μ) =
          ∑ i, ∑ j, ∫ x, (A i j x * ρ x) * lineDeriv ℝ u x (w j) * fderiv ℝ φ x (v i) ∂μ := by
    simpa only [mul_assoc] using hs
  linarith only [hs', htime]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/DivergenceForm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/VolumeDensity.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem hasDerivAt_chartDensity_of_isSolutionOn
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular) (a : M) {x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I) a).baseSet) :
    HasDerivAt (fun s => chartDensity (S.base.metric s) a x)
      (-S.scalar t x * chartDensity (S.base.metric t) a x) t := by
  classical
  let G := chartGramMatrix (S.base.metric t) a x
  let B : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun i j => S.ricciAt t x (vec2 (chartBasisVecFiber (I := I) a i x) (chartBasisVecFiber (I := I) a j x))
  have hentries (i j : Fin (Module.finrank ℝ E)) :
      HasDerivAt (fun s => chartGramMatrixFamily S.base.metric a x s i j) ((-2 : ℝ) * B i j) t :=
    metricDerivAt S hS ⟨t, ht⟩ x (chartBasisVecFiber (I := I) a i x) (chartBasisVecFiber (I := I) a j x)
  have hd := hasDerivAt_chartDensityFamily_eq_half_trace_inv_mul S.base.metric a t hx
    (fun i j => (-2 : ℝ) * B i j) hentries
  have hscalar : S.scalar t x = ∑ i, ∑ j, G⁻¹ i j * B i j := by
    rw [S.scalar_eq_metricTrace]
    have h := metricTracePair0SAt_eq_sum_basis (S.base.metric t) (chartBasisFamily (I := I) a hx)
      (fun i j => chartInvGramMatrix (S.base.metric t) a x i j)
      (chartInvGram_inverse (S.base.metric t) a hx) (S.ricciAt t x)
    simpa only [chartBasisFamily_apply, chartInvGramMatrix, G, B, SolutionOn.family] using h
  have hsym (i j : Fin (Module.finrank ℝ E)) : G⁻¹ j i = G⁻¹ i j := by
    have h := (chartGramMatrix_isHermitian (S.base.metric t) a x).inv.apply i j
    simpa only [star_trivial] using h
  have htrace : Matrix.trace (G⁻¹ * Matrix.of (fun i j => (-2 : ℝ) * B i j)) = (-2 : ℝ) * S.scalar t x := by
    rw [hscalar, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    simp_rw [hsym]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change HasDerivAt (fun s => chartDensity (S.base.metric s) a x)
    ((1 / 2) * Matrix.trace (G⁻¹ * Matrix.of (fun i j => (-2 : ℝ) * B i j)) * chartDensity (S.base.metric t) a x) t at hd
  rw [htrace] at hd
  convert hd using 1
  ring

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Evolution/VolumeDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Distribution.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

open Bundle Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem integral_conjugate_heat_adjoint_eq_divergence_in_chart
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hreg : ∀ s ∈ J, T - s ∈ D.regular)
    (a : M) {μ : Measure (ℝ × E)} [μ.IsAddHaarMeasure]
    {u : ℝ × E → ℝ} (hu : LocallyLipschitzOn (J ×ˢ interior (extChartAt I a).target) u)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ J ×ˢ interior (extChartAt I a).target) :
    let ρ := fun p : ℝ × E => chartDensityOnE (S.base.metric (T - p.1)) a p.2
    let A := fun p : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (S.base.metric (T - p.1)) a i j p.2
    let beta := fun p : ℝ × E => fun k : Fin (Module.finrank ℝ E) =>
      ∑ i, ∑ j, A p i j * chartChristoffel (S.base.metric (T - p.1)) a i j k p.2;
    -(∑ i, ∑ j, ∫ p, u p * fderiv ℝ (fderiv ℝ (fun q => A q i j * (ρ q * φ q)))
      p (0, chartModelBasis E j) (0, chartModelBasis E i) ∂μ) -
      (∫ p, u p * fderiv ℝ (fun q => ρ q * φ q) p (1, 0) ∂μ) -
      (∑ j, ∫ p, u p * fderiv ℝ (fun q => beta q j * (ρ q * φ q)) p (0, chartModelBasis E j) ∂μ) +
      (∫ p, S.scalar (T - p.1) ((extChartAt I a).symm p.2) * u p * (ρ p * φ p) ∂μ) =
        (∑ i, ∑ j, ∫ p, (A p i j * ρ p) * lineDeriv ℝ u p (0, chartModelBasis E j) *
          fderiv ℝ φ p (0, chartModelBasis E i) ∂μ) -
          ∫ p, ρ p * u p * fderiv ℝ φ p (1, 0) ∂μ := by
  intro ρ A beta
  let Ω := J ×ˢ interior (extChartAt I a).target
  have hΩ : IsOpen Ω := hJ.prod isOpen_interior
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × E => (T - p.1, p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo (fun p : ℝ × E => (T - p.1, p.2)) Ω
      (D.regular ×ˢ interior (extChartAt I a).target) := fun p hp => ⟨hreg p.1 hp.1, hp.2⟩
  have hρ : ContDiffOn ℝ ∞ ρ Ω := by
    have h := chartDensityOnE_family_contDiffOn hS.smoothMetric Subset.rfl a
    have hh := h.comp (s := Ω) hmap.contDiffOn (fun p hp => ⟨hreg p.1 hp.1, interior_subset hp.2⟩)
    exact hh
  have hA (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω := by
    have h := MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) (M := M)
      (D := D) (g_fam := S.base.metric) hS.smoothMetric Subset.rfl a i j
    have hh := h.comp hmap.contDiffOn hm
    exact hh
  have hρpos (p : ℝ × E) (hp : p ∈ Ω) : 0 < ρ p :=
    chartDensity_pos (S.base.metric (T - p.1)) a
      (extChartAt_symm_mem_trivializationAt_baseSet a (interior_subset hp.2))
  have ht (p : ℝ × E) (hp : p ∈ Ω) :
      fderiv ℝ ρ p (1, 0) = S.scalar (T - p.1) ((extChartAt I a).symm p.2) * ρ p := by
    have h₁ := hasDerivAt_chartDensity_of_isSolutionOn S hS (hreg p.1 hp.1) a
      (extChartAt_symm_mem_trivializationAt_baseSet a (interior_subset hp.2))
    have h₂ := h₁.comp p.1 ((hasDerivAt_id p.1).const_sub T)
    have h₃ := ((hρ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
    have h := h₃.unique h₂
    simpa only [neg_mul, neg_neg, mul_neg_one, ρ, chartDensityOnE] using h
  have hdiv (p : ℝ × E) (hp : p ∈ Ω) (j : Fin (Module.finrank ℝ E)) :
      (∑ i, fderiv ℝ (fun q => A q i j * ρ q) p (0, chartModelBasis E i)) + beta p j * ρ p = 0 := by
    have heq (i : Fin (Module.finrank ℝ E)) :
        fderiv ℝ (fun q => A q i j * ρ q) p (0, chartModelBasis E i) =
          partialDeriv i (fun y => chartDensityOnE (S.base.metric (T - p.1)) a y *
            chartInvGramOnE (S.base.metric (T - p.1)) a j i y) p.2 := by
      have hf := (((hA i j).mul hρ).contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
      have hc := hf.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      have hfun : (fun y => A (p.1, y) i j * ρ (p.1, y)) =
          (fun y => chartDensityOnE (S.base.metric (T - p.1)) a y *
            chartInvGramOnE (S.base.metric (T - p.1)) a j i y) := by
        funext y
        dsimp only [A, ρ]
        rw [chartInvGramOnE_symm (S.base.metric (T - p.1)) a i j y, mul_comm]
      have h := congrArg (fun L : E →L[ℝ] ℝ => L (chartModelBasis E i)) hc.fderiv
      simp only [Function.comp_def, id_eq] at h
      rw [hfun] at h
      simpa only [partialDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply] using h.symm
    simp_rw [heq]
    have h := chartContractedChristoffel_holds (S.base.metric (T - p.1)) a p.2 j hp.2
    change beta p j = -(1 / ρ p) *
      ∑ i, partialDeriv i (fun y => chartDensityOnE (S.base.metric (T - p.1)) a y *
        chartInvGramOnE (S.base.metric (T - p.1)) a j i y) p.2 at h
    have hn := (hρpos p hp).ne'
    field_simp [hn] at h
    linarith only [h]
  exact Analysis.integral_weighted_parabolic_adjoint_eq_divergence (μ := μ) hΩ hu
    (fun i j => ((hA i j).mul hρ).of_le (WithTop.coe_le_coe.mpr le_top))
    (hρ.of_le (by norm_num)) (fun i => (0, chartModelBasis E i))
    (fun j => (0, chartModelBasis E j)) (1, 0) hdiv ht hφ hφc hφs

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Distribution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Viscosity.lean ======
section


noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem conjugate_heat_distribution_le_in_chart_of_upper_tests
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hreg : ∀ t ∈ J, T - t ∈ D.regular)
    (a : M) {u : ℝ × E → ℝ}
    (hu : LocallyLipschitzOn (J ×ˢ interior (extChartAt I a).target) u)
    (htests : ∀ z ∈ J ×ˢ interior (extChartAt I a).target,
      ∀ phi : ℝ × E → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (S.base.metric (T - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (S.base.metric (T - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        S.scalar (T - z.1) ((extChartAt I a).symm z.2) * u z ≤ 0)
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ J ×ˢ interior (extChartAt I a).target) (hφ0 : ∀ x, 0 ≤ φ x) :
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (S.base.metric (T - w.1)) a i j w.2
    let beta := fun w : ℝ × E => fun k : Fin (Module.finrank ℝ E) =>
      ∑ i, ∑ j, A w i j * chartChristoffel (S.base.metric (T - w.1)) a i j k w.2;
    -(∑ i, ∑ j, ∫ w, u w * fderiv ℝ (fderiv ℝ (fun z => A z i j * φ z))
        w (0, chartModelBasis E j) (0, chartModelBasis E i) ∂μ) -
      (∫ w, u w * fderiv ℝ φ w (1, 0) ∂μ) -
      (∑ k, ∫ w, u w * fderiv ℝ (fun z => beta z k * φ z) w (0, chartModelBasis E k) ∂μ) +
      (∫ w, (S.scalar (T - w.1) ((extChartAt I a).symm w.2) * u w) * φ w ∂μ) ≤ 0 := by
  classical
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun w i j => chartInvGramOnE (I := I) (S.base.metric (T - w.1)) a i j w.2
  let Gamma := fun w : ℝ × E => fun i j k : Fin (Module.finrank ℝ E) =>
    chartChristoffel (I := I) (S.base.metric (T - w.1)) a i j k w.2
  let beta := fun w : ℝ × E => fun k : Fin (Module.finrank ℝ E) =>
    ∑ i, ∑ j, A w i j * Gamma w i j k
  let e := chartModelBasis E
  let b := fun w : ℝ × E => e.equivFunL.symm (beta w)
  let c := fun w : ℝ × E => S.scalar (T - w.1) ((extChartAt I a).symm w.2)
  let Ω := J ×ˢ interior (extChartAt I a).target
  have hΩ : IsOpen Ω := hJ.prod isOpen_interior
  have hmap : ContDiff ℝ ∞ (fun w : ℝ × E => (T - w.1, w.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun w : ℝ × E => (T - w.1, w.2)) Ω
      (D.regular ×ˢ interior (extChartAt I a).target) := by
    intro w hw
    exact ⟨hreg w.1 hw.1, hw.2⟩
  have hAc (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => A w i j) Ω := by
    have h := MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) (M := M)
      (D := D) (g_fam := S.base.metric) hS.smoothMetric
      (J := D.regular) Subset.rfl a i j
    have hh := h.comp hmap.contDiffOn hmaps
    exact hh
  have hGc (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => Gamma w i j k) Ω := by
    have h := MetricFamilySmoothOn.chartChristoffelOnE_contDiffOn (I := I) (M := M)
      (D := D) (g_fam := S.base.metric) hS.smoothMetric
      (J := D.regular) Subset.rfl D.regular_isOpen.uniqueDiffOn a i j k
    have hh := h.comp hmap.contDiffOn hmaps
    exact hh
  have hcc : ContDiffOn ℝ ∞ c Ω := by
    have h := (chartScalFun_smooth S hS a).comp hmap.contDiffOn hmaps
    exact h
  have hbetac (k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => beta w k) Ω :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hAc i j).mul (hGc i j k)
  have hb : ContDiffOn ℝ ∞ b Ω :=
    e.equivFunL.symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hbetac)
  have hbrepr (w : ℝ × E) (k : Fin (Module.finrank ℝ E)) : e.repr (b w) k = beta w k := by
    change e.equivFun (e.equivFun.symm (beta w)) k = _
    rw [e.equivFun.apply_symm_apply]
  have hbexpand (w : ℝ × E) : ((0 : ℝ), b w) = ∑ k, beta w k • (0, e k) := by
    change (0, e.equivFun.symm (beta w)) = _
    rw [Module.Basis.equivFun_symm_apply]
    ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero]
  have hop (w : ℝ × E) (D : (ℝ × E) →L[ℝ] ℝ) :
      D (1, b w) = D (1, 0) + ∑ i, ∑ j, A w i j * ∑ k, Gamma w i j k * D (0, e k) := by
    have hsplit : D (1, b w) = D (1, 0) + D (0, b w) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit, hbexpand, map_sum]
    simp only [map_smul, smul_eq_mul, beta, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have h := Analysis.Viscosity.parabolic_distribution_le_of_upper_tests_of_locallyLipschitzOn
    (μ := μ) e hΩ hu ((contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr (hAc i)).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun w hw => chartInvGramOnE_posDef (S.base.metric (T - w.1)) a (interior_subset hw.2))
    (hb.of_le (by norm_num)) ((hcc.of_le (by norm_num)).locallyLipschitzOn_of_isOpen hΩ)
    (r := fun _ => 0) (LipschitzWith.const (0 : ℝ)).locallyLipschitz.locallyLipschitzOn
    (fun w hw ψ hψ hm => ?_) hφ hφc hφs hφ0
  · simp only [hbrepr, sub_zero] at h
    exact h
  · have hupper := htests w hw ψ (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt hm
    change fderiv ℝ ψ w (1, 0) -
      (∑ i, ∑ j, A w i j * (fderiv ℝ (fderiv ℝ ψ) w (0, e i) (0, e j) -
        ∑ k, Gamma w i j k * fderiv ℝ ψ w (0, e k))) + c w * u w ≤ 0 at hupper
    rw [hop]
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hupper
    linarith only [hupper]

private theorem conjugate_heat_weak_le_in_chart_of_upper_tests_of_contDiff
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hreg : ∀ t ∈ J, T - t ∈ D.regular)
    (a : M) {u : ℝ × E → ℝ}
    (hu : LocallyLipschitzOn (J ×ˢ interior (extChartAt I a).target) u)
    (htests : ∀ z ∈ J ×ˢ interior (extChartAt I a).target,
      ∀ phi : ℝ × E → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (S.base.metric (T - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (S.base.metric (T - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        S.scalar (T - z.1) ((extChartAt I a).symm z.2) * u z ≤ 0)
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ J ×ˢ interior (extChartAt I a).target) (hφ0 : ∀ x, 0 ≤ φ x) :
    let ρ := fun w : ℝ × E => chartDensityOnE (S.base.metric (T - w.1)) a w.2
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (S.base.metric (T - w.1)) a i j w.2;
    (∑ i, ∑ j, ∫ w, (A w i j * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E j) *
      fderiv ℝ φ w (0, chartModelBasis E i) ∂μ) ≤
        ∫ w, ρ w * u w * fderiv ℝ φ w (1, 0) ∂μ := by
  intro ρ A
  let Ω := J ×ˢ interior (extChartAt I a).target
  have hΩ : IsOpen Ω := hJ.prod isOpen_interior
  have hρ : ContDiffOn ℝ ∞ ρ Ω := by
    have h := chartDensityOnE_family_contDiffOn hS.smoothMetric Subset.rfl a
    have hm : ContDiff ℝ ∞ (fun w : ℝ × E => (T - w.1, w.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hh := h.comp (s := Ω) hm.contDiffOn
      (fun w hw => ⟨hreg w.1 hw.1, interior_subset hw.2⟩)
    exact hh
  have hψ : ContDiff ℝ 2 (fun w => ρ w * φ w) :=
    (((hρ.of_le (WithTop.coe_le_coe.mpr le_top)).mul hφ.contDiffOn).contDiff_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs))
  have hψ0 (w : ℝ × E) : 0 ≤ ρ w * φ w :=
    mul_nonneg (Real.sqrt_nonneg _) (hφ0 w)
  have hdist := conjugate_heat_distribution_le_in_chart_of_upper_tests S hS T hJ hreg a
    hu htests μ hψ hφc.mul_left (tsupport_mul_subset_right.trans hφs) hψ0
  have hid := integral_conjugate_heat_adjoint_eq_divergence_in_chart S hS
    T hJ hreg a (μ := μ) hu hφ hφc hφs
  dsimp only [ρ] at hdist hid
  rw [hid] at hdist
  exact sub_nonpos.mp hdist

theorem conjugate_heat_weak_le_in_chart_of_upper_tests
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hreg : ∀ t ∈ J, T - t ∈ D.regular)
    (a : M) {u : ℝ × E → ℝ}
    (hu : LocallyLipschitzOn (J ×ˢ interior (extChartAt I a).target) u)
    (htests : ∀ z ∈ J ×ˢ interior (extChartAt I a).target,
      ∀ phi : ℝ × E → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (S.base.metric (T - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (S.base.metric (T - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        S.scalar (T - z.1) ((extChartAt I a).symm z.2) * u z ≤ 0)
    (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : LocallyLipschitzOn (J ×ˢ interior (extChartAt I a).target) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ J ×ˢ interior (extChartAt I a).target) (hφ0 : ∀ x, 0 ≤ φ x) :
    let ρ := fun w : ℝ × E => chartDensityOnE (S.base.metric (T - w.1)) a w.2
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (S.base.metric (T - w.1)) a i j w.2;
    (∑ i, ∑ j, ∫ w, (A w i j * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E j) *
      fderiv ℝ φ w (0, chartModelBasis E i) ∂μ) ≤
        ∫ w, ρ w * u w * fderiv ℝ φ w (1, 0) ∂μ := by
  intro ρ A
  let Ω := J ×ˢ interior (extChartAt I a).target
  have hΩ : IsOpen Ω := hJ.prod isOpen_interior
  have hρ : ContDiffOn ℝ ∞ ρ Ω := by
    have h := chartDensityOnE_family_contDiffOn hS.smoothMetric Subset.rfl a
    have hm : ContDiff ℝ ∞ (fun w : ℝ × E => (T - w.1, w.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hh := h.comp (s := Ω) hm.contDiffOn
      (fun w hw => ⟨hreg w.1 hw.1, interior_subset hw.2⟩)
    exact hh
  have hmap : ContDiff ℝ ∞ (fun w : ℝ × E => (T - w.1, w.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  have hmaps : MapsTo (fun w : ℝ × E => (T - w.1, w.2)) Ω
      (D.regular ×ˢ interior (extChartAt I a).target) := by
    intro w hw
    exact ⟨hreg w.1 hw.1, hw.2⟩
  have hAc (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (fun w => A w i j) Ω := by
    have h := MetricFamilySmoothOn.chartInvGramOnE_contDiffOn (I := I) (M := M)
      (D := D) (g_fam := S.base.metric) hS.smoothMetric
      (J := D.regular) Subset.rfl a i j
    have hh := h.comp hmap.contDiffOn hmaps
    exact hh
  have hdu (j : Fin (Module.finrank ℝ E)) :
      LocallyIntegrableOn (fun w => lineDeriv ℝ u w (0, chartModelBasis E j)) Ω μ := by
    apply (locallyIntegrableOn_iff hΩ.isLocallyClosed).mpr
    intro K hKΩ hK
    exact memLp_one_iff_integrable.mp
      (hu.memLp_lineDeriv_of_isCompact hΩ hK hKΩ hK.measure_ne_top (0, chartModelBasis E j) 1)
  let b : Option (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) → (ℝ × E) → ℝ
    | none => fun w => ρ w * u w
    | some ij => fun w => -((A w ij.1 ij.2 * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E ij.2))
  let v : Option (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) → ℝ × E
    | none => (1, 0)
    | some ij => (0, chartModelBasis E ij.1)
  have hb (i) : LocallyIntegrableOn (b i) Ω μ := by
    cases i with
    | none => exact (hρ.continuousOn.mul hu.continuousOn).locallyIntegrableOn hΩ.measurableSet
    | some ij => exact ((hdu ij.2).continuousOn_mul
        ((hAc ij.1 ij.2).continuousOn.mul hρ.continuousOn) hΩ.isLocallyClosed).neg
  have hsum (ψ : ℝ × E → ℝ) :
      (∑ i, ∫ w, b i w * fderiv ℝ ψ w (v i) ∂μ) =
        (∫ w, ρ w * u w * fderiv ℝ ψ w (1, 0) ∂μ) -
          ∑ i, ∑ j, ∫ w, (A w i j * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E j) *
            fderiv ℝ ψ w (0, chartModelBasis E i) ∂μ := by
    simp only [Fintype.sum_option, Fintype.sum_prod_type, b, v, neg_mul,
      integral_neg, Finset.sum_neg_distrib]
    ring
  have h := Analysis.sum_integral_mul_fderiv_nonneg_of_contDiff_test hΩ hb v
    (fun ψ hψ hψc hψs hψ0 => by
      rw [hsum]
      exact sub_nonneg.mpr (conjugate_heat_weak_le_in_chart_of_upper_tests_of_contDiff
        S hS T hJ hreg a hu htests μ
        (hψ.of_le (WithTop.coe_le_coe.mpr le_top)) hψc hψs hψ0)) hφ hφc hφs hφ0
  rw [hsum] at h
  exact sub_nonneg.mp h

end DifferentialGeometry.PDE.RicciFlow.Entropy
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Entropy/ConjugateHeat/Viscosity.lean ======
