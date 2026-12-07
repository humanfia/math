import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartStokes
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.CurveFrames
import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.ChartTurning

open Set Filter Bundle CovariantDerivative LeanEval.Geometry.SphereTheorem MeasureTheory
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma diskBoundary_chords_ne {M : Type*} {F : ℝ × ℝ → M}
    (hi : InjOn F parameterDisk) (t ε : ℝ) (hε : ε ∈ Ioc (0 : ℝ) Real.pi) :
    F (Real.cos (t + ε), Real.sin (t + ε)) ≠ F (Real.cos t, Real.sin t) := by
  intro h
  have he := hi (by simp [parameterDisk, Real.cos_sq_add_sin_sq])
    (by simp [parameterDisk, Real.cos_sq_add_sin_sq]) h
  have hc : circleMap 0 1 (t + ε) = circleMap 0 1 t := by
    apply Complex.ext
    · simpa only [circleMap_zero_re, one_mul] using congrArg Prod.fst he
    · simpa only [circleMap_zero_im, one_mul] using congrArg Prod.snd he
  have hd : |t + ε - t| < 2 * Real.pi := by
    rw [add_sub_cancel_left, abs_of_pos hε.1]
    linarith [Real.pi_pos, hε.2]
  have ht := eq_of_circleMap_eq (by norm_num : (1 : ℝ) ≠ 0) hd hc
  linarith [hε.1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable (φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) I (ℝ × ℝ) M ∞)

noncomputable def partialChartRotation (x : M) : TangentSpace I x :=
  -(φ.symm x).2 • partialChartField φ (1, 0) x +
    (φ.symm x).1 • partialChartField φ (0, 1) x

theorem contMDiffOn_partialChartRotation :
    ContMDiffOn I I.tangent ∞ (fun x => TotalSpace.mk' E x (partialChartRotation φ x)) φ.target := by
  have h1 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (φ.symm x).1) φ.target :=
    contDiff_fst.contMDiff.comp_contMDiffOn φ.symm.contMDiffOn
  have h2 : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => (φ.symm x).2) φ.target :=
    contDiff_snd.contMDiff.comp_contMDiffOn φ.symm.contMDiffOn
  exact (h2.neg.smul_section (contMDiffOn_partialChartField φ (1, 0))).add_section
    (h1.smul_section (contMDiffOn_partialChartField φ (0, 1)))

theorem partialChartRotation_apply {p : ℝ × ℝ} (hp : p ∈ φ.source) :
    partialChartRotation φ (φ p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p (-p.2, p.1) := by
  have hinv : (φ.symm : M → ℝ × ℝ) (φ p) = p := φ.left_inv hp
  unfold partialChartRotation
  rw [hinv, partialChartField_apply φ hp, partialChartField_apply φ hp]
  have he : (-p.2, p.1) = -p.2 • ((1 : ℝ), 0) + p.1 • ((0 : ℝ), 1) := by ext <;> simp
  let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ p) := mfderiv 𝓘(ℝ, ℝ × ℝ) I φ p
  change -p.2 • A (1, 0) + p.1 • A (0, 1) = A (-p.2, p.1)
  have h := congrArg A he
  simpa only [map_add, map_smul] using h.symm

theorem partialChartRotation_boundary_ne_zero (hD : parameterDisk ⊆ φ.source) (t : ℝ) :
    partialChartRotation φ (φ (Real.cos t, Real.sin t)) ≠ 0 := by
  have hp : (Real.cos t, Real.sin t) ∈ φ.source :=
    hD (by simp [parameterDisk, Real.cos_sq_add_sin_sq])
  rw [partialChartRotation_apply φ hp]
  intro h
  have he := partialChart_mfderiv_injective φ hp (h.trans (map_zero _).symm)
  have hs : Real.sin t = 0 := neg_eq_zero.mp (congrArg Prod.fst he)
  have hc : Real.cos t = 0 := congrArg Prod.snd he
  have hunit := Real.cos_sq_add_sin_sq t
  simp [hs, hc] at hunit

theorem contMDiff_partialChartBoundary (hD : parameterDisk ⊆ φ.source) :
    ContMDiff 𝓘(ℝ) I ∞ (fun r => φ (Real.cos r, Real.sin r)) := by
  apply φ.contMDiffOn.comp_contMDiff
  · rw [contMDiff_iff_contDiff]
    fun_prop
  · intro t
    exact hD (by simp [parameterDisk, Real.cos_sq_add_sin_sq])

theorem partialChartRotation_boundary_velocity (hD : parameterDisk ⊆ φ.source) (t : ℝ) :
    mfderiv 𝓘(ℝ) I (fun r => φ (Real.cos r, Real.sin r)) t 1 =
      partialChartRotation φ (φ (Real.cos t, Real.sin t)) := by
  change mfderiv 𝓘(ℝ) I (φ ∘ (fun r => (Real.cos r, Real.sin r))) t 1 = _
  rw [mfderiv_partialChart_curve φ (by fun_prop)
    (fun r => hD (by simp [parameterDisk, Real.cos_sq_add_sin_sq]))]
  have hc := (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)
  let A : (ℝ × ℝ) →L[ℝ] TangentSpace I (φ (Real.cos t, Real.sin t)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) I φ (Real.cos t, Real.sin t)
  exact (congrArg A hc.deriv).trans (partialChartRotation_apply φ
    (hD (by simp [parameterDisk, Real.cos_sq_add_sin_sq]))).symm

variable (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

theorem diskArea_eq_correctedFramePeriod (hdim : Module.finrank ℝ E = 2)
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) {k : ℝ} (hP : PoissonFrameEquation cov v k)
    (hD : parameterDisk ⊆ φ.source) :
    k * diskArea (RiemannianBundle.g (E := TangentSpace I)) φ =
      correctedFramePeriod cov (partialChartFrame φ) v (partialChartRotation φ)
        (fun r => φ (Real.cos r, Real.sin r)) := by
  rw [diskArea_eq_chartPoisson_period φ cov hdim htor hmet hv hP hD]
  unfold correctedFramePeriod
  apply intervalIntegral.integral_congr
  intro t _
  have hp : (Real.cos t, Real.sin t) ∈ φ.source :=
    hD (by simp [parameterDisk, Real.cos_sq_add_sin_sq])
  have hinv : (φ.symm : M → ℝ × ℝ) (φ (Real.cos t, Real.sin t)) = (Real.cos t, Real.sin t) :=
    φ.left_inv hp
  dsimp only [chartDualCoeff, partialChartRotation]
  rw [hinv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
