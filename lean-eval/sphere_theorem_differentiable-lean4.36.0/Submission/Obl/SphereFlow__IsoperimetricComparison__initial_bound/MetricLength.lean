import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.MetricEstimates

open Set Metric Bundle MeasureTheory
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma metric_speed_sq_lower {B : (ℝ × ℝ) → (ℝ × ℝ) → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (w : ℝ × ℝ)
    (hb : |B w w - (w.1*w.1+w.2*w.2)| ≤ ε*‖w‖*‖w‖) :
    (1-ε) * ‖planeComplex w‖ ^ 2 ≤ B w w := by
  have hh := (abs_le.mp hb).1
  have hn : ‖w‖ ^ 2 ≤ ‖planeComplex w‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_planeComplex w)
  have he := mul_le_mul_of_nonneg_left hn hε
  have hp := planeComplex_norm_sq w
  nlinarith

/-- Integrating a pointwise quadratic comparison of speeds preserves its
coefficient in the comparison of squared lengths. -/
lemma integral_length_sq_of_metric_error {f' : ℝ → ℂ} {l : ℝ → ℝ}
    (hf' : Continuous f') (hl : Continuous l) (hlpos : ∀ t, 0 ≤ l t)
    {ε T : ℝ} (hε : ε ≤ 1) (hT : 0 ≤ T)
    (hpt : ∀ t ∈ Icc (0 : ℝ) T, (1-ε)*‖f' t‖^2 ≤ (l t)^2) :
    (1-ε) * (∫ t in (0 : ℝ)..T, ‖f' t‖)^2 ≤ (∫ t in (0 : ℝ)..T, l t)^2 := by
  have hs : 0 ≤ 1-ε := by linarith
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Real.sqrt (1-ε) * ‖f' t‖ ≤ l t := by
    apply (sq_le_sq₀ (by positivity) (hlpos t)).mp
    rw [mul_pow, Real.sq_sqrt hs]
    exact hpt t ht
  have hint := intervalIntegral.integral_mono_on (μ := volume) hT
    ((hf'.norm.const_mul (Real.sqrt (1-ε))).intervalIntegrable _ _)
    (hl.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_const_mul] at hint
  have hflat : 0 ≤ ∫ t in (0 : ℝ)..T, ‖f' t‖ :=
    intervalIntegral.integral_nonneg hT (fun _ _ => norm_nonneg _)
  have hlen : 0 ≤ ∫ t in (0 : ℝ)..T, l t :=
    intervalIntegral.integral_nonneg hT (fun t _ => hlpos t)
  have hh := (sq_le_sq₀ (by positivity) hlen).mpr hint
  rwa [mul_pow, Real.sq_sqrt hs] at hh

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

lemma normalChart_density_error
    (φ : PartialDiffeomorph 𝓘(ℝ,ℝ × ℝ) I (ℝ × ℝ) M ∞)
    {R C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hsmall : C*r^2 ≤ 1/2) (hs : closedBall 0 R ⊆ φ.source)
    (hm : ∀ z ∈ closedBall 0 R, ∀ a b,
      |diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z a b -
        (a.1*b.1+a.2*b.2)| ≤ C * ‖z‖ ^ 2 * ‖a‖ * ‖b‖)
    {z : ℝ × ℝ} (hz : ‖z‖ ≤ r) :
    |Real.sqrt (diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z (1,0) (1,0) *
      diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z (0,1) (0,1) -
      diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z (1,0) (0,1)^2) - 1| ≤
        (3*C)*r^2 := by
  have hzR : z ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hz.trans hrR)
  have hbound (a b : ℝ × ℝ) :
      |diskGram (RiemannianBundle.g (E := TangentSpace I)) φ z a b -
        (a.1*b.1+a.2*b.2)| ≤ C*r^2*‖a‖*‖b‖ := by
    apply (hm z hzR a b).trans
    gcongr
  have hinj : Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) I φ z) := by
    intro a b hab
    have hh := congrArg (mfderiv I 𝓘(ℝ,ℝ × ℝ) φ.symm (φ z)) hab
    have he := partialChart_mfderiv_inverse φ (hs hzR)
    change ((mfderiv I 𝓘(ℝ,ℝ × ℝ) φ.symm (φ z)).comp
      (mfderiv 𝓘(ℝ,ℝ × ℝ) I φ z)) a =
      ((mfderiv I 𝓘(ℝ,ℝ × ℝ) φ.symm (φ z)).comp
      (mfderiv 𝓘(ℝ,ℝ × ℝ) I φ z)) b at hh
    erw [he] at hh
    exact hh
  have h := determinant_density_error (by positivity : 0 ≤ C*r^2) hsmall
    (by simpa using hbound (1,0) (1,0))
    (by simpa using hbound (1,0) (0,1))
    (by simpa using hbound (0,1) (0,1))
    (diskGram_det_pos (RiemannianBundle.g (E := TangentSpace I)) hinj).le
  convert h using 1 <;> ring

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
