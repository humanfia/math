-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/BallDecomposition.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Density.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/TargetApproximation/Subsets.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/WeakLimit.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/Energy.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/HoleFilling.lean, DifferentialGeometry/Geometry/HarmonicMap/HoleFilling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Integrability
import Submission.DG.Analysis.Integration.Lp.Bilinear
import Submission.DG.Analysis.Sobolev.Euclidean.TargetApproximation.Energy
import Submission.DG.Analysis.Integration.Lp.QuadraticConvergence
import Submission.DG.Analysis.Integration.Integral.QuadraticDerivative
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Rellich.Lipschitz
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.QuadraticLowerSemicontinuity
import Submission.DG.Analysis.Sobolev.Euclidean.Replacement.DiskFilling
import Mathlib.Topology.Order.LiminfLimsup
import Submission.DG.Analysis.Integration.Integral.ComplexDerivative
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
import Submission.DG.Analysis.Integration.BallBoundary
import Submission.DG.Geometry.HarmonicMap.WeakGradientBound
import Submission.DG.Analysis.Calculus.SmoothExtension.BoundedDerivative

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/BallDecomposition.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis

theorem integral_ball_add_collar
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) {r R : ℝ} (hrR : r ≤ R)
    (hi : IntegrableOn f (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, f x) +
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, f x) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, f x := by
  have hnull := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 2)) r)
  have heq : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r =ᵐ[volume]
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.ball 0 r := by
    filter_upwards [hnull] with x hx
    apply propext
    have hn : dist x (0 : EuclideanSpace ℝ (Fin 2)) ≠ r := hx
    change (dist x (0 : EuclideanSpace ℝ (Fin 2)) < R ∧ ¬ dist x 0 ≤ r) ↔
      (dist x (0 : EuclideanSpace ℝ (Fin 2)) < R ∧ ¬ dist x 0 < r)
    exact and_congr_right fun _ =>
      ⟨fun h => (lt_of_not_ge h).le |> not_lt.mpr,
        fun h => not_le.mpr (lt_of_le_of_ne (not_lt.mp h) hn.symm)⟩
  have heqi := setIntegral_congr_set (f := f) heq
  have hsplit := setIntegral_sdiff Metric.isOpen_ball.measurableSet hi (Metric.ball_subset_ball hrR)
  have h := eq_sub_iff_add_eq.mp (heqi.trans hsplit)
  convert h using 1
  exact add_comm _ _

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/BallDecomposition.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Density.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]

def weakMapMetricDensity
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ j : Fin 2, A (f x) (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))

omit [Fintype ι] in
theorem integrable_weakMapMetricDensity [Finite ι]
    {Ω S : Set (EuclideanSpace ℝ (Fin 2))} (hSΩ : S ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hfK : ∀ᵐ x ∂volume.restrict S, f x ∈ K) :
    IntegrableOn (weakMapMetricDensity A hf) S := by
  classical
  let _ := Fintype.ofFinite ι
  have hfm : AEStronglyMeasurable f (volume.restrict S) :=
    ((MemLp.of_eval_piLp fun i => (hf i).memLp).mono_measure
      (Measure.restrict_mono_set volume hSΩ)).aestronglyMeasurable
  have hm : Measurable (K.piecewise A 0) :=
    hA.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hAm : AEStronglyMeasurable (fun x => A (f x)) (volume.restrict S) := by
    apply (hm.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable.congr
    exact hfK.mono fun x hx => Set.piecewise_eq_of_mem K A 0 hx
  have hc : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
      inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  have hb : ∀ᵐ x ∂volume.restrict S, ‖A (f x)‖ ≤ C :=
    hfK.mono fun x hx => hC (mem_image_of_mem _ hx)
  apply integrable_finsetSum
  intro j hj
  have hG : MemLp (fun x =>
      (WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ ι)) 2
      (volume.restrict S) := MemLp.of_eval_piLp fun i =>
    ((hf i).weakGrad_component_memLp j).mono_measure (Measure.restrict_mono_set volume hSΩ)
  exact integrable_bilinear_of_apply_aestronglyMeasurable (fun x => A (f x))
    (fun v w => (hAm.apply_continuousLinearMap v).apply_continuousLinearMap w) hb hG hG

omit [Fintype ι] in
theorem weakMapMetricDensity_integral_eq_sum [Finite ι]
    {Ω S : Set (EuclideanSpace ℝ (Fin 2))} (hSΩ : S ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hfK : ∀ᵐ x ∂volume.restrict S, f x ∈ K)
    (hpos : ∀ y ∈ K, ∀ v, 0 ≤ A y v v) :
    (∫ x in S, weakMapMetricDensity A hf x) =
      ∑ j : Fin 2, ∫ x in S, A (f x)
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) := by
  let _ := Fintype.ofFinite ι
  have hi := integrable_weakMapMetricDensity hSΩ hf hK A hA hfK
  apply integral_finsetSum
  intro j hj
  have hm : AEStronglyMeasurable (fun x => A (f x)
      (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
      (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))) (volume.restrict S) := by
    classical
    have hfm := ((MemLp.of_eval_piLp fun i => (hf i).memLp).mono_measure
      (Measure.restrict_mono_set volume hSΩ)).aestronglyMeasurable
    have hAM : Measurable (K.piecewise A 0) :=
      hA.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
    have hAm : AEStronglyMeasurable (fun x => A (f x)) (volume.restrict S) :=
      (hAM.comp_aemeasurable hfm.aemeasurable).aestronglyMeasurable.congr
        (hfK.mono fun x hx => Set.piecewise_eq_of_mem K A 0 hx)
    have hG : MemLp (fun x =>
        (WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ ι)) 2
        (volume.restrict S) := MemLp.of_eval_piLp fun i =>
      ((hf i).weakGrad_component_memLp j).mono_measure (Measure.restrict_mono_set volume hSΩ)
    have hc := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hAm.prodMk hG.aestronglyMeasurable)
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hc.prodMk hG.aestronglyMeasurable)
  apply hi.mono' hm
  filter_upwards [hfK] with x hx
  rw [Real.norm_of_nonneg (hpos _ hx _)]
  change A (f x) _ _ ≤ ∑ k : Fin 2, A (f x)
    (WithLp.toLp 2 (fun i => (hf i).weakGrad x k))
    (WithLp.toLp 2 (fun i => (hf i).weakGrad x k))
  exact Finset.single_le_sum (fun k _ => hpos (f x) hx
    (WithLp.toLp 2 (fun i => (hf i).weakGrad x k))) (Finset.mem_univ j)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Density.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/TargetApproximation/Subsets.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]

private theorem metric_column_integrable
    {S : Set ℂ}
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) {f G : ℂ → EuclideanSpace ℝ ι}
    (hf : AEStronglyMeasurable f (volume.restrict S))
    (hfK : ∀ᵐ z ∂volume.restrict S, f z ∈ K) (hG : MemLp G 2 (volume.restrict S)) :
    IntegrableOn (fun z => A (f z) (G z) (G z)) S := by
  classical
  have hm : Measurable (K.piecewise A 0) :=
    hA.measurable_piecewise continuous_zero.continuousOn hK.measurableSet
  have hAm : AEStronglyMeasurable (fun z => A (f z)) (volume.restrict S) := by
    apply (hm.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [hfK] with z hz
    exact Set.piecewise_eq_of_mem K A 0 hz
  have hc : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
      inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  have hb : ∀ᵐ z ∂volume.restrict S, ‖A (f z)‖ ≤ C :=
    hfK.mono fun z hz => hC (mem_image_of_mem _ hz)
  exact integrable_bilinear_of_apply_aestronglyMeasurable (fun z => A (f z))
    (fun v w => (hAm.apply_continuousLinearMap v).apply_continuousLinearMap w) hb hG hG

theorem tendsto_complex_target_energy_on_subset_of_strong_approximation
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K)
    (u : ℕ → ℂ → EuclideanSpace ℝ ι) (L : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (L n) (u n)) {a : ℝ}
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) a) K)
    (f : ℂ → EuclideanSpace ℝ ι) (G : Fin 2 → ℂ → EuclideanSpace ℝ ι)
    (hfK : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) a), f z ∈ K)
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) a),
      Tendsto (fun n => u n z) atTop (𝓝 (f z)))
    (hG : ∀ j, MemLp (G j) 2 (volume.restrict (Metric.ball (0 : ℂ) a)))
    (hder : ∀ j : Fin 2, Tendsto (fun n => eLpNorm (fun z =>
      fderiv ℝ (u n) z (Complex.orthonormalBasisOneI j) - G j z)
      2 (volume.restrict (Metric.ball (0 : ℂ) a))) atTop (𝓝 0))
    {S : Set ℂ} (hS : MeasurableSet S) (hSa : S ⊆ Metric.ball (0 : ℂ) a) :
    Tendsto (fun n => ∫ z in S,
      (A (u n z) (fderiv ℝ (u n) z 1) (fderiv ℝ (u n) z 1) +
        A (u n z) (fderiv ℝ (u n) z Complex.I) (fderiv ℝ (u n) z Complex.I)) / 2) atTop
      (𝓝 (∫ z in S, (A (f z) (G 0 z) (G 0 z) + A (f z) (G 1 z) (G 1 z)) / 2)) := by
  let μ := volume.restrict S
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono (hSa.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall (0 : ℂ) a).measure_lt_top).ne
  have hcol (n : ℕ) (j : Fin 2) : MemLp
      (fun z => fderiv ℝ (u n) z (Complex.orthonormalBasisOneI j)) 2 μ := by
    apply MemLp.of_bound (measurable_fderiv_apply_const ℝ (u n) _).aestronglyMeasurable (L n)
    exact Eventually.of_forall fun z => by
      have h := (fderiv ℝ (u n) z).le_opNorm (Complex.orthonormalBasisOneI j)
      simpa only [Complex.orthonormalBasisOneI.norm_eq_one, mul_one] using
        h.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hu n))
          (norm_nonneg _))
  have hGS (j : Fin 2) : MemLp (G j) 2 μ :=
    (hG j).mono_measure (Measure.restrict_mono_set volume hSa)
  have hderS (j : Fin 2) : Tendsto (fun n => eLpNorm (fun z =>
      fderiv ℝ (u n) z (Complex.orthonormalBasisOneI j) - G j z) 2 μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hder j)
      (fun n => zero_le) (fun n => eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hSa))
  have hAm (n : ℕ) : AEStronglyMeasurable (fun z => A (u n z)) μ :=
    ((hA.comp (hu n).continuous.continuousOn (huK n)).mono
      (hSa.trans Metric.ball_subset_closedBall)).aestronglyMeasurable hS
  have hc : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
      inferInstance).comp_continuousOn hA
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc
  have hb (n : ℕ) : ∀ᵐ z ∂μ, ‖A (u n z)‖ ≤ C := by
    filter_upwards [ae_restrict_mem hS] with z hz
    exact hC (mem_image_of_mem _ (huK n (Metric.ball_subset_closedBall (hSa hz))))
  have haeS := ae_restrict_of_ae_restrict_of_subset hSa hae
  have hfKS := ae_restrict_of_ae_restrict_of_subset hSa hfK
  have hAc : ∀ᵐ z ∂μ, Tendsto (fun n => A (u n z)) atTop (𝓝 (A (f z))) := by
    filter_upwards [haeS, hfKS, ae_restrict_mem hS] with z hz hzK hzS
    exact (hA (f z) hzK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hz, Eventually.of_forall fun n => huK n (Metric.ball_subset_closedBall (hSa hzS))⟩)
  have hlim (j : Fin 2) := tendsto_integral_quadratic_of_tendsto_eLpNorm_of_ae_tendsto
    (fun n z => A (u n z)) (fun z => A (f z)) hAm hb hAc
    (fun n z => fderiv ℝ (u n) z (Complex.orthonormalBasisOneI j)) (G j)
    (fun n => hcol n j) (hGS j) (hderS j)
  have hfi : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hu n).continuous.aestronglyMeasurable) haeS
  have hi0 := metric_column_integrable hK A hA hfi hfKS (hGS 0)
  have hi1 := metric_column_integrable hK A hA hfi hfKS (hGS 1)
  have hi (n : ℕ) (j : Fin 2) := integrable_bilinear_of_apply_aestronglyMeasurable
    (fun z => A (u n z))
    (fun v w => ((hAm n).apply_continuousLinearMap v).apply_continuousLinearMap w)
    (hb n) (hcol n j) (hcol n j)
  have h := ((hlim 0).add (hlim 1)).div_const 2
  have heq (n : ℕ) : (∫ z in S,
      (A (u n z) (fderiv ℝ (u n) z 1) (fderiv ℝ (u n) z 1) +
        A (u n z) (fderiv ℝ (u n) z Complex.I) (fderiv ℝ (u n) z Complex.I)) / 2) =
      ((∫ z in S, A (u n z) (fderiv ℝ (u n) z (Complex.orthonormalBasisOneI 0))
        (fderiv ℝ (u n) z (Complex.orthonormalBasisOneI 0))) +
       (∫ z in S, A (u n z) (fderiv ℝ (u n) z (Complex.orthonormalBasisOneI 1))
        (fderiv ℝ (u n) z (Complex.orthonormalBasisOneI 1)))) / 2 := by
    have hi'0 := hi n 0
    have hi'1 := hi n 1
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hi'0 hi'1 ⊢
    rw [integral_div, integral_add hi'0 hi'1]
  have heq0 : (∫ z in S, (A (f z) (G 0 z) (G 0 z) + A (f z) (G 1 z) (G 1 z)) / 2) =
      ((∫ z in S, A (f z) (G 0 z) (G 0 z)) + ∫ z in S, A (f z) (G 1 z) (G 1 z)) / 2 := by
    rw [integral_div, integral_add hi0 hi1]
  simpa only [heq, heq0] using h

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {ι : Type*} [Fintype ι]

theorem tendsto_original_metric_energy_on_subset_of_strong_approximation
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    {c : EuclideanSpace ℝ (Fin 2)} {a : ℝ} (hball : Metric.closedBall c a ⊆ Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K)
    (u : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι) (L : ℕ → ℝ≥0)
    (huLip : ∀ n, LipschitzWith (L n) (u n))
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) (Metric.closedBall c a))
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall c a) K)
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball c a),
      Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hder : ∀ j : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (u n) x (EuclideanSpace.single j 1) -
        WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
      2 (volume.restrict (Metric.ball c a))) atTop (𝓝 0))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) (hSa : S ⊆ Metric.ball c a)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) :
    Tendsto (fun n => ∑ j : Fin 2, ∫ x in S,
      A (u n x) (fderiv ℝ (u n) x (EuclideanSpace.single j 1))
        (fderiv ℝ (u n) x (EuclideanSpace.single j 1))) atTop
      (𝓝 (∑ j : Fin 2, ∫ x in S,
        A (f x) (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)))) := by
  have hSΩ : S ⊆ Ω := hSa.trans (Metric.ball_subset_closedBall.trans hball)
  have hSclosed : S ⊆ Metric.closedBall c a := hSa.trans Metric.ball_subset_closedBall
  let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
    ((measure_mono hSclosed).trans_lt (isCompact_closedBall c a).measure_lt_top).ne
  have hG (j : Fin 2) : MemLp
      (fun x => (WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ ι))
      2 (volume.restrict S) :=
    MemLp.of_eval_piLp fun i => ((hf i).weakGrad_component_memLp j).mono_measure
      (Measure.restrict_mono_set volume hSΩ)
  have huD (n : ℕ) (j : Fin 2) : MemLp
      (fun x => fderiv ℝ (u n) x (EuclideanSpace.single j 1)) 2 (volume.restrict S) := by
    apply MemLp.of_bound (measurable_fderiv_apply_const ℝ (u n) _).aestronglyMeasurable (L n)
    exact Eventually.of_forall fun x => by
      have h := (fderiv ℝ (u n) x).le_opNorm (EuclideanSpace.single j 1)
      simpa only [PiLp.norm_single, norm_one, mul_one] using
        h.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (huLip n))
          (norm_nonneg _))
  have hderS (j : Fin 2) : Tendsto (fun n => eLpNorm (fun x =>
      fderiv ℝ (u n) x (EuclideanSpace.single j 1) -
        WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
      2 (volume.restrict S)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hder j)
      (fun n => zero_le) (fun n => ?_)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hSa)
  exact tendsto_integral_target_metric_energy_of_strong_approximation hS hSclosed hK A hA f u
    hu huK (ae_restrict_of_ae_restrict_of_subset hSΩ hfK)
    (ae_restrict_of_ae_restrict_of_subset hSa hae)
    (fun j x => WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) hG huD hderS

theorem exists_original_target_approximation_tendsto_metric_energy_on_subsets
    {K U : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (r : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hr : ContDiffOn ℝ ∞ r U)
    (hrK : MapsTo r U K) (hfix : ∀ y ∈ K, r y = y)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω)
    (hfK : ∀ᵐ x ∂volume.restrict Ω, f x ∈ K)
    {c : EuclideanSpace ℝ (Fin 2)} {a : ℝ} (hball : Metric.closedBall c a ⊆ Ω) :
    ∃ (u : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι) (L : ℕ → ℝ≥0)
      (B : ℝ), 0 ≤ B ∧
      (∀ n, LipschitzWith (L n) (u n)) ∧
      (∀ n, ContDiffOn ℝ ∞ (u n) (Metric.closedBall c a)) ∧
      (∀ n, MapsTo (u n) (Metric.closedBall c a) K) ∧
      Tendsto (fun n => eLpNorm (fun x => u n x - f x) 2
        (volume.restrict (Metric.ball c a))) atTop (𝓝 0) ∧
      (∀ j : Fin 2, Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (u n) x (EuclideanSpace.single j 1) -
          WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
        2 (volume.restrict (Metric.ball c a))) atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball c a),
        Tendsto (fun n => u n x) atTop (𝓝 (f x))) ∧
      (∀ n, (∫ x in Metric.ball c a, ‖fderiv ℝ (u n) x‖ ^ 2) ≤ B) ∧
      ∀ (S : Set (EuclideanSpace ℝ (Fin 2))), MeasurableSet S → S ⊆ Metric.ball c a →
        ∀ A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ]
          EuclideanSpace ℝ ι →L[ℝ] ℝ, ContinuousOn A K →
          Tendsto (fun n => ∑ j : Fin 2, ∫ x in S,
            A (u n x) (fderiv ℝ (u n) x (EuclideanSpace.single j 1))
              (fderiv ℝ (u n) x (EuclideanSpace.single j 1))) atTop
            (𝓝 (∑ j : Fin 2, ∫ x in S,
              A (f x) (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
                (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)))) := by
  let A := fun _ : EuclideanSpace ℝ ι =>
    (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
  obtain ⟨u, L, B, hB, huLip, hu, huK, hval, hder, hae, hbound, _⟩ :=
    exists_globally_lipschitz_target_approximation_tendsto_energy_on_ball
      hK hU hKU r hr hrK hfix hΩ hf hfK hball A continuousOn_const
  refine ⟨u, L, B, hB, huLip, hu, huK, hval, hder, hae, hbound, ?_⟩
  intro S hS hSa A hA
  exact tendsto_original_metric_energy_on_subset_of_strong_approximation hf hball hK hfK u L
    huLip (fun n => (hu n).of_le (by simp)) huK hae hder hS hSa A hA

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/TargetApproximation/Subsets.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/WeakLimit.lean ======
section


noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]

omit [NeZero d] [Fintype ι] in
private theorem ae_eq_on_exterior_of_tendsto_of_eventually_eq
    {f u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {v w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    {R : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hv : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      Tendsto (fun n => f (φ n) x) atTop (𝓝 (v x)))
    (hw : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      Tendsto (fun n => u n x) atTop (𝓝 (w x)))
    (hfix : ∀ n x, R ≤ ‖x‖ → f n x = u n x) :
    v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \
      Metric.closedBall 0 R)] w := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.closedBall 0 R ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := sdiff_subset
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv,
    ae_restrict_of_ae_restrict_of_subset hsub hw,
    ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff measurableSet_closedBall)]
      with x hxv hxw hx
  have hRx : R ≤ ‖x‖ := (lt_of_not_ge (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)).le
  have heq : (fun n => f (φ n) x) = (fun n => u (φ n) x) := funext fun n => hfix (φ n) x hRx
  rw [heq] at hxv
  exact tendsto_nhds_unique hxv (hxw.comp hφ.tendsto_atTop)

theorem exists_weak_target_replacement_limit_of_lipschitz_fillings
    (f u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (Klip : ℕ → ℝ≥0) (hf : ∀ n, LipschitzWith (Klip n) (f n))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (himage : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      f n x ∈ K)
    {B : ℝ} (hB : ∀ n,
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖fderiv ℝ (f n) x‖ ^ 2) ≤ B)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι}
    (hw : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      Tendsto (fun n => u n x) atTop (𝓝 (w x)))
    {R : ℝ} (hfix : ∀ n x, R ≤ ‖x‖ → f n x = u n x) :
    ∃ (hs : ∀ n i, DeGiorgi.MemW1pWitness 2 (fun x => f n x i) (Metric.ball 0 1))
      (φ : ℕ → ℕ) (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
      (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 1)),
      StrictMono φ ∧
      (∀ n i x j, (hs n i).weakGrad x j =
        fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)) ∧
      Tendsto (fun n => eLpNorm (fun x => f (φ n) x - q x) 2
        (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        Tendsto (fun n => f (φ n) x) atTop (𝓝 (q x))) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), q x ∈ K) ∧
      (q =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.closedBall 0 R)] w) ∧
      ∀ i (z : Lp (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))),
        Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs (φ n) i)) z) atTop
          (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hq i)) z)) := by
  obtain ⟨D, hD⟩ := hK.isBounded.exists_norm_le
  have hfn : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
      ‖f n x‖ ≤ D := fun n => (himage n).mono fun x hx => hD _ hx
  obtain ⟨hs, φ, q, hq, hφ, hrep, _, hL2, hae, hqK, hweak⟩ :=
    exists_weak_memW1p_subseq_of_lipschitz_of_energy_bound f Klip hf hfn hB hK.isClosed himage
  exact ⟨hs, φ, q, hq, hφ, hrep, hL2, hae, hqK,
    ae_eq_on_exterior_of_tendsto_of_eventually_eq hφ hae hw hfix, hweak⟩

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]

private theorem integral_norm_fderiv_complex_repr
    (f : ℂ → EuclideanSpace ℝ ι) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ (fun y => f (Complex.orthonormalBasisOneI.repr.symm y)) x‖ ^ 2) =
      ∫ z in Metric.ball (0 : ℂ) 1, ‖fderiv ℝ f z‖ ^ 2 := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  have he (x : EuclideanSpace ℝ (Fin 2)) :
      ‖fderiv ℝ (fun y => f (e y)) x‖ = ‖fderiv ℝ f (e x)‖ := by
    rw [show (fun y => f (e y)) = f ∘ e.toContinuousLinearEquiv by rfl,
      e.toContinuousLinearEquiv.comp_right_fderiv]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e
  change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ (fun y => f (e y)) x‖ ^ 2) = _
  simp_rw [he]
  have hs : e ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have h := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun z => ‖fderiv ℝ f z‖ ^ 2)
    (Metric.ball (0 : ℂ) 1)
  rw [hs] at h
  exact h

theorem exists_weak_replacement_of_small_annular_energy
    (u : ℕ → ℂ → EuclideanSpace ℝ ι) (Cu : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Cu n) (u n))
    {K U : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) 1) K)
    {r R η : ℝ} (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hη : 0 < η)
    (htube : ∀ p ∈ K, Metric.ball p η ⊆ U)
    (hsmall : ∀ n, (2 * Real.pi * R / (R - r)) *
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (u n) z‖ ^ 2) < η ^ 2)
    {B : ℝ} (hB : ∀ n,
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (u n) z‖ ^ 2) ≤ B)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hT : Differentiable ℝ T) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L) (hTK : MapsTo T U K) (hfix : ∀ y ∈ K, T y = y)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hw : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Tendsto (fun n => u n (Complex.orthonormalBasisOneI.repr.symm x)) atTop (𝓝 (w x))) :
    ∃ (ρ : ℕ → ℝ) (f : ℕ → ℂ → EuclideanSpace ℝ ι)
      (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι)
      (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 1)),
      (∀ n, ρ n ∈ Icc r R) ∧
      (∀ n, ∃ C : ℝ≥0, LipschitzWith C (f n)) ∧
      (∀ n z, ρ n ≤ ‖z‖ → f n z = u n z) ∧
      (∀ n, MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) K) ∧
      (∀ n, (∫ z in Metric.closedBall (0 : ℂ) (ρ n),
        (‖fderiv ℝ (f n) z 1‖ ^ 2 + ‖fderiv ℝ (f n) z Complex.I‖ ^ 2) / 2) ≤
          (5 * Real.pi ^ 2 * R / (R - r)) * L ^ 2 *
            ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (u n) z‖ ^ 2) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), q x ∈ K) ∧
      (q =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 R)] w) ∧
      ∃ (ψ : ℕ → ℕ)
        (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
          (fun x : EuclideanSpace ℝ (Fin 2) =>
            f n (Complex.orthonormalBasisOneI.repr.symm x) i) (Metric.ball 0 1)),
        StrictMono ψ ∧
        (∀ n i x j, (hs n i).weakGrad x j =
          fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) =>
            f n (Complex.orthonormalBasisOneI.repr.symm y) i) x (EuclideanSpace.single j 1)) ∧
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
          Tendsto (fun n => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm x))
            atTop (𝓝 (q x))) ∧
        (∀ i (z : Lp (EuclideanSpace ℝ (Fin 2)) 2
            (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1))),
          Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs (ψ n) i)) z) atTop
            (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hq i)) z))) ∧
        ∀ A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ,
          ContinuousOn A K → (∀ y ∈ K, ∀ v, 0 ≤ A y v v) →
          (∑ j : Fin 2, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            A (q x) (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) ≤
            liminf (fun n => ∑ j : Fin 2,
              ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
                A (f (ψ n) (Complex.orthonormalBasisOneI.repr.symm x))
                  (fderiv ℝ (fun y => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm y))
                    x (EuclideanSpace.single j 1))
                  (fderiv ℝ (fun y => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm y))
                    x (EuclideanSpace.single j 1))) atTop := by
  classical
  have hQR : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) R) K := fun n =>
    (huK n).mono_left (Metric.closedBall_subset_closedBall hR1.le)
  choose ρ hρ f hfl htrace hconst htarget henergy using fun n =>
    exists_radius_retracted_filling_energy_le_annulus (hu n) hr hrR (hQR n) hη htube
      (hsmall n) T hT hL hTK hfix
  choose Cf hf using hfl
  have htarget1 (n : ℕ) : MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) K := by
    intro z hz
    by_cases hn : ‖z‖ ≤ R
    · exact htarget n (Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hn))
    · rw [htrace n z ((hρ n).2.trans (lt_of_not_ge hn).le)]
      exact huK n hz
  let D := (5 * Real.pi ^ 2 * R / (R - r)) * L ^ 2
  have hR : 0 < R := hr.trans hrR
  have hdiff : 0 < R - r := sub_pos.mpr hrR
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have huInt (n : ℕ) : IntegrableOn (fun z => ‖fderiv ℝ (u n) z‖ ^ 2)
      (Metric.closedBall (0 : ℂ) 1) := by
    let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
    have hm : MemLp (fderiv ℝ (u n)) 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
      MemLp.of_bound (measurable_fderiv ℝ (u n)).aestronglyMeasurable (Cu n)
        (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (hu n))
    exact hm.norm.integrable_sq
  have hfillBound (n : ℕ) : (∫ z in Metric.closedBall (0 : ℂ) (ρ n),
      (‖fderiv ℝ (f n) z 1‖ ^ 2 + ‖fderiv ℝ (f n) z Complex.I‖ ^ 2) / 2) ≤ D * B := by
    apply (henergy n).trans
    apply mul_le_mul_of_nonneg_left _ hD
    apply le_trans _ (hB n)
    exact setIntegral_mono_set (huInt n) (Eventually.of_forall fun z => sq_nonneg _) (by
      apply Eventually.of_forall
      intro z hz
      exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hz.2.trans hR1.le))
  have hwhole (n : ℕ) : (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (f n) z‖ ^ 2) ≤
      4 * (D * B + B) := by
    have h := integral_fderiv_sq_le_of_exterior_eq_of_filling_energy_bound
      (hf n) (hu n) ((hρ n).2.trans hR1.le) (htrace n) (hfillBound n)
    linarith [hB n]
  let fv := fun n x => f n (Complex.orthonormalBasisOneI.repr.symm x)
  have hfV (n : ℕ) : LipschitzWith (Cf n) (fv n) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((hf n).dist_le_mul _ _).trans_eq
      (congrArg (fun z : ℝ => (Cf n : ℝ) * z)
        (Complex.orthonormalBasisOneI.repr.symm.isometry.dist_eq x y))
  have hfvK (n : ℕ) : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      fv n x ∈ K := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    apply htarget1 n
    simpa only [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using
      (show ‖x‖ ≤ 1 from by simpa only [dist_zero_right] using (Metric.mem_ball.mp hx).le)
  have hfvB (n : ℕ) : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖fderiv ℝ (fv n) x‖ ^ 2) ≤ 4 * (D * B + B) := by
    rw [show fv n = (fun x => f n (Complex.orthonormalBasisOneI.repr.symm x)) by rfl,
      integral_norm_fderiv_complex_repr]
    have hfInt : IntegrableOn (fun z => ‖fderiv ℝ (f n) z‖ ^ 2)
        (Metric.closedBall (0 : ℂ) 1) := by
      let : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
        isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
      have hm : MemLp (fderiv ℝ (f n)) 2 (volume.restrict (Metric.closedBall (0 : ℂ) 1)) :=
        MemLp.of_bound (measurable_fderiv ℝ (f n)).aestronglyMeasurable (Cf n)
          (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (hf n))
      exact hm.norm.integrable_sq
    exact (setIntegral_mono_set hfInt (Eventually.of_forall fun z => sq_nonneg _)
      (Eventually.of_forall fun z hz => Metric.ball_subset_closedBall hz)).trans (hwhole n)
  obtain ⟨hs, ψ, q, hq, hψ, hrep, hL2, hae, hqK, hqw, hweak⟩ :=
    Sobolev.exists_weak_target_replacement_limit_of_lipschitz_fillings fv
      (fun n x => u n (Complex.orthonormalBasisOneI.repr.symm x)) Cf hfV hK hfvK hfvB hw
      (R := R) (fun n x hx => htrace n _ ((hρ n).2.trans (by
        simpa only [LinearIsometryEquiv.norm_map] using hx)))
  refine ⟨ρ, f, q, hq, hρ, (fun n => ⟨Cf n, hf n⟩), htrace, htarget1, henergy,
    hqK, hqw, ψ, hs, hψ, hrep, hae, hweak, ?_⟩
  intro A hA hpos
  have hc : ContinuousOn (fun y => ‖A y‖) K :=
    (@continuous_norm (EuclideanSpace ℝ ι →L[ℝ]
      EuclideanSpace ℝ ι →L[ℝ] ℝ) inferInstance).comp_continuousOn hA
  obtain ⟨Λ, hΛ⟩ := hK.bddAbove_image hc
  have hmaps (n : ℕ) : MapsTo (fv (ψ n))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) K := by
    intro x hx
    apply htarget1 (ψ n)
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact (show ‖x‖ < 1 by simpa only [Metric.mem_ball, dist_zero_right] using hx).le
  have hAm (n : ℕ) : AEStronglyMeasurable (fun x => A (fv (ψ n) x))
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
    (hA.comp (hfV (ψ n)).continuous.continuousOn (hmaps n)).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet
  have hAb (n : ℕ) : ∀ᵐ x ∂volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), ‖A (fv (ψ n) x)‖ ≤ Λ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hΛ (mem_image_of_mem _ (hmaps n hx))
  have hconv : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
      Tendsto (fun n => A (fv (ψ n) x)) atTop (𝓝 (A (q x))) := by
    filter_upwards [hae, hqK, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hqx hxB
    exact (show Tendsto A (𝓝[K] q x) (𝓝 (A (q x))) from hA (q x) hqx).comp
      (tendsto_nhdsWithin_iff.mpr
      ⟨hx, Eventually.of_forall fun n => hmaps n hxB⟩)
  exact Sobolev.Euclidean.sum_integral_quadratic_gradient_column_le_liminf_of_tendsto_inner
    (fun n => fv (ψ n)) q (fun n i => hs (ψ n) i) hq (fun n => Cf (ψ n))
    (fun n => hfV (ψ n)) (fun n i j => Eventually.of_forall fun x => hrep (ψ n) i x j)
    hweak (fun n x => A (fv (ψ n) x)) (fun x => A (q x)) hAm Λ hAb hconv
    (fun n => (hfvK (ψ n)).mono fun x hx v => hpos _ hx v)

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/WeakLimit.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/Energy.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]

private theorem liminf_le_of_eventually_le_of_tendsto
    {a b : ℕ → ℝ} {L : ℝ} (ha : ∀ n, 0 ≤ a n) (hab : ∀ᶠ n in atTop, a n ≤ b n)
    (hb : Tendsto b atTop (𝓝 L)) : liminf a atTop ≤ L := by
  have hbounded : IsBoundedUnder (· ≥ ·) atTop a := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n in atTop, 0 ≤ a n
    exact Eventually.of_forall ha
  have h := liminf_le_liminf hab hbounded hb.isCoboundedUnder_ge
  exact h.trans_eq hb.liminf_eq


theorem target_energy_weak_filling_limit_le
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hpos : ∀ y ∈ K, ∀ v, 0 ≤ A y v v)
    {Λ D : ℝ} (hΛ : ∀ y ∈ K, ‖A y‖ ≤ Λ) (hΛ0 : 0 ≤ Λ) (hD : 0 ≤ D)
    (u f : ℕ → ℂ → EuclideanSpace ℝ ι) (Cu Cf : ℕ → ℝ≥0)
    (hu : ∀ n, LipschitzWith (Cu n) (u n)) (hf : ∀ n, LipschitzWith (Cf n) (f n))
    {r R : ℝ} (hR1 : R < 1)
    (ρ : ℕ → ℝ) (hρ : ∀ n, ρ n ∈ Icc r R)
    (huK : ∀ n, MapsTo (u n) (Metric.closedBall (0 : ℂ) 1) K)
    (hfK : ∀ n, MapsTo (f n) (Metric.closedBall (0 : ℂ) 1) K)
    (hfix : ∀ n z, ρ n ≤ ‖z‖ → f n z = u n z)
    (hfill : ∀ n, (∫ z in Metric.closedBall (0 : ℂ) (ρ n),
      (‖fderiv ℝ (f n) z 1‖ ^ 2 + ‖fderiv ℝ (f n) z Complex.I‖ ^ 2) / 2) ≤
        D * ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (u n) z‖ ^ 2)
    (w : ℂ → EuclideanSpace ℝ ι) (G : Fin 2 → ℂ → EuclideanSpace ℝ ι)
    (hwK : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1), w z ∈ K)
    (hae : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => u n z) atTop (𝓝 (w z)))
    (hG : ∀ j, MemLp (G j) 2 (volume.restrict (Metric.ball (0 : ℂ) 1)))
    (hder : ∀ j : Fin 2, Tendsto (fun n => eLpNorm (fun z =>
      fderiv ℝ (u n) z (Complex.orthonormalBasisOneI j) - G j z)
      2 (volume.restrict (Metric.ball (0 : ℂ) 1))) atTop (𝓝 0))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    {Eq : ℝ}
    (hLSC : Eq ≤ liminf (fun n => ∑ j : Fin 2,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        A (f (ψ n) (Complex.orthonormalBasisOneI.repr.symm x))
          (fderiv ℝ (fun y => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm y))
            x (EuclideanSpace.single j 1))
          (fderiv ℝ (fun y => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm y))
            x (EuclideanSpace.single j 1))) atTop) :
    Eq ≤ 4 * Λ * D * (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
      ‖G 0 z‖ ^ 2 + ‖G 1 z‖ ^ 2) +
      2 * ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 r,
        (A (w z) (G 0 z) (G 0 z) + A (w z) (G 1 z) (G 1 z)) / 2 := by
  let S := {z : ℂ | ‖z‖ ∈ Icc r R}
  let O := Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 r
  have hS : MeasurableSet S := (measurableSet_Icc.preimage continuous_norm.measurable)
  have hO : MeasurableSet O := Metric.isOpen_ball.measurableSet.diff measurableSet_closedBall
  have hS1 : S ⊆ Metric.ball (0 : ℂ) 1 := fun z hz => Metric.mem_ball.mpr
    (by simpa only [dist_zero_right] using hz.2.trans_lt hR1)
  have hO1 : O ⊆ Metric.ball (0 : ℂ) 1 := sdiff_subset
  let Iform := fun _ : EuclideanSpace ℝ ι => innerSL ℝ (E := EuclideanSpace ℝ ι)
  have hlimS := Sobolev.Euclidean.tendsto_complex_target_energy_on_subset_of_strong_approximation
    hK Iform continuousOn_const u Cu hu huK w G hwK hae hG hder hS hS1
  have hlimO := Sobolev.Euclidean.tendsto_complex_target_energy_on_subset_of_strong_approximation
    hK A hA u Cu hu huK w G hwK hae hG hder hO hO1
  have heq (v : EuclideanSpace ℝ ι) : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp only [Iform, heq, integral_div] at hlimS
  have hlimS' := hlimS.const_mul 2
  simp only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] at hlimS'
  let e := fun n => ∫ z in Metric.closedBall (0 : ℂ) 1,
    (A (f n z) (fderiv ℝ (f n) z 1) (fderiv ℝ (f n) z 1) +
      A (f n z) (fderiv ℝ (f n) z Complex.I) (fderiv ℝ (f n) z Complex.I)) / 2
  have hballEq : volume.restrict (Metric.ball (0 : ℂ) 1) =
      volume.restrict (Metric.closedBall (0 : ℂ) 1) := by
    apply Measure.restrict_congr_set
    have hnull := measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)
    filter_upwards [hnull] with z hz
    apply propext
    change dist z (0 : ℂ) < 1 ↔ dist z 0 ≤ 1
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hz⟩
  have houterEq (n : ℕ) :
      (∫ z in Metric.closedBall (0 : ℂ) 1 \ Metric.closedBall 0 r,
        (A (u n z) (fderiv ℝ (u n) z 1) (fderiv ℝ (u n) z 1) +
          A (u n z) (fderiv ℝ (u n) z Complex.I) (fderiv ℝ (u n) z Complex.I)) / 2) =
      ∫ z in O, (A (u n z) (fderiv ℝ (u n) z 1) (fderiv ℝ (u n) z 1) +
        A (u n z) (fderiv ℝ (u n) z Complex.I) (fderiv ℝ (u n) z Complex.I)) / 2 := by
    have heqS : Metric.closedBall (0 : ℂ) 1 \ Metric.closedBall 0 r =ᵐ[volume] O := by
      have hnull := measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)
      filter_upwards [hnull] with z hz
      apply propext
      change (dist z (0 : ℂ) ≤ 1 ∧ z ∉ Metric.closedBall 0 r) ↔
        (dist z (0 : ℂ) < 1 ∧ z ∉ Metric.closedBall 0 r)
      exact and_congr_left fun _ => ⟨fun h => lt_of_le_of_ne h hz, le_of_lt⟩
    exact setIntegral_congr_set heqS
  have hePos (n : ℕ) : 0 ≤ e n := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact div_nonneg (add_nonneg (hpos _ (hfK n hz) _) (hpos _ (hfK n hz) _)) (by norm_num)
  have hbound (n : ℕ) : 2 * e n ≤
      4 * Λ * D * (∫ z in S,
        ‖fderiv ℝ (u n) z 1‖ ^ 2 + ‖fderiv ℝ (u n) z Complex.I‖ ^ 2) +
      2 * ∫ z in O, (A (u n z) (fderiv ℝ (u n) z 1) (fderiv ℝ (u n) z 1) +
        A (u n z) (fderiv ℝ (u n) z Complex.I) (fderiv ℝ (u n) z Complex.I)) / 2 := by
    have h := integral_target_energy_le_of_exterior_eq_of_filling_bound
      (hf n) (hu n) A hA hpos hΛ hΛ0 (hρ n).1 ((hρ n).2.trans hR1.le)
      (hfK n) (huK n) (hfix n) (hfill n)
    rw [houterEq n] at h
    have hop := integral_opNorm_sq_le_two_sum_columns (hu n)
      (hS1.trans Metric.ball_subset_closedBall)
    have hc := mul_le_mul_of_nonneg_left hop (mul_nonneg hΛ0 hD)
    change e n ≤ _ at h
    nlinarith
  have hsumEq (n : ℕ) : (∑ j : Fin 2,
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        A (f (ψ n) (Complex.orthonormalBasisOneI.repr.symm x))
          (fderiv ℝ (fun y => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm y))
            x (EuclideanSpace.single j 1))
          (fderiv ℝ (fun y => f (ψ n) (Complex.orthonormalBasisOneI.repr.symm y))
            x (EuclideanSpace.single j 1))) = 2 * e (ψ n) := by
    rw [sum_integral_target_energy_comp_complex_repr_symm (hf (ψ n)) hK A hA (hfK (ψ n))]
    rw [hballEq]
  simp_rw [hsumEq] at hLSC
  exact hLSC.trans (liminf_le_of_eventually_le_of_tendsto
    (fun n => mul_nonneg (by norm_num) (hePos (ψ n)))
    (Eventually.of_forall fun n => hbound (ψ n))
    (((hlimS'.const_mul (4 * Λ * D)).add (hlimO.const_mul 2)).comp hψ.tendsto_atTop))

end DifferentialGeometry.Analysis

end

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis

variable {ι : Type*} [Fintype ι]

theorem exists_original_weak_replacement_energy_le
    {K U : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hT : ContDiff ℝ ∞ T)
    (hTK : MapsTo T U K) (hfix : ∀ y ∈ K, T y = y) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (hwK : ∀ᵐ x ∂volume.restrict Ω, w x ∈ K)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Ω)
    {r R η : ℝ} (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hη : 0 < η)
    (htube : ∀ p ∈ K, Metric.ball p η ⊆ U)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hpos : ∀ y ∈ K, ∀ v, 0 ≤ A y v v)
    {Λ : ℝ} (hΛ : ∀ y ∈ K, ‖A y‖ ≤ Λ) (hΛ0 : 0 ≤ Λ)
    (hsmall : (4 * Real.pi * R / (R - r)) *
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
        ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 0) :
          EuclideanSpace ℝ ι)‖ ^ 2 +
        ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 1) :
          EuclideanSpace ℝ ι)‖ ^ 2) < η ^ 2) :
    ∃ (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι)
      (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 1)),
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), q x ∈ K) ∧
      (q =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 R)] w) ∧
      (∑ j : Fin 2, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        A (q x) (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) ≤
        4 * Λ * ((5 * Real.pi ^ 2 * R / (R - r)) * L ^ 2) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R},
            ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad
              (Complex.orthonormalBasisOneI.repr z) 0) : EuclideanSpace ℝ ι)‖ ^ 2 +
            ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad
              (Complex.orthonormalBasisOneI.repr z) 1) : EuclideanSpace ℝ ι)‖ ^ 2) +
        2 * ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 r,
          (A (w (Complex.orthonormalBasisOneI.repr z))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 0))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 0)) +
            A (w (Complex.orthonormalBasisOneI.repr z))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 1))
              (WithLp.toLp 2 (fun i => (hw i).weakGrad
                (Complex.orthonormalBasisOneI.repr z) 1))) / 2 := by
  let Bunit := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let Bcomplex := Metric.ball (0 : ℂ) 1
  let e := Complex.orthonormalBasisOneI.repr
  let G := fun (j : Fin 2) (z : ℂ) =>
    (WithLp.toLp 2 (fun i => (hw i).weakGrad (e z) j) : EuclideanSpace ℝ ι)
  let S := {z : ℂ | ‖z‖ ∈ Icc r R}
  have hS : MeasurableSet S := measurableSet_Icc.preimage continuous_norm.measurable
  have hS1 : S ⊆ Bcomplex := fun z hz => Metric.mem_ball.mpr
    (by simpa only [dist_zero_right] using hz.2.trans_lt hR1)
  have hBG (j : Fin 2) : MemLp (fun x =>
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j) : EuclideanSpace ℝ ι)) 2
      (volume.restrict Bunit) := MemLp.of_eval_piLp fun i =>
    ((hw i).weakGrad_component_memLp j).mono_measure
      (Measure.restrict_mono_set volume (Metric.ball_subset_closedBall.trans hball))
  have hG (j : Fin 2) : MemLp (G j) 2 (volume.restrict Bcomplex) :=
    (hBG j).comp_measurePreserving
      (Sobolev.Euclidean.measurePreserving_complex_plane_repr_ball 1)
  have hwKc : ∀ᵐ z ∂volume.restrict Bcomplex, w (e z) ∈ K :=
    (Sobolev.Euclidean.measurePreserving_complex_plane_repr_ball 1).quasiMeasurePreserving.ae
      (ae_restrict_of_ae_restrict_of_subset
        (Metric.ball_subset_closedBall.trans hball) hwK)
  obtain ⟨u, Cu, B, hB, hu, hus, huK, hval, hder, hae, hbound, _⟩ :=
    Sobolev.Euclidean.exists_lipschitz_complex_target_approximation_tendsto_energy_on_ball
      hK hU hKU T hT.contDiffOn hTK hfix hΩ hw hwK hball A hA
  let Ifm := fun _ : EuclideanSpace ℝ ι => innerSL ℝ (E := EuclideanSpace ℝ ι)
  have hlim := Sobolev.Euclidean.tendsto_complex_target_energy_on_subset_of_strong_approximation
    hK Ifm continuousOn_const u Cu hu huK (fun z => w (e z)) G hwKc hae hG hder hS hS1
  have heq (v : EuclideanSpace ℝ ι) : innerSL ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  simp only [Ifm, heq, integral_div] at hlim
  have hlim' := hlim.const_mul 2
  simp only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] at hlim'
  let c := 4 * Real.pi * R / (R - r)
  have hc : 0 ≤ c := by
    have hR : 0 < R := hr.trans hrR
    have hd : 0 < R - r := sub_pos.mpr hrR
    dsimp [c]
    positivity
  have hsmallEventually : ∀ᶠ n in atTop,
      c * (∫ z in S, ‖fderiv ℝ (u n) z 1‖ ^ 2 + ‖fderiv ℝ (u n) z Complex.I‖ ^ 2) < η ^ 2 :=
    (hlim'.const_mul c).eventually (gt_mem_nhds hsmall)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmallEventually
  let un := fun n => u (n + N)
  let Cun := fun n => Cu (n + N)
  have hun (n : ℕ) : LipschitzWith (Cun n) (un n) := hu (n + N)
  have hunK (n : ℕ) := huK (n + N)
  have hsmalln (n : ℕ) : (2 * Real.pi * R / (R - r)) *
      (∫ z in S, ‖fderiv ℝ (un n) z‖ ^ 2) < η ^ 2 := by
    have h := hN (n + N) (Nat.le_add_left N n)
    have hop := integral_opNorm_sq_le_two_sum_columns (hun n)
      (hS1.trans Metric.ball_subset_closedBall)
    have hcoef : 0 ≤ 2 * Real.pi * R / (R - r) := by
      have hR : 0 < R := hr.trans hrR
      have hd : 0 < R - r := sub_pos.mpr hrR
      positivity
    apply (mul_le_mul_of_nonneg_left hop hcoef).trans_lt
    have hcEq : (2 * Real.pi * R / (R - r)) *
        (2 * ∫ z in S, ‖fderiv ℝ (un n) z 1‖ ^ 2 +
          ‖fderiv ℝ (un n) z Complex.I‖ ^ 2) =
        c * ∫ z in S, ‖fderiv ℝ (un n) z 1‖ ^ 2 +
          ‖fderiv ℝ (un n) z Complex.I‖ ^ 2 := by dsimp only [c]; ring
    rw [hcEq]
    exact h
  have haeV : ∀ᵐ x ∂volume.restrict Bunit,
      Tendsto (fun n => un n (e.symm x)) atTop (𝓝 (w x)) := by
    have hm := e.symm.measurePreserving.restrict_preimage (s := Bcomplex)
      Metric.isOpen_ball.measurableSet
    have hpre : e.symm ⁻¹' Bcomplex = Bunit := by
      ext x
      simp only [Bcomplex, Bunit, mem_preimage, Metric.mem_ball,
        dist_zero_right, LinearIsometryEquiv.norm_map]
    rw [hpre] at hm
    have h := hm.quasiMeasurePreserving.ae hae
    filter_upwards [h] with x hx
    simpa only [e, LinearIsometryEquiv.apply_symm_apply, un, Function.comp_def] using
      hx.comp (tendsto_add_atTop_nat N)
  have hballEq : volume.restrict (Metric.ball (0 : ℂ) 1) =
      volume.restrict (Metric.closedBall (0 : ℂ) 1) := by
    apply Measure.restrict_congr_set
    have hnull := measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere volume (0 : ℂ) 1)
    filter_upwards [hnull] with z hz
    apply propext
    change dist z (0 : ℂ) < 1 ↔ dist z 0 ≤ 1
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hz⟩
  have hboundn (n : ℕ) :
      (∫ z in Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (un n) z‖ ^ 2) ≤ B := by
    rw [← hballEq]
    exact hbound (n + N)
  obtain ⟨ρ, f, q, hq, hρ, hfl, hfixf, htarget, hcap, hqK, hqw, ψ, hs, hψ,
      hrep, haq, hweak, hLSC⟩ :=
    exists_weak_replacement_of_small_annular_energy un Cun hun hK hunK hr hrR hR1 hη htube
      hsmalln hboundn T (hT.differentiable (by simp)) hL hTK hfix haeV
  choose Cf hff using hfl
  have haen : ∀ᵐ z ∂volume.restrict Bcomplex,
      Tendsto (fun n => un n z) atTop (𝓝 (w (e z))) :=
    hae.mono fun z hz => hz.comp (tendsto_add_atTop_nat N)
  have hdern (j : Fin 2) := (hder j).comp (tendsto_add_atTop_nat N)
  have hD : 0 ≤ (5 * Real.pi ^ 2 * R / (R - r)) * L ^ 2 := by
    have hR : 0 < R := hr.trans hrR
    have hd : 0 < R - r := sub_pos.mpr hrR
    positivity
  have ht := target_energy_weak_filling_limit_le hK A hA hpos hΛ hΛ0 hD
    un f Cun Cf hun hff hR1 ρ hρ hunK htarget hfixf hcap
    (fun z => w (e z)) G hwKc haen hG hdern ψ hψ (hLSC A hA hpos)
  exact ⟨q, hq, hqK, hqw, ht⟩

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/Energy.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/HoleFilling.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

namespace DifferentialGeometry.Analysis

private theorem integral_complex_annulus_eq_euclidean_annulus
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r R : ℝ) :
    (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, f (Complex.orthonormalBasisOneI.repr z)) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, f x := by
  let e := Complex.orthonormalBasisOneI.repr
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖x‖ ∈ Icc r R}
  have hpre : e ⁻¹' S = {z : ℂ | ‖z‖ ∈ Icc r R} := by
    ext z
    simp only [mem_preimage, S, mem_ofPred_eq, LinearIsometryEquiv.norm_map]
  have h := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f S
  rw [hpre] at h
  apply h.trans
  apply setIntegral_congr_set
  have hrzero := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 2)) r)
  have hRzero := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin 2)) R)
  filter_upwards [hrzero, hRzero] with x hxr hxR
  apply propext
  have hne_r : ‖x‖ ≠ r := by simpa only [Metric.mem_sphere, dist_zero_right] using hxr
  have hne_R : ‖x‖ ≠ R := by simpa only [Metric.mem_sphere, dist_zero_right] using hxR
  change (r ≤ ‖x‖ ∧ ‖x‖ ≤ R) ↔ (x ∈ Metric.ball 0 R ∧ x ∉ Metric.closedBall 0 r)
  simp only [Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le]
  exact ⟨fun hx => ⟨lt_of_le_of_ne hx.2 hne_R, lt_of_le_of_ne hx.1 hne_r.symm⟩,
    fun hx => ⟨hx.2.le, hx.1.le⟩⟩

private theorem integral_complex_collar_eq_euclidean_collar
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r R : ℝ) :
    (∫ z in Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r,
      f (Complex.orthonormalBasisOneI.repr z)) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r, f x := by
  let e := Complex.orthonormalBasisOneI.repr
  let S := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r
  have hpre : e ⁻¹' S = Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r := by
    ext z
    simp only [S, mem_preimage, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
      dist_zero_right, LinearIsometryEquiv.norm_map]
  have h := e.measurePreserving.setIntegral_preimage_emb
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding f S
  rwa [hpre] at h




variable {ι : Type*} [Fintype ι]

theorem weak_energy_ball_le_annulus_of_minimal
    {K U : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hT : ContDiff ℝ ∞ T)
    (hTK : MapsTo T U K) (hfix : ∀ y ∈ K, T y = y) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ T x‖ ≤ L)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι}
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω)
    (hwK : ∀ᵐ x ∂volume.restrict Ω, w x ∈ K)
    (hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Ω)
    {r R η : ℝ} (hr : 0 < r) (hrR : r < R) (hR1 : R < 1) (hη : 0 < η)
    (htube : ∀ p ∈ K, Metric.ball p η ⊆ U)
    (A : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
    (hA : ContinuousOn A K) (hpos : ∀ y ∈ K, ∀ v, 0 ≤ A y v v)
    {Λ : ℝ} (hΛ : ∀ y ∈ K, ‖A y‖ ≤ Λ) (hΛ0 : 0 ≤ Λ)
    (hsmall : (4 * Real.pi * R / (R - r)) *
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r,
        ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 0) : EuclideanSpace ℝ ι)‖ ^ 2 +
        ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 1) : EuclideanSpace ℝ ι)‖ ^ 2) < η ^ 2)
    (hmin : ∀ (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι)
      (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 1)),
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), q x ∈ K) →
      (q =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 R)] w) →
      (∑ j : Fin 2, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        A (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      ∑ j : Fin 2, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        A (q x) (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) :
    (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
      ∑ j : Fin 2, A (w x) (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
      4 * Λ * ((5 * Real.pi ^ 2 * R / (R - r)) * L ^ 2) *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 r,
          ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 0) : EuclideanSpace ℝ ι)‖ ^ 2 +
          ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 1) : EuclideanSpace ℝ ι)‖ ^ 2) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
  have hBΩ : B ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  have hSB : S ⊆ B := Metric.closedBall_subset_ball hR1
  have hwKB : ∀ᵐ x ∂volume.restrict B, w x ∈ K :=
    ae_restrict_of_ae_restrict_of_subset hBΩ hwK
  have hsmallC := hsmall
  rw [← integral_complex_annulus_eq_euclidean_annulus] at hsmallC
  obtain ⟨q, hq, hqK, hqw, hqE⟩ := exists_original_weak_replacement_energy_le
    hK hU hKU T hT hTK hfix hL hΩ hw hwK hball hr hrR hR1 hη htube
    A hA hpos hΛ hΛ0 hsmallC
  let ew := weakMapMetricDensity A hw
  let eq := weakMapMetricDensity A hq
  have hiw : IntegrableOn ew B := integrable_weakMapMetricDensity hBΩ hw hK A hA hwKB
  have hiq : IntegrableOn eq B := integrable_weakMapMetricDensity (Subset.rfl) hq hK A hA hqK
  have hminR : (∫ x in S, ew x) ≤ ∫ x in S, eq x := by
    rw [weakMapMetricDensity_integral_eq_sum (hSB.trans hBΩ) hw hK A hA
      (ae_restrict_of_ae_restrict_of_subset hSB hwKB) hpos,
      weakMapMetricDensity_integral_eq_sum hSB hq hK A hA
      (ae_restrict_of_ae_restrict_of_subset hSB hqK) hpos]
    exact hmin q hq hqK hqw
  let hwB (i : ι) := DeGiorgi.MemW1pWitness.restrict Metric.isOpen_ball hBΩ (hw i)
  have hcoll := Sobolev.Euclidean.quadratic_weakGrad_columns_ae_eq_of_ae_eq
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall) sdiff_subset
    hq hwB hqw (fun _ y => A y)
  have hcoll' : eq =ᵐ[volume.restrict (B \ S)] ew :=
    hcoll.mono fun x hx => Finset.sum_congr rfl fun j _ => hx j
  have hminB : (∫ x in B, ew x) ≤ ∫ x in B, eq x := by
    have h := integral_congr_ae hcoll'
    rw [setIntegral_sdiff Metric.isClosed_closedBall.measurableSet hiq hSB,
      setIntegral_sdiff Metric.isClosed_closedBall.measurableSet hiw hSB] at h
    linarith
  have hsumq := weakMapMetricDensity_integral_eq_sum (Subset.rfl) hq hK A hA hqK hpos
  rw [← hsumq, integral_complex_annulus_eq_euclidean_annulus (fun x =>
    ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 0) : EuclideanSpace ℝ ι)‖ ^ 2 +
    ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 1) : EuclideanSpace ℝ ι)‖ ^ 2) r R] at hqE
  have hcollEq : (2 * ∫ z in Metric.ball (0 : ℂ) 1 \ Metric.closedBall 0 r,
      (A (w (Complex.orthonormalBasisOneI.repr z))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 0))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 0)) +
        A (w (Complex.orthonormalBasisOneI.repr z))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 1))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad (Complex.orthonormalBasisOneI.repr z) 1))) / 2) =
      ∫ x in B \ Metric.closedBall 0 r, ew x := by
    rw [integral_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [ew, weakMapMetricDensity, Fin.sum_univ_two] using
      integral_complex_collar_eq_euclidean_collar ew r 1
  rw [hcollEq] at hqE
  have hsplit := integral_ball_add_collar ew (hrR.le.trans hR1.le) hiw
  change (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ew x) ≤ _
  linarith

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Replacement/HoleFilling.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/HoleFilling.lean ======
section


noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff

open Manifold
open scoped Manifold

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι]

open DifferentialGeometry.Analysis

theorem exists_weak_energy_hole_filling_factor
    (g : SmoothRiemannianMetric I M) {Φ : M → EuclideanSpace ℝ ι}
    (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ Φ)
    {ρ : EuclideanSpace ℝ ι → M} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hρ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ ι) I ∞ ρ U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse ρ Φ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ 0 ≤ C / (1 + C) ∧ C / (1 + C) < 1 ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))), IsOpen Ω →
      ∀ (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι)
        (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) Ω),
      (∀ᵐ x ∂volume.restrict Ω, w x ∈ range Φ) →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Ω →
      ∀ R : ℝ, 0 < R → R < 1 →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
        ∑ j : Fin 2, pullbackMetricCoefficients g ρ (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) < ε →
      (∀ (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ι)
        (hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (Metric.ball 0 1)),
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1),
          q x ∈ range Φ) →
        (q =ᵐ[volume.restrict
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 \ Metric.closedBall 0 R)] w) →
        (∑ j : Fin 2, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          pullbackMetricCoefficients g ρ (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
        ∑ j : Fin 2, ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          pullbackMetricCoefficients g ρ (q x)
            (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))) →
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2),
        ∑ j : Fin 2, pullbackMetricCoefficients g ρ (w x)
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
          (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))) ≤
        C / (1 + C) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R,
          ∑ j : Fin 2, pullbackMetricCoefficients g ρ (w x)
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hw i).weakGrad x j)) := by
  let K := range Φ
  let A := pullbackMetricCoefficients g ρ
  have hK : IsCompact K := isCompact_range hΦ.continuous
  have hA : ContinuousOn A K :=
    (contDiffOn_pullback_metric_coefficients g hU hρ).continuousOn.mono hΦU
  have hpos : ∀ y ∈ K, ∀ v, 0 ≤ A y v v :=
    fun y _ v => metric_inner_self_nonneg g (ρ y) _
  obtain ⟨Λ₀, hΛ₀⟩ := hK.bddAbove_image
    ((@continuous_norm (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)
      inferInstance).comp_continuousOn hA)
  let Λ := max Λ₀ 0
  have hΛ : ∀ y ∈ K, ‖A y‖ ≤ Λ := fun y hy =>
    (hΛ₀ (mem_image_of_mem _ hy)).trans (le_max_left _ _)
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  have hret : ContDiffOn ℝ ∞ (Φ ∘ ρ) U := (hΦ.comp_contMDiffOn hρ).contDiffOn
  have hretK : MapsTo (Φ ∘ ρ) U K := fun y _ => mem_range_self _
  have hretfix : ∀ y ∈ K, (Φ ∘ ρ) y = y := by
    rintro y ⟨p, rfl⟩
    exact congrArg Φ (hleft p)
  obtain ⟨V, T, L, hV, hKV, _, _, hT, _, _, hL, hTK, hfix⟩ :=
    exists_contDiff_retraction_extension_fderiv_bound hK hU hΦU (Φ ∘ ρ) hret hretK hretfix
  obtain ⟨η, hη, hηV⟩ := hK.exists_thickening_subset_open hV hKV
  have htube : ∀ p ∈ K, Metric.ball p η ⊆ V :=
    fun p hp => (Metric.ball_subset_thickening hp η).trans hηV
  obtain ⟨C₀, hC₀, hcoercive⟩ :=
    exists_weak_gradient_norm_sq_le_pullback_metric_on_ball g hΦ hU hρ hΦU hleft
  let κ : ℝ := (C₀ : ℝ) ^ 2
  have hκ : 0 < κ := sq_pos_of_pos (by exact_mod_cast hC₀)
  let ε := η ^ 2 / (8 * Real.pi * κ)
  let C := 40 * Λ * Real.pi ^ 2 * L ^ 2 * κ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hden : 0 < 1 + C := by positivity
  refine ⟨ε, C, by dsimp only [ε]; positivity, hC, div_nonneg hC hden.le,
    (div_lt_one hden).mpr (by linarith), ?_⟩
  intro Ω hΩ w hw hwK hball R hR hR1 hsmallE hmin
  let ew := weakMapMetricDensity A hw
  let nw := fun x =>
    ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 0) : EuclideanSpace ℝ ι)‖ ^ 2 +
    ‖(WithLp.toLp 2 (fun i => (hw i).weakGrad x 1) : EuclideanSpace ℝ ι)‖ ^ 2
  let S := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R \ Metric.closedBall 0 (R / 2)
  have hBΩ : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR1.le)).trans hball
  have hwKR : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R), w x ∈ K :=
    ae_restrict_of_ae_restrict_of_subset hBΩ hwK
  have hiw : IntegrableOn ew (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    integrable_weakMapMetricDensity hBΩ hw hK A hA hwKR
  have hG (j : Fin 2) : MemLp (fun x =>
      (WithLp.toLp 2 (fun i => (hw i).weakGrad x j) : EuclideanSpace ℝ ι)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)) :=
    MemLp.of_eval_piLp fun i => ((hw i).weakGrad_component_memLp j).mono_measure
      (Measure.restrict_mono_set volume hBΩ)
  have hin : IntegrableOn nw (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    (hG 0).norm.integrable_sq.add (hG 1).norm.integrable_sq
  have hcoer : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R),
      nw x ≤ κ * ew x := by
    have h0 := hcoercive 2 Ω hΩ w hw hwK 0 R
      ((Metric.closedBall_subset_closedBall hR1.le).trans hball) 0
    have h1 := hcoercive 2 Ω hΩ w hw hwK 0 R
      ((Metric.closedBall_subset_closedBall hR1.le).trans hball) 1
    filter_upwards [h0, h1] with x hx0 hx1
    simpa only [nw, ew, weakMapMetricDensity, Fin.sum_univ_two, mul_add] using
      add_le_add hx0 hx1
  have hNann : (∫ x in S, nw x) ≤ κ * ∫ x in S, ew x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hin.mono_set sdiff_subset)
      ((hiw.mono_set sdiff_subset).const_mul κ)
      (ae_restrict_of_ae_restrict_of_subset sdiff_subset hcoer)
  have hhalf : R / 2 < R := by linarith
  have hsplit := integral_ball_add_collar ew hhalf.le hiw
  have hEhalf0 : 0 ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2), ew x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball hhalf.le) hwKR] with x hx
    exact Finset.sum_nonneg fun j _ => hpos (w x) hx _
  have hEann : (∫ x in S, ew x) ≤ ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ew x := by
    linarith
  have hNball := hNann.trans (mul_le_mul_of_nonneg_left hEann hκ.le)
  have hratio : 4 * Real.pi * R / (R - R / 2) = 8 * Real.pi := by
    field_simp
    ring
  have hsmall : (4 * Real.pi * R / (R - R / 2)) * (∫ x in S, nw x) < η ^ 2 := by
    rw [hratio]
    apply (mul_le_mul_of_nonneg_left hNball (by positivity : 0 ≤ 8 * Real.pi)).trans_lt
    have hs : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ew x) <
        η ^ 2 / (8 * Real.pi * κ) := hsmallE
    have ht := (lt_div_iff₀ (by positivity : 0 < 8 * Real.pi * κ)).mp hs
    nlinarith
  have hhole := weak_energy_ball_le_annulus_of_minimal hK hV hKV T hT hTK hfix hL
    hΩ hw hwK hball (by positivity : 0 < R / 2) hhalf hR1 hη htube
    A hA hpos hΛ hΛ0 hsmall hmin
  have hfactor : 4 * Λ * ((5 * Real.pi ^ 2 * R / (R - R / 2)) * L ^ 2) * κ = C := by
    have hradius : 5 * Real.pi ^ 2 * R / (R - R / 2) = 10 * Real.pi ^ 2 := by
      field_simp
      ring
    rw [hradius]
    dsimp only [C]
    ring
  have hstep : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2), ew x) ≤
      C * ∫ x in S, ew x := by
    have hc : 0 ≤ 4 * Λ * ((5 * Real.pi ^ 2 * R / (R - R / 2)) * L ^ 2) := by
      have hd := sub_pos.mpr hhalf
      positivity
    have ht := hhole.trans (mul_le_mul_of_nonneg_left hNann hc)
    rwa [← mul_assoc, hfactor] at ht
  have hfinal : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2), ew x) ≤
      C / (1 + C) * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ew x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
      (show (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2), ew x) * (1 + C) ≤
        C * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R, ew x from by nlinarith)
  exact hfinal

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/HoleFilling.lean ======
