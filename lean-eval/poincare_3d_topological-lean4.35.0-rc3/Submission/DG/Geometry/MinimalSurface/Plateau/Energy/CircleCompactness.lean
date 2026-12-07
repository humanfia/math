-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/Subsequence.lean, DifferentialGeometry/Analysis/Sobolev/Interval/EnergyCompactness.lean, DifferentialGeometry/Topology/LoopSpace/CircleParameter.lean, DifferentialGeometry/Geometry/Metric/CurveEnergy/Composition.lean, DifferentialGeometry/Geometry/Metric/CurveEnergy/Compactness.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/CircleCompactness.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.DG.Analysis.Sobolev.Interval.TraceCompactness
import Submission.DG.Analysis.Calculus.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Submission.DG.Geometry.Metric.SmoothLipschitz
import Submission.DG.Geometry.Metric.LipschitzCurves
import Submission.DG.Geometry.Metric.CurveEnergy.Lipschitz
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.IntrinsicPolar
import Submission.DG.Topology.UniformConvergence

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/Subsequence.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem ae_exists_subseq_bounded_of_integral_bound
    {f : ℕ → X → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hpos : ∀ n, 0 ≤ᵐ[μ] f n) {B : ℝ} (hB : ∀ n, (∫ x, f n x ∂μ) ≤ B) :
    ∀ᵐ x ∂μ, ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧ ∀ n, f (σ n) x ≤ C := by
  let F : ℕ → X → ℝ≥0∞ := fun n x => ENNReal.ofReal (f n x)
  have hF (n : ℕ) : AEMeasurable (F n) μ := (hf n).aemeasurable.ennreal_ofReal
  have hbound (n : ℕ) : (∫⁻ x, F n x ∂μ) ≤ ENNReal.ofReal B := by
    rw [show (∫⁻ x, F n x ∂μ) = ENNReal.ofReal (∫ x, f n x ∂μ) from
      (ofReal_integral_eq_lintegral_ofReal (hf n) (hpos n)).symm]
    exact ENNReal.ofReal_le_ofReal (hB n)
  have hi : (∫⁻ x, liminf (fun n => F n x) atTop ∂μ) ≤ ENNReal.ofReal B :=
    (lintegral_liminf_le' hF).trans ((liminf_le_limsup).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hbound)))
  have hmeas : AEMeasurable (fun x => liminf (fun n => F n x) atTop) μ := by
    simp only [liminf_eq_iSup_iInf_of_nat]
    exact AEMeasurable.iSup fun n => AEMeasurable.biInf (s := {i : ℕ | n ≤ i})
      (to_countable _) (fun i _ => hF i)
  have hfinite := ae_lt_top' hmeas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi)
  filter_upwards [hfinite] with x hx
  let a : ℝ≥0∞ := liminf (fun n => F n x) atTop
  have ha : a ≠ ⊤ := hx.ne
  have hlt : a < ENNReal.ofReal (a.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal ha]
    exact ENNReal.lt_add_right ha (by simp)
  have hfreq : ∃ᶠ n in atTop, F n x < ENNReal.ofReal (a.toReal + 1) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  obtain ⟨σ, hσ, hσbound⟩ := extraction_of_frequently_atTop hfreq
  refine ⟨σ, a.toReal + 1, hσ, ?_⟩
  intro n
  have h := hσbound n
  exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < a.toReal + 1)).mp h)

end MeasureTheory

end

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/Subsequence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Interval/EnergyCompactness.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem norm_sub_sq_le_length_mul_integral_deriv_sq
    {f : ℝ → F} {K : ℝ≥0} (hf : LipschitzWith K f) {a b : ℝ} (hab : a ≤ b) :
    ‖f b - f a‖ ^ 2 ≤ (b - a) * ∫ t in Icc a b, ‖deriv f t‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hd : MemLp (deriv f) 2 μ := MemLp.of_bound (aestronglyMeasurable_deriv f _) K
    (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf)
  have hac := hf.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  have hnorm : ‖f b - f a‖ ≤ ∫ t, ‖deriv f t‖ ∂μ := by
    rw [← hac.integral_deriv_eq_sub_vector]
    calc
      _ ≤ ∫ t in uIoc a b, ‖deriv f t‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ = ∫ t, ‖deriv f t‖ ∂μ := by
        rw [uIoc_of_le hab]
        exact integral_Icc_eq_integral_Ioc.symm
  have hholder : (∫ t, ‖deriv f t‖ ∂μ) ≤
      Real.sqrt (b - a) * Real.sqrt (∫ t, ‖deriv f t‖ ^ 2 ∂μ) := by
    have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
      (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => ‖deriv f t‖)
      (by simpa using (memLp_const (p := 2) (μ := μ) (1 : ℝ)))
      (by simpa using hd.norm)
    simpa only [norm_one, norm_norm, one_mul, one_pow, integral_const, Measure.real, μ,
      Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one,
      Real.one_rpow, Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hnonneg : 0 ≤ ∫ t, ‖deriv f t‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc
    ‖f b - f a‖ ^ 2 ≤
        (Real.sqrt (b - a) * Real.sqrt (∫ t, ‖deriv f t‖ ^ 2 ∂μ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hholder) 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt hnonneg]

theorem tendstoUniformlyOn_of_ae_tendsto_of_curve_energy_bound
    (γ : ℕ → ℝ → F) (v : ℝ → F)
    (hLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (γ n))
    {a b B : ℝ} (hab : a < b)
    (hbound : ∀ n, (∫ t in Icc a b, ‖deriv (γ n) t‖ ^ 2) ≤ B)
    (hv : ContinuousOn v (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), Tendsto (fun n => γ n t) atTop (𝓝 (v t))) :
    TendstoUniformlyOn γ v atTop (Icc a b) := by
  have hordered (n : ℕ) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (γ n s) (γ n t) ≤ Real.sqrt (B * (t - s)) := by
    obtain ⟨K, hK⟩ := hLip n
    let : IsFiniteMeasure (volume.restrict (Icc a b)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hint : IntegrableOn (fun t => ‖deriv (γ n) t‖ ^ 2) (Icc a b) :=
      (MemLp.of_bound (aestronglyMeasurable_deriv (γ n) _)
        K (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hK)).norm.integrable_sq
    have h := norm_sub_sq_le_length_mul_integral_deriv_sq hK hst
    have hmono : (∫ z in Icc s t, ‖deriv (γ n) z‖ ^ 2) ≤ B :=
      (setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Icc_subset_Icc hs.1 ht.2))).trans (hbound n)
    have hsq : dist (γ n s) (γ n t) ^ 2 ≤ B * (t - s) := by
      rw [dist_comm, dist_eq_norm]
      exact h.trans ((mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hst)).trans_eq
        (mul_comm _ _))
    have hsqrt := Real.sqrt_le_sqrt hsq
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg] using hsqrt
  apply MeasureTheory.tendstoUniformlyOn_Icc_of_ae_tendsto_of_sqrt_dist_bound (B := B) hab ?_ hv hae
  intro n s hs t ht
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hordered n s t hs ht hst
  · simpa only [dist_comm (γ n t) (γ n s), abs_of_nonneg (sub_nonneg.mpr hts)] using
      hordered n t s ht hs hts

end DifferentialGeometry.Analysis

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis

variable {F : Type*} [NormedAddCommGroup F]

theorem tendsto_integral_curve_gap_sq_of_uniform_convergence
    {u v : ℕ → ℝ → F} {f : ℝ → F}
    (hu : ∀ n, Continuous (u n)) (hv : ∀ n, Continuous (v n))
    (huf : TendstoUniformlyOn u f atTop (Icc (0 : ℝ) 1))
    (hvf : TendstoUniformlyOn v f atTop (Icc (0 : ℝ) 1)) :
    Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1, ‖u n t - v n t‖ ^ 2) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro ε hε
    have hδ : 0 < Real.sqrt ε / 3 := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
    have huε := Metric.tendstoUniformlyOn_iff.mp huf (Real.sqrt ε / 3) hδ
    have hvε := Metric.tendstoUniformlyOn_iff.mp hvf (Real.sqrt ε / 3) hδ
    filter_upwards [huε, hvε] with n hun hvn
    have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ‖u n t - v n t‖ ^ 2 ≤ (2 * (Real.sqrt ε / 3)) ^ 2 := by
      have hdist : dist (u n t) (v n t) < 2 * (Real.sqrt ε / 3) := by
        have h := dist_triangle (u n t) (f t) (v n t)
        have h1 := hun t ht
        have h2 := hvn t ht
        rw [dist_comm (f t) (u n t)] at h1
        linarith
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [dist_eq_norm] using hdist.le) 2
    have hi : IntegrableOn (fun t => ‖u n t - v n t‖ ^ 2) (Icc (0 : ℝ) 1) :=
      (((hu n).sub (hv n)).norm.pow 2).integrableOn_Icc
    have hm := setIntegral_mono_on hi
      (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ∞)) measurableSet_Icc hb
    have hbound : (∫ t in Icc (0 : ℝ) 1, ‖u n t - v n t‖ ^ 2) ≤
        (2 * (Real.sqrt ε / 3)) ^ 2 := by
      simpa only [setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul] using hm
    exact hbound.trans_lt (by nlinarith [Real.sq_sqrt hε.le])

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Interval/EnergyCompactness.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/CircleParameter.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Analysis

theorem exists_circle_parameter_eq_of_mem_sphere {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) :
    ∃ t ∈ Icc (0 : ℝ) 1, circleMap 0 R (2 * Real.pi * t - Real.pi) = z := by
  have hmem : z ∈ range (circleMap 0 R) := by
    rw [range_circleMap]
    simpa only [abs_of_pos hR] using hz
  rw [← (periodic_circleMap 0 R).image_Ioc Real.two_pi_pos (-Real.pi)] at hmem
  obtain ⟨θ, hθ, hθz⟩ := hmem
  refine ⟨(θ + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [hθ.1]) (by positivity)
  · exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [hθ.2])
  · have heq : 2 * Real.pi * ((θ + Real.pi) / (2 * Real.pi)) - Real.pi = θ := by
      field_simp
      ring
    rwa [heq]

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/CircleParameter.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveEnergy/Composition.lean ======
section


section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.Geometry

variable {E M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem norm_deriv_comp_le_mul_riemannianCurveSpeed
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {P : M → F} {C : ℝ≥0}
    (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 P)
    (hC : ∀ p (v : TangentSpace 𝓘(ℝ, E) p),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) P p v : F)‖ ≤ C * Real.sqrt (g.inner p v v))
    {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    ‖deriv (P ∘ γ) t‖ ≤ C * riemannianCurveSpeed g γ t := by
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E))
    (I'' := 𝓘(ℝ, F)) t (hP.mdifferentiableAt one_ne_zero) hγ (1 : ℝ)
  have hcoord : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (P ∘ γ) t (1 : ℝ) = deriv (P ∘ γ) t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := P ∘ γ) (x := t)
  have hder := hcoord.symm.trans hchain
  rw [hder]
  exact hC (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1)

variable [FiniteDimensional ℝ E] [T3Space M] [CompleteSpace F]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_curve_energy_bound_of_contMDiff_of_hasCompactSupport
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {P : M → F}
    (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 P) (hPc : HasCompactSupport P) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (γ : ℝ → M) (K : ℝ≥0),
      (∀ s t, riemannianEDistOf g (γ s) (γ t) ≤ (K : ℝ≥0∞) * edist s t) →
      LipschitzWith (C * K) (P ∘ γ) ∧
      (∀ᵐ t ∂volume, ‖deriv (P ∘ γ) t‖ ^ 2 ≤ (C : ℝ) ^ 2 * (riemannianCurveSpeed g γ t) ^ 2) ∧
      ∀ S : Set ℝ, IntegrableOn (fun t => (riemannianCurveSpeed g γ t) ^ 2) S →
        IntegrableOn (fun t => ‖deriv (P ∘ γ) t‖ ^ 2) S ∧
        (∫ t in S, ‖deriv (P ∘ γ) t‖ ^ 2) ≤
          (C : ℝ) ^ 2 * ∫ t in S, (riemannianCurveSpeed g γ t) ^ 2 := by
  obtain ⟨B, hB⟩ := exists_metric_mfderiv_bound_of_hasCompactSupport g hP hPc
  let C : ℝ≥0 := B + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hbound : ∀ p (v : TangentSpace 𝓘(ℝ, E) p),
      ‖(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) P p v : F)‖ ≤ C * Real.sqrt (g.inner p v v) := by
    intro p v
    exact (hB p v).trans (mul_le_mul_of_nonneg_right (by simp [C]) (Real.sqrt_nonneg _))
  have hdist := edist_map_le_of_metric_mfderiv_bound g hC hP hbound
  refine ⟨C, hC, ?_⟩
  intro γ K hγ
  have hLip : LipschitzWith (C * K) (P ∘ γ) := by
    intro s t
    exact (hdist (γ s) (γ t)).trans
      ((mul_le_mul_right (hγ s t) (C : ℝ≥0∞)).trans_eq (by rw [ENNReal.coe_mul, mul_assoc]))
  have hae : ∀ᵐ t ∂volume,
      ‖deriv (P ∘ γ) t‖ ^ 2 ≤ (C : ℝ) ^ 2 * (riemannianCurveSpeed g γ t) ^ 2 := by
    filter_upwards [ae_mdifferentiableAt_riemannian_curve g hγ] with t ht
    have h := norm_deriv_comp_le_mul_riemannianCurveSpeed g hP hbound ht
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  refine ⟨hLip, hae, ?_⟩
  intro S hi
  have hmeas : AEStronglyMeasurable (fun t => ‖deriv (P ∘ γ) t‖ ^ 2) (volume.restrict S) :=
    (aestronglyMeasurable_deriv (P ∘ γ) (volume.restrict S)).norm.pow 2
  have hri : IntegrableOn (fun t => (C : ℝ) ^ 2 * (riemannianCurveSpeed g γ t) ^ 2) S :=
    hi.const_mul ((C : ℝ) ^ 2)
  have hPi : IntegrableOn (fun t => ‖deriv (P ∘ γ) t‖ ^ 2) S := by
    apply hri.mono' hmeas
    filter_upwards [ae_restrict_of_ae (s := S) hae] with t ht
    simpa only [norm_pow, norm_norm] using ht
  refine ⟨hPi, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hPi hri (ae_restrict_of_ae hae)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveEnergy/Composition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveEnergy/Compactness.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [PseudoMetricSpace X]

theorem tendstoUniformlyOn_of_ae_tendsto_of_intrinsic_curve_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (γ : ℕ → ℝ → X) (v : ℝ → X)
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ s t,
      riemannianEDistOf g (ι (γ n s)) (ι (γ n t)) ≤ (K : ℝ≥0∞) * edist s t)
    {a b B : ℝ} (hab : a < b)
    (hint : ∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g (ι ∘ γ n) t) ^ 2) (Icc a b))
    (hbound : ∀ n, (∫ t in Icc a b, (riemannianCurveSpeed g (ι ∘ γ n) t) ^ 2) ≤ B)
    (hv : ContinuousOn v (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Icc a b), Tendsto (fun n => γ n t) atTop (𝓝 (v t))) :
    TendstoUniformlyOn γ v atTop (Icc a b) := by
  have hordered (n : ℕ) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (γ n s) (γ n t) ≤ Real.sqrt (B * (t - s)) := by
    obtain ⟨K, hK⟩ := hLip n
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    have h := riemannianEDistOf_toReal_sq_le_interval_energy g hK hst ((hint n).mono_set hsub)
    have hmono : (∫ z in Icc s t, (riemannianCurveSpeed g (ι ∘ γ n) z) ^ 2) ≤ B :=
      (setIntegral_mono_set (hint n) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall hsub)).trans (hbound n)
    have heq : (riemannianEDistOf g (ι (γ n s)) (ι (γ n t))).toReal =
        dist (γ n s) (γ n t) := by rw [← hι, ← dist_edist]
    rw [heq] at h
    have hsq : dist (γ n s) (γ n t) ^ 2 ≤ B * (t - s) :=
      h.trans ((mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hst)).trans_eq (mul_comm _ _))
    have hsqrt := Real.sqrt_le_sqrt hsq
    simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg] using hsqrt
  apply MeasureTheory.tendstoUniformlyOn_Icc_of_ae_tendsto_of_sqrt_dist_bound (B := B) hab ?_ hv hae
  intro n s hs t ht
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hordered n s t hs ht hst
  · simpa only [dist_comm (γ n t) (γ n s), abs_of_nonneg (sub_nonneg.mpr hts)] using
      hordered n t s ht hs hts

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveEnergy/Compactness.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/CircleCompactness.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem ae_exists_subseq_uniform_circle_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℕ → ℂ → M)
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ z z',
      riemannianEDistOf g (u n z) (u n z') ≤ (K : ℝ≥0∞) * edist z z')
    {r R B : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (u n) z) ≤ B) :
    ∀ᵐ ρ ∂volume.restrict (Icc r R),
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => u n (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) (Icc (0 : ℝ) 1)) ∧
      ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧ ∀ n,
        (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
          (fun s => u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) ≤ C := by
  choose K hK using hLip
  have hdata (n : ℕ) := integrableOn_and_integral_circle_speed_sq_le_disk_energy g (hK n) hr hrR
  let d : ℕ → ℝ → ℝ := fun n ρ => ∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
    (fun s => u n (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2
  have hb := MeasureTheory.ae_exists_subseq_bounded_of_integral_bound
    (fun n => (hdata n).2.1)
    (fun n => Eventually.of_forall fun ρ => integral_nonneg fun _ => sq_nonneg _)
    (fun n => ((hdata n).2.2).trans
      (mul_le_mul_of_nonneg_left (henergy n) (by have hR := hr.trans_le hrR; positivity)))
  filter_upwards [hb, ae_all_iff.mpr (fun n => (hdata n).1)] with ρ hρ hint
  exact ⟨hint, hρ⟩

theorem exists_radius_subseq_circle_energy_bound_and_ae_tendsto
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : ℕ → ℂ → M) (v : ℂ → M)
    (hLip : ∀ n, ∃ K : ℝ≥0, ∀ z z',
      riemannianEDistOf g (u n z) (u n z') ≤ (K : ℝ≥0∞) * edist z z')
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (henergy : ∀ n, (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (u n) z) ≤ B) :
    ∃ ρ ∈ Icc r R, ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) (Icc (0 : ℝ) 1)) ∧
      (∀ n, (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
        (fun s => u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t) ^ 2) ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        Tendsto (fun n => u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop
          (𝓝 (v (circleMap 0 ρ (2 * Real.pi * t - Real.pi))))) := by
  let μ := volume.restrict (Icc r R)
  have hμ : μ ≠ 0 := by
    intro h
    have hz := congrArg (fun m : Measure ℝ => m univ) h
    have hp : 0 < volume (Icc r R) := by simp [Real.volume_Icc, hrR]
    exact hp.ne' (by
      simpa only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hz)
  let : NeZero μ := ⟨hμ⟩
  have hb := ae_exists_subseq_uniform_circle_energy_bound g u hLip hr hrR.le henergy
  have hs : MeasurableSet {z : ℂ | ‖z‖ ∈ Icc r R} :=
    measurableSet_Icc.preimage continuous_norm.measurable
  have hc := Analysis.ae_ae_comp_circleMap_normalized
    ((ae_restrict_iff' hs).mp hae) hr (R := R)
  obtain ⟨ρ, hρ, hρb, hρc⟩ := (ae_restrict_mem measurableSet_Icc |>.and (hb.and hc)).exists
  obtain ⟨σ, C, hσ, hσb⟩ := hρb.2
  exact ⟨ρ, hρ, σ, C, hσ, fun n => hρb.1 (σ n), hσb,
    hρc.mono fun t ht => (ht (by
      change ‖circleMap 0 ρ (2 * Real.pi * t - Real.pi)‖ ∈ Icc r R
      simpa only [norm_circleMap_zero, abs_of_pos (hr.trans_le hρ.1)] using hρ)).comp
        hσ.tendsto_atTop⟩

end DifferentialGeometry.Geometry

end

end

section

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [PseudoMetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_radius_subseq_uniform_circle_convergence_of_paired_energy_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    (u : ℕ → ℂ → X) (v : ℂ → X) (q : ℕ → ℂ → F) (f : ℂ → F)
    (huLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (u n))
    (hqLip : ∀ n, ∃ K : ℝ≥0, LipschitzWith K (q n))
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hv : ContinuousOn v {z : ℂ | ‖z‖ ∈ Icc r R})
    (hf : ContinuousOn f {z : ℂ | ‖z‖ ∈ Icc r R})
    (huae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hqae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => q n z) atTop (𝓝 (f z)))
    (henergy : ∀ n,
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
        (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) ≤ B) :
    ∃ ρ ∈ Icc r R, ∃ (σ : ℕ → ℕ) (C : ℝ), StrictMono σ ∧
      (∀ n, IntegrableOn (fun t => (riemannianCurveSpeed g
        (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2)
          (Icc (0 : ℝ) 1)) ∧
      (∀ n, IntegrableOn (fun t =>
        ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2)
          (Icc (0 : ℝ) 1)) ∧
      (∀ n,
        (∫ t in Icc (0 : ℝ) 1, (riemannianCurveSpeed g
          (fun s => ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi)))) t) ^ 2) +
        (∫ t in Icc (0 : ℝ) 1,
          ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2) ≤ C) ∧
      TendstoUniformlyOn (fun n t => u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
        (fun t => v (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop (Icc (0 : ℝ) 1) ∧
      TendstoUniformlyOn (fun n t => q (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)))
        (fun t => f (circleMap 0 ρ (2 * Real.pi * t - Real.pi))) atTop (Icc (0 : ℝ) 1) := by
  classical
  choose Ku hKu using huLip
  choose Kq hKq using hqLip
  have hMLip (n : ℕ) : ∀ z z', riemannianEDistOf g (ι (u n z)) (ι (u n z')) ≤
      (Ku n : ℝ≥0∞) * edist z z' := by
    intro z z'
    rw [← hι]
    exact hKu n z z'
  let c : ℝ → ℝ → ℂ := fun ρ t => circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  have hc (ρ : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (c ρ) := by
    have hθ : LipschitzWith (Real.nnabs (2 * Real.pi))
        (fun t : ℝ => 2 * Real.pi * t - Real.pi) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
        Real.coe_nnabs, le_refl]
    exact ⟨_, (lipschitzWith_circleMap 0 ρ).comp hθ⟩
  let dU : ℕ → ℝ → ℝ := fun n ρ => ∫ t in Icc (0 : ℝ) 1,
    (riemannianCurveSpeed g (ι ∘ u n ∘ c ρ) t) ^ 2
  let dQ : ℕ → ℝ → ℝ := fun n ρ => ∫ t in Icc (0 : ℝ) 1,
    ‖deriv (q n ∘ c ρ) t‖ ^ 2
  have hdU (n : ℕ) := integrableOn_and_integral_circle_speed_sq_le_disk_energy g (hMLip n) hr hrR.le
  have hdQ (n : ℕ) := Analysis.integrableOn_integral_norm_sq_deriv_circleMap (hKq n) hr hrR.le
  have hQint (n : ℕ) (ρ : ℝ) : IntegrableOn (fun t => ‖deriv (q n ∘ c ρ) t‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
    obtain ⟨K, hK⟩ := hc ρ
    let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hLip := (hKq n).comp hK
    exact (MemLp.of_bound (aestronglyMeasurable_deriv (q n ∘ c ρ) _)
      (Kq n * K) (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hLip)).norm.integrable_sq
  have hdU0 (n : ℕ) (ρ : ℝ) : 0 ≤ dU n ρ := integral_nonneg fun _ => sq_nonneg _
  have hdQ0 (n : ℕ) (ρ : ℝ) : 0 ≤ dQ n ρ := integral_nonneg fun _ => sq_nonneg _
  have hUi (n : ℕ) : IntegrableOn (dU n) (Icc r R) := (hdU n).2.1
  have hQi (n : ℕ) : IntegrableOn (dQ n) (Icc r R) := hdQ n
  have hsumint (n : ℕ) : IntegrableOn (fun ρ => dU n ρ + dQ n ρ) (Icc r R) :=
    (hUi n).add (hQi n)
  have hsumbound (n : ℕ) : (∫ ρ in Icc r R, dU n ρ + dQ n ρ) ≤ (4 * Real.pi * R) * B := by
    rw [integral_add (hUi n) (hQi n)]
    have hqupper := Analysis.integral_norm_sq_deriv_circleMap_radial_le (hKq n) hr hrR.le
    have hqnonneg : 0 ≤ ∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hR : 0 < R := hr.trans hrR
    have hfactor : 2 * Real.pi * R ≤ 4 * Real.pi * R := by
      nlinarith [mul_pos Real.pi_pos hR]
    calc
      _ ≤ (4 * Real.pi * R) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
          (2 * Real.pi * R) *
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) :=
        add_le_add (hdU n).2.2 hqupper
      _ ≤ (4 * Real.pi * R) *
          ((∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
          (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2)) := by
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hqnonneg)
      _ ≤ _ := mul_le_mul_of_nonneg_left (henergy n) (by positivity)
  let μ := volume.restrict (Icc r R)
  have hμ : μ ≠ 0 := by
    intro h
    have hz := congrArg (fun m : Measure ℝ => m univ) h
    have hp : 0 < volume (Icc r R) := by simp [Real.volume_Icc, hrR]
    exact hp.ne' (by
      simpa only [μ, Measure.restrict_apply_univ, Measure.coe_zero, Pi.zero_apply] using hz)
  let : NeZero μ := ⟨hμ⟩
  have hb := MeasureTheory.ae_exists_subseq_bounded_of_integral_bound hsumint
    (fun n => Eventually.of_forall fun ρ => add_nonneg (hdU0 n ρ) (hdQ0 n ρ)) hsumbound
  have hs : MeasurableSet {z : ℂ | ‖z‖ ∈ Icc r R} :=
    measurableSet_Icc.preimage continuous_norm.measurable
  have huconv := Analysis.ae_ae_comp_circleMap_normalized
    ((ae_restrict_iff' hs).mp huae) hr (R := R)
  have hqconv := Analysis.ae_ae_comp_circleMap_normalized
    ((ae_restrict_iff' hs).mp hqae) hr (R := R)
  have htraceint := ae_all_iff.mpr (fun n => (hdU n).1)
  obtain ⟨ρ, hρ, hρb, hρint, hρu, hρq⟩ :=
    (ae_restrict_mem measurableSet_Icc |>.and (hb.and (htraceint.and (huconv.and hqconv)))).exists
  obtain ⟨σ, C, hσ, hσbound⟩ := hρb
  have hcloop (t : ℝ) : c ρ t ∈ {z : ℂ | ‖z‖ ∈ Icc r R} := by
    simpa only [mem_ofPred_eq, c, norm_circleMap_zero, abs_of_pos (hr.trans_le hρ.1)] using hρ
  obtain ⟨Kc, hKc⟩ := hc ρ
  have huAE : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n => u (σ n) (c ρ t)) atTop (𝓝 (v (c ρ t))) :=
    hρu.mono fun t ht => (ht (hcloop t)).comp hσ.tendsto_atTop
  have hqAE : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Tendsto (fun n => q (σ n) (c ρ t)) atTop (𝓝 (f (c ρ t))) :=
    hρq.mono fun t ht => (ht (hcloop t)).comp hσ.tendsto_atTop
  have huBound (n : ℕ) : dU (σ n) ρ ≤ C :=
    (le_add_of_nonneg_right (hdQ0 (σ n) ρ)).trans (hσbound n)
  have hqBound (n : ℕ) : dQ (σ n) ρ ≤ C :=
    (le_add_of_nonneg_left (hdU0 (σ n) ρ)).trans (hσbound n)
  have huCurveLip (n : ℕ) : ∃ K : ℝ≥0, ∀ s t,
      riemannianEDistOf g (ι (u (σ n) (c ρ s))) (ι (u (σ n) (c ρ t))) ≤
        (K : ℝ≥0∞) * edist s t := by
    have hcomp := (hKu (σ n)).comp hKc
    exact ⟨_, fun s t => by rw [← hι]; exact hcomp s t⟩
  refine ⟨ρ, hρ, σ, C, hσ, fun n => hρint (σ n), fun n => hQint (σ n) ρ,
    hσbound, ?_, ?_⟩
  · exact tendstoUniformlyOn_of_ae_tendsto_of_intrinsic_curve_energy_bound g ι hι
      (fun n => u (σ n) ∘ c ρ) (v ∘ c ρ) huCurveLip zero_lt_one
      (fun n => hρint (σ n)) huBound
      (hv.comp hKc.continuous.continuousOn (fun t _ => hcloop t)) huAE
  · exact Analysis.tendstoUniformlyOn_of_ae_tendsto_of_curve_energy_bound
      (fun n => q (σ n) ∘ c ρ) (f ∘ c ρ)
      (fun n => ⟨_, (hKq (σ n)).comp hKc⟩) zero_lt_one hqBound
      (hf.comp hKc.continuous.continuousOn (fun t _ => hcloop t)) hqAE

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M] [PseudoMetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_compact_probe_circle_recovery_data
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (ι : X → M) (hι : ∀ x y, edist x y = riemannianEDistOf g (ι x) (ι y))
    {P : M → F} (hP : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 P) (hPc : HasCompactSupport P)
    (ψ : F → M) {O : Set X} (hO : IsOpen O)
    (hleft : ∀ x ∈ O, ψ (P (ι x)) = ι x)
    (u : ℕ → ℂ → X) (V : ℂ → X) (q : ℕ → ℂ → F)
    (huLip : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (u n))
    (hqLip : ∀ n, ∃ L : ℝ≥0, LipschitzWith L (q n))
    {r R B : ℝ} (hr : 0 < r) (hrR : r < R)
    (hV : ContinuousOn V {z : ℂ | ‖z‖ ∈ Icc r R})
    (hVO : MapsTo V {z : ℂ | ‖z‖ ∈ Icc r R} O)
    {K : Set F} (hVK : MapsTo (fun z => P (ι (V z)))
      {z : ℂ | ‖z‖ ∈ Icc r R} (interior K))
    (huae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => u n z) atTop (𝓝 (V z)))
    (hqae : ∀ᵐ z ∂volume.restrict {z : ℂ | ‖z‖ ∈ Icc r R},
      Tendsto (fun n => q n z) atTop (𝓝 (P (ι (V z)))))
    (henergy : ∀ n,
      (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, diskMapEnergyDensity g (ι ∘ u n) z) +
        (∫ z in {z : ℂ | ‖z‖ ∈ Icc r R}, ‖fderiv ℝ (q n) z‖ ^ 2) ≤ B) :
    ∃ ρ ∈ Icc r R, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ Kp : ℕ → ℝ≥0, (∀ n, LipschitzWith (Kp n) (fun z => P (ι (u (σ n) z)))) ∧
      Tendsto (fun n => ∫ t in Icc (0 : ℝ) 1,
        ‖q (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi)) -
          P (ι (u (σ n) (circleMap 0 ρ (2 * Real.pi * t - Real.pi))))‖ ^ 2) atTop (𝓝 0) ∧
      (∃ D : ℝ, ∀ n, (∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => q (σ n) (circleMap 0 ρ (2 * Real.pi * s - Real.pi))) t‖ ^ 2 +
          ‖deriv (fun s => P (ι (u (σ n)
            (circleMap 0 ρ (2 * Real.pi * s - Real.pi))))) t‖ ^ 2) ≤ D) ∧
      (∀ᶠ n in atTop, MapsTo (fun z => P (ι (u (σ n) z))) (sphere (0 : ℂ) ρ) K) ∧
      (∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) ρ,
        ψ (P (ι (u (σ n) z))) = ι (u (σ n) z)) := by
  classical
  obtain ⟨CP, _, hCP⟩ := exists_riemannian_lipschitz_of_contMDiff_of_hasCompactSupport g hP hPc
  let Q : X → F := P ∘ ι
  have hQ : LipschitzWith CP Q := by
    intro x y
    exact (hCP (ι x) (ι y)).trans_eq (by rw [← hι])
  choose Cu hCu using huLip
  choose Cq hCq using hqLip
  have hQV : ContinuousOn (Q ∘ V) {z : ℂ | ‖z‖ ∈ Icc r R} :=
    hQ.continuous.comp_continuousOn hV
  obtain ⟨ρ, hρ, σ, C, hσ, huInt, hqInt, hsum, huUnif, hqUnif⟩ :=
    exists_radius_subseq_uniform_circle_convergence_of_paired_energy_bound
      g ι hι u V q (Q ∘ V) (fun n => ⟨Cu n, hCu n⟩) (fun n => ⟨Cq n, hCq n⟩)
      hr hrR hV hQV huae hqae henergy
  let c : ℝ → ℂ := fun t => circleMap 0 ρ (2 * Real.pi * t - Real.pi)
  have hρpos := hr.trans_le hρ.1
  have hc : Continuous c := by fun_prop
  have hcAnn (t : ℝ) : c t ∈ {z : ℂ | ‖z‖ ∈ Icc r R} := by
    simpa only [c, mem_ofPred_eq, norm_circleMap_zero, abs_of_pos hρpos] using hρ
  have hVcurve : ContinuousOn (V ∘ c) (Icc (0 : ℝ) 1) :=
    hV.comp hc.continuousOn (fun t _ => hcAnn t)
  have hQcurve : ContinuousOn (Q ∘ V ∘ c) (Icc (0 : ℝ) 1) :=
    hQ.continuous.comp_continuousOn hVcurve
  have hpUnif : TendstoUniformlyOn (fun n t => Q (u (σ n) (c t)))
      (fun t => Q (V (c t))) atTop (Icc (0 : ℝ) 1) :=
    hQ.uniformContinuous.comp_tendstoUniformlyOn huUnif
  have hpLip (n : ℕ) : LipschitzWith (CP * Cu (σ n)) (Q ∘ u (σ n)) :=
    hQ.comp (hCu (σ n))
  have hgap := Analysis.tendsto_integral_curve_gap_sq_of_uniform_convergence
    (fun n => (hCq (σ n)).continuous.comp hc)
    (fun n => (hpLip n).continuous.comp hc) hqUnif hpUnif
  have hpKcurve := hpUnif.eventually_mapsTo_of_isCompact isCompact_Icc hQcurve isOpen_interior
    (fun t _ => hVK (hcAnn t))
  have huOcurve := huUnif.eventually_mapsTo_of_isCompact isCompact_Icc hVcurve hO
    (fun t _ => hVO (hcAnn t))
  have hpK : ∀ᶠ n in atTop, MapsTo (fun z => P (ι (u (σ n) z))) (sphere (0 : ℂ) ρ) K := by
    filter_upwards [hpKcurve] with n hn z hz
    obtain ⟨t, ht, rfl⟩ := Analysis.exists_circle_parameter_eq_of_mem_sphere hρpos hz
    exact interior_subset (hn ht)
  have hboundary : ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) ρ,
      ψ (P (ι (u (σ n) z))) = ι (u (σ n) z) := by
    filter_upwards [huOcurve] with n hn z hz
    obtain ⟨t, ht, rfl⟩ := Analysis.exists_circle_parameter_eq_of_mem_sphere hρpos hz
    exact hleft _ (hn ht)
  obtain ⟨Ccurve, _, hcurve⟩ := exists_curve_energy_bound_of_contMDiff_of_hasCompactSupport g hP hPc
  have hcLip : ∃ L : ℝ≥0, LipschitzWith L c := by
    have hθ : LipschitzWith (Real.nnabs (2 * Real.pi))
        (fun t : ℝ => 2 * Real.pi * t - Real.pi) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq, sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
        Real.coe_nnabs, le_refl]
    exact ⟨_, (lipschitzWith_circleMap 0 ρ).comp hθ⟩
  obtain ⟨Lc, hLc⟩ := hcLip
  have hOrigLip (n : ℕ) : ∀ s t,
      riemannianEDistOf g (ι (u (σ n) (c s))) (ι (u (σ n) (c t))) ≤
        (Cu (σ n) * Lc : ℝ≥0∞) * edist s t := by
    intro s t
    rw [← hι]
    exact ((hCu (σ n)).comp hLc) s t
  have hpInt (n : ℕ) := (hcurve (ι ∘ u (σ n) ∘ c) (Cu (σ n) * Lc)
    (hOrigLip n)).2.2 (Icc (0 : ℝ) 1) (huInt n)
  have hbound (n : ℕ) : (∫ t in Icc (0 : ℝ) 1,
      ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2 +
        ‖deriv (fun s => P (ι (u (σ n) (c s)))) t‖ ^ 2) ≤
        (1 + (Ccurve : ℝ) ^ 2) * C := by
    have hu0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
        (riemannianCurveSpeed g (ι ∘ u (σ n) ∘ c) t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hq0 : 0 ≤ ∫ t in Icc (0 : ℝ) 1,
        ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hsum' := hsum n
    change (∫ t in Icc (0 : ℝ) 1,
      (riemannianCurveSpeed g (ι ∘ u (σ n) ∘ c) t) ^ 2) +
      (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2) ≤ C at hsum'
    have huB := (le_add_of_nonneg_right hq0).trans hsum'
    have hqB := (le_add_of_nonneg_left hu0).trans hsum'
    have hqi : IntegrableOn (fun t => ‖deriv (fun s => q (σ n) (c s)) t‖ ^ 2)
        (Icc (0 : ℝ) 1) := hqInt n
    have hpi : IntegrableOn (fun t => ‖deriv (fun s => P (ι (u (σ n) (c s)))) t‖ ^ 2)
        (Icc (0 : ℝ) 1) := (hpInt n).1
    rw [integral_add hqi hpi]
    exact (add_le_add hqB ((hpInt n).2.trans
      (mul_le_mul_of_nonneg_left huB (sq_nonneg _)))).trans_eq (by ring)
  exact ⟨ρ, hρ, σ, hσ, fun n => CP * Cu (σ n), hpLip, hgap,
    ⟨(1 + (Ccurve : ℝ) ^ 2) * C, hbound⟩, hpK, hboundary⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/CircleCompactness.lean ======
