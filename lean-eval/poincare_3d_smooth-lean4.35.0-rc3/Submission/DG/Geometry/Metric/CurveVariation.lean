-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Variation/Comparison.lean, DifferentialGeometry/Analysis/Calculus/Variation/Lipschitz.lean, DifferentialGeometry/Geometry/Metric/CurveDistance.lean, DifferentialGeometry/Geometry/Metric/CurveVariation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Submission.DG.Geometry.Metric.CurveLength
import Submission.DG.Geometry.Metric.ScalarCurveComparison
import Submission.DG.Topology.Connected.FiniteEDistance
import Submission.DG.Geometry.Metric.CurveVariation.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Variation/Comparison.lean ======
section




noncomputable section

open Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {f : ℝ → X} {ν : ℝ → Y} {s : Set ℝ}


theorem eVariationOn_le_of_dist_le
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ dist (ν x) (ν y)) :
    eVariationOn f s ≤ eVariationOn ν s := by
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans (eVariationOn.sum_le hu hs)
  simp only [edist_dist]
  exact ENNReal.ofReal_le_ofReal (h _ (hs _) _ (hs _))



theorem eVariationOn_Icc_le_of_dist_le_sub {v : ℝ → ℝ} (hv : Monotone v)
    (h : ∀ x y, x ≤ y → dist (f x) (f y) ≤ v y - v x) (a b : ℝ) :
    eVariationOn f (Icc a b) ≤ ENNReal.ofReal (v b - v a) := by
  have hb : eVariationOn f (Icc a b) ≤ eVariationOn v (Icc a b) := by
    apply eVariationOn_le_of_dist_le
    intro x _ y _
    rcases le_total x y with hxy | hyx
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hv hxy)), neg_sub]
      exact h x y hxy
    · rw [dist_comm (f x) (f y), dist_comm (v x) (v y)]
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hv hyx)), neg_sub]
      exact h y x hyx
  exact hb.trans_eq (by simpa only [univ_inter] using
    (hv.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b))

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Variation/Comparison.lean ======

-- ====== begin DifferentialGeometry/Analysis/Calculus/Variation/Lipschitz.lean ======
section









noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis

section

variable {X : Type*} [PseudoEMetricSpace X] {f : ℝ → X} {C : ℝ≥0}

theorem eVariationOn_Icc_le_of_lipschitz (hf : LipschitzWith C f) (a b : ℝ) :
    eVariationOn f (Icc a b) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  simpa only [Function.comp_id, eVariationOn_id_Icc] using
    hf.lipschitzOnWith.comp_eVariationOn_le (g := id) (s := Icc a b) (mapsTo_univ _ _)

theorem eVariationOn_Icc_ne_top_of_lipschitz (hf : LipschitzWith C f) (a b : ℝ) :
    eVariationOn f (Icc a b) ≠ ⊤ :=
  ne_top_of_le_ne_top (by finiteness) (eVariationOn_Icc_le_of_lipschitz hf a b)


theorem lipschitz_variationOnFromTo (hf : LipschitzWith C f) (a : ℝ) :
    LipschitzWith C (variationOnFromTo f univ a) := by
  have hloc : LocallyBoundedVariationOn f univ := hf.locallyBoundedVariationOn univ
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, variationOnFromTo.sub_right hloc (mem_univ _) (mem_univ _) (mem_univ _)]
  wlog hxy : y ≤ x generalizing x y
  · rw [variationOnFromTo.eq_neg_swap, abs_neg, dist_comm]
    exact this y x (le_of_not_ge hxy)
  rw [variationOnFromTo.eq_of_le f univ hxy, univ_inter, ENNReal.abs_toReal]
  have h := ENNReal.toReal_mono (by finiteness)
    (eVariationOn_Icc_le_of_lipschitz hf y x)
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hxy), Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hxy)] using h

theorem edist_le_ofReal_variationOnFromTo (hf : LipschitzWith C f) (a : ℝ) (x y : ℝ) :
    edist (f x) (f y) ≤
      ENNReal.ofReal |variationOnFromTo f univ a x - variationOnFromTo f univ a y| := by
  have hloc : LocallyBoundedVariationOn f univ := hf.locallyBoundedVariationOn univ
  wlog hxy : y ≤ x generalizing x y
  · rw [edist_comm, abs_sub_comm]
    exact this y x (le_of_not_ge hxy)
  have hV : variationOnFromTo f univ a x - variationOnFromTo f univ a y =
      (eVariationOn f (Icc y x)).toReal := by
    rw [variationOnFromTo.sub_right hloc (mem_univ _) (mem_univ _) (mem_univ _),
      variationOnFromTo.eq_of_le f univ hxy, univ_inter]
  calc edist (f x) (f y)
      = edist (f y) (f x) := edist_comm _ _
    _ ≤ eVariationOn f (Icc y x) := eVariationOn.edist_le f ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩
    _ = ENNReal.ofReal ((eVariationOn f (Icc y x)).toReal) :=
        (ENNReal.ofReal_toReal (eVariationOn_Icc_ne_top_of_lipschitz hf y x)).symm
    _ = ENNReal.ofReal (variationOnFromTo f univ a x - variationOnFromTo f univ a y) := by
        rw [hV]
    _ = ENNReal.ofReal |variationOnFromTo f univ a x - variationOnFromTo f univ a y| := by
        rw [abs_of_nonneg (by rw [hV]; exact ENNReal.toReal_nonneg)]

end

section

variable {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {C : ℝ≥0}

theorem dist_le_variationOnFromTo_dist (hf : LipschitzWith C f) (a x y : ℝ) :
    dist (f x) (f y) ≤ dist (variationOnFromTo f univ a x) (variationOnFromTo f univ a y) := by
  have hloc : LocallyBoundedVariationOn f univ := hf.locallyBoundedVariationOn univ
  rw [Real.dist_eq, variationOnFromTo.sub_right hloc (mem_univ _) (mem_univ _) (mem_univ _)]
  wlog hxy : y ≤ x generalizing x y
  · rw [variationOnFromTo.eq_neg_swap, abs_neg, dist_comm]
    exact this y x (le_of_not_ge hxy)
  rw [variationOnFromTo.eq_of_le f univ hxy, univ_inter, ENNReal.abs_toReal]
  exact BoundedVariationOn.dist_le (eVariationOn_Icc_ne_top_of_lipschitz hf y x)
    ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩



theorem deriv_variationOnFromTo_nonneg (hf : LipschitzWith C f) (a x : ℝ) :
    0 ≤ deriv (variationOnFromTo f univ a) x := by
  have hm : Monotone (variationOnFromTo f univ a) :=
    fun _ _ h => variationOnFromTo.monotoneOn (hf.locallyBoundedVariationOn univ)
      (mem_univ a) (mem_univ _) (mem_univ _) h
  exact hm.deriv_nonneg

end

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Variation/Lipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveDistance.lean ======
section










noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory Filter
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [PreconnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianDistance_le_curveLength (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    {a b : ℝ} (hab : a ≤ b) :
    (riemannianEDistOf g (γ a) (γ b)).toReal ≤ riemannianCurveLength g γ a b := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : MetricSpace M := EMetricSpace.toMetricSpace DifferentialGeometry.Analysis.edist_ne_top_of_preconnected
  have hγ' : LipschitzWith C γ := hγ
  let ν : ℝ → ℝ := fun t => dist (γ a) (γ t)
  have hν : LipschitzWith C ν := by
    simpa only [one_mul, ν, Function.comp_def] using! (LipschitzWith.dist_right (γ a)).comp hγ'
  have hνac := hν.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
  have hae : ∀ᵐ t ∂volume, deriv ν t ≤ riemannianCurveSpeed g γ t := by
    filter_upwards [ae_mdifferentiableAt_riemannian_curve g hγ, hν.ae_differentiableAt_real]
      with t ht hνt
    apply (le_abs_self _).trans (abs_deriv_le_of_riemannian_distance_bound g ht hνt ?_)
    intro y
    change |dist (γ a) (γ y) - dist (γ a) (γ t)| ≤ (edist (γ t) (γ y)).toReal
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    simpa only [dist_comm] using abs_dist_sub_le (γ y) (γ t) (γ a)
  let : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using ((isCompact_uIcc : IsCompact (uIcc a b)).measure_lt_top (μ := volume))⟩
  have hspeed : IntervalIntegrable (riemannianCurveSpeed g γ) volume a b :=
    (integrableOn_riemannianCurveSpeed g hγ (uIcc a b)).intervalIntegrable
  have hle := intervalIntegral.integral_mono_ae hab hνac.intervalIntegrable_deriv hspeed hae
  rw [hνac.integral_deriv_eq_sub] at hle
  have hlen : (∫ t in a..b, riemannianCurveSpeed g γ t) = riemannianCurveLength g γ a b := by
    rw [riemannianCurveLength_eq_integral g hγ,
      intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [hlen] at hle
  change (edist (γ a) (γ b)).toReal ≤ _
  simpa only [ν, dist_self, sub_zero, edist_dist, ENNReal.toReal_ofReal dist_nonneg] using hle

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/CurveVariation.lean ======
section









noncomputable section

open Bundle Manifold Set DifferentialGeometry MeasureTheory Filter
open DifferentialGeometry.Analysis
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

variable [FiniteDimensional ℝ E] [CompactSpace M] [PreconnectedSpace M]



theorem riemannianCurveVariation_eq_elength (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (a b : ℝ) : riemannianCurveVariation g γ a b = riemannianCurveELength g γ a b := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : MetricSpace M := EMetricSpace.toMetricSpace edist_ne_top_of_preconnected
  have hγ' : LipschitzWith C γ := hγ
  change eVariationOn γ (Icc a b) = riemannianCurveELength g γ a b
  by_cases hab : a ≤ b
  · have hspeed (x y : ℝ) : IntervalIntegrable (riemannianCurveSpeed g γ) volume x y := by
      let : IsFiniteMeasure (volume.restrict (uIcc x y)) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using
          ((isCompact_uIcc : IsCompact (uIcc x y)).measure_lt_top (μ := volume))⟩
      exact (integrableOn_riemannianCurveSpeed g hγ (uIcc x y)).intervalIntegrable
    have hlen (x y : ℝ) (hxy : x ≤ y) :
        (∫ t in x..y, riemannianCurveSpeed g γ t) = riemannianCurveLength g γ x y := by
      rw [riemannianCurveLength_eq_integral g hγ, intervalIntegral.integral_of_le hxy,
        integral_Icc_eq_integral_Ioc]
    apply le_antisymm
    · let F : ℝ → ℝ := fun x => ∫ t in a..x, riemannianCurveSpeed g γ t
      have hF (x y : ℝ) : F y - F x = ∫ t in x..y, riemannianCurveSpeed g γ t := by
        have h := intervalIntegral.integral_add_adjacent_intervals (hspeed a x) (hspeed x y)
        dsimp only [F]
        linarith
      have hm : Monotone F := by
        intro x y hxy
        have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hxy (riemannianCurveSpeed_nonneg g γ)
        rw [← hF] at h
        exact sub_nonneg.mp h
      have hbound (x y : ℝ) (hxy : x ≤ y) : dist (γ x) (γ y) ≤ F y - F x := by
        rw [hF, hlen x y hxy]
        have h := riemannianDistance_le_curveLength g hγ hxy
        change (edist (γ x) (γ y)).toReal ≤ _ at h
        simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using h
      have hvar := eVariationOn_Icc_le_of_dist_le_sub hm hbound a b
      rw [hF, hlen a b hab, riemannianCurveLength,
        ENNReal.ofReal_toReal (riemannianCurveELength_ne_top_of_lipschitz g hγ a b)] at hvar
      exact hvar
    · let V := variationOnFromTo γ univ a
      have hV : LipschitzWith C V := lipschitz_variationOnFromTo hγ' a
      have hVac := hV.lipschitzOnWith.absolutelyContinuousOnInterval (a := a) (b := b)
      have hae : ∀ᵐ t ∂volume, riemannianCurveSpeed g γ t ≤ deriv V t := by
        filter_upwards [ae_mdifferentiableAt_riemannian_curve g hγ, hV.ae_differentiableAt_real]
          with t ht hVt
        have hd := riemannianCurveSpeed_le_abs_deriv_of_distance_bound g ht hVt (fun y => by
          have h := dist_le_variationOnFromTo_dist hγ' a t y
          change edist (γ t) (γ y) ≤ _
          rw [edist_dist]
          apply ENNReal.ofReal_le_ofReal
          simpa only [V, Real.dist_eq, abs_sub_comm] using h)
        simpa only [V, abs_of_nonneg (deriv_variationOnFromTo_nonneg hγ' a t)] using hd
      have hle := intervalIntegral.integral_mono_ae hab (hspeed a b) hVac.intervalIntegrable_deriv hae
      rw [hlen a b hab, hVac.integral_deriv_eq_sub] at hle
      have hVvalue : V b - V a = (eVariationOn γ (Icc a b)).toReal := by
        dsimp only [V]
        rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le γ univ hab,
          univ_inter]
      rw [hVvalue] at hle
      exact (ENNReal.toReal_le_toReal (riemannianCurveELength_ne_top_of_lipschitz g hγ a b)
        (eVariationOn_Icc_ne_top_of_lipschitz hγ' a b)).mp hle
  · simp only [riemannianCurveELength, Icc_eq_empty_of_lt (lt_of_not_ge hab),
      eVariationOn.subsingleton γ Set.subsingleton_empty, Measure.restrict_empty, lintegral_zero_measure]


theorem riemannianCurveLength_eq_variation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : ℝ → M} {C : ℝ≥0}
    (hγ : ∀ x y, riemannianEDistOf g (γ x) (γ y) ≤ (C : ℝ≥0∞) * edist x y)
    (a b : ℝ) : riemannianCurveLength g γ a b = (riemannianCurveVariation g γ a b).toReal := by
  rw [riemannianCurveVariation_eq_elength g hγ, riemannianCurveLength]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/CurveVariation.lean ======
