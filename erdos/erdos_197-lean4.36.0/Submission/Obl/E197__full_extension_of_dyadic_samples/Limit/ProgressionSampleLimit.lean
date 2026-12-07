import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionSpectra
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProductIntegrals
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionSampleLimit.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter _root_.MeasureTheory
open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Erdos197

private noncomputable def phaseSampleFiniteMeasure (base : Measure (ℝ × PhaseProduct))
    (weight : ℝ × PhaseProduct → ℝ) (hweight : Integrable weight base)
    (hnonneg : ∀ point, 0 ≤ weight point) : FiniteMeasure (ℝ × PhaseProduct) :=
  ⟨base.withDensity (fun point ↦ ENNReal.ofReal (weight point)),
    isFiniteMeasure_withDensity
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg)).mp hweight.hasFiniteIntegral).ne⟩

private theorem integral_phaseSampleFiniteMeasure {base : Measure (ℝ × PhaseProduct)}
    {weight : ℝ × PhaseProduct → ℝ} {hweight : Integrable weight base}
    {hnonneg : ∀ point, 0 ≤ weight point} (hmeas : Measurable weight)
    (test : ℝ × PhaseProduct → ℝ) :
    ∫ point, test point ∂(phaseSampleFiniteMeasure base weight hweight hnonneg).toMeasure =
      ∫ point, weight point * test point ∂base := by
  change ∫ point, test point ∂base.withDensity (fun point ↦ ENNReal.ofReal (weight point)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]

theorem tendsto_progressionCount_phaseSample_of_tendsto_sum (haar : Measure PhaseProduct)
    [IsFiniteMeasure haar] {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (frequency : ℕ → PhaseProduct)
    (hweak : ∀ (test : ℝ × PhaseProduct → ℝ), Continuous test → HasCompactSupport test →
      Tendsto (fun index ↦ (∑' entry : ℤ, if 0 < entry then
        test (phaseSample (scale index) (frequency index) entry) else 0) / scale index) atTop
        (𝓝 (∫ point, test point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar)))
    (first middle last : ℝ × PhaseProduct → ℝ)
    (hcontinuous : ∀ weight ∈ ({first, middle, last} : Set (ℝ × PhaseProduct → ℝ)),
      Continuous weight)
    (hbound : ∀ weight ∈ ({first, middle, last} : Set (ℝ × PhaseProduct → ℝ)),
      ∀ point, weight point ∈ Icc 0 1)
    (hcompact : ∀ weight ∈ ({first, middle} : Set (ℝ × PhaseProduct → ℝ)),
      HasCompactSupport weight)
    {bound : ℝ} (hsupport : ∀ weight ∈ ({first, middle} : Set (ℝ × PhaseProduct → ℝ)),
      ∀ point, weight point ≠ 0 → point.1 ∈ Ioo 0 bound) :
    let base := (volume : Measure ℝ).prod haar
    let sample := fun index ↦ phaseSample (scale index) (frequency index)
    Tendsto (fun index ↦ progressionCount (scale index) (first ∘ sample index)
      (middle ∘ sample index) (last ∘ sample index)) atTop
      (𝓝 (∫ pair, first pair.1 * middle pair.2 * last (progressionReflection pair.1 pair.2)
        ∂base.prod base)) := by
  classical
  let base := (volume : Measure ℝ).prod haar
  let sample := fun index ↦ phaseSample (scale index) (frequency index)
  let window (index : ℕ) := Finset.Icc (1 : ℤ) ⌊bound * scale index⌋
  have hwindow {weight : ℝ × PhaseProduct → ℝ} (hw : weight ∈
      ({first, middle} : Set (ℝ × PhaseProduct → ℝ))) {index : ℕ} {entry : ℤ}
      (hne : weight (sample index entry) ≠ 0) : entry ∈ window index := by
    have hband := hsupport weight hw _ hne
    change (entry : ℝ) / scale index ∈ Ioo 0 bound at hband
    refine Finset.mem_Icc.mpr ⟨?_, Int.le_floor.mpr ((div_lt_iff₀ (hscale index)).mp hband.2).le⟩
    have hpos : (0 : ℝ) < entry := (div_pos_iff_of_pos_right (hscale index)).mp hband.1
    have : (0 : ℤ) < entry := by exact_mod_cast hpos
    omega
  have hint {weight : ℝ × PhaseProduct → ℝ} (hw : weight ∈
      ({first, middle} : Set (ℝ × PhaseProduct → ℝ))) : Integrable weight base := by
    apply Continuous.integrable_of_hasCompactSupport _ (hcompact _ hw)
    exact hcontinuous _ (by simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢; tauto)
  have hn {weight : ℝ × PhaseProduct → ℝ} (hw : weight ∈
      ({first, middle} : Set (ℝ × PhaseProduct → ℝ))) (point : ℝ × PhaseProduct) :
      0 ≤ weight point :=
    (hbound _ (by simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢; tauto) point).1
  let tilt (weight : ℝ × PhaseProduct → ℝ)
      (hw : weight ∈ ({first, middle} : Set (ℝ × PhaseProduct → ℝ))) :=
    phaseSampleFiniteMeasure base weight (hint hw) (hn hw)
  let atom (weight : ℝ × PhaseProduct → ℝ) (index : ℕ) (entry : ℤ) :=
    Real.toNNReal (weight (sample index entry) / scale index)
  have hatom {weight : ℝ × PhaseProduct → ℝ} (hw : weight ∈
      ({first, middle} : Set (ℝ × PhaseProduct → ℝ))) (index : ℕ) (entry : ℤ) :
      (atom weight index entry : ℝ) = weight (sample index entry) / scale index :=
    Real.coe_toNNReal _ (div_nonneg (hn hw _) (hscale index).le)
  have htested {weight : ℝ × PhaseProduct → ℝ} (hw : weight ∈
      ({first, middle} : Set (ℝ × PhaseProduct → ℝ))) (test : (ℝ × PhaseProduct) →ᵇ ℝ) :
      Tendsto (fun index ↦ ∑ entry ∈ window index,
        (atom weight index entry : ℝ) * test (sample index entry)) atTop
        (𝓝 (∫ point, test point ∂(tilt weight hw).toMeasure)) := by
    have hc := hcontinuous weight (by simp only [mem_insert_iff, mem_singleton_iff] at hw ⊢; tauto)
    let weighted : ℝ × PhaseProduct → ℝ := fun point ↦ weight point * test point
    rw [integral_phaseSampleFiniteMeasure hc.measurable]
    have hrestrict : (∫ point, weighted point ∂(volume.restrict (Ioi (0 : ℝ))).prod haar) =
        ∫ point, weighted point ∂base := by
      rw [Measure.restrict_prod_eq_prod_univ, ← integral_indicator
        (measurableSet_Ioi.prod MeasurableSet.univ)]
      apply integral_congr_ae
      filter_upwards [] with point
      by_cases hp : point ∈ Ioi (0 : ℝ) ×ˢ (univ : Set PhaseProduct)
      · exact indicator_of_mem hp _
      · rw [indicator_of_notMem hp]
        by_contra hne
        apply hp
        exact ⟨(hsupport weight hw point (fun hzero ↦ hne (by simp [weighted, hzero]))).1,
          mem_univ _⟩
    have hlim := hweak weighted (hc.mul test.continuous) (hcompact weight hw).mul_right
    rw [hrestrict] at hlim
    refine hlim.congr (fun index ↦ ?_)
    rw [tsum_eq_sum (s := window index) (fun entry hout ↦ ?_), Finset.sum_div]
    · refine Finset.sum_congr rfl fun entry hentry ↦ ?_
      have hpos : 0 < entry := (by decide : (0 : ℤ) < 1).trans_le (Finset.mem_Icc.mp hentry).1
      rw [ite_eq_left hpos, hatom hw]
      dsimp [weighted, sample]
      ring
    · have hzero : weight (sample index entry) = 0 := by
        by_contra hne
        exact hout (hwindow hw hne)
      change (if 0 < entry then weight (sample index entry) * test (sample index entry)
        else 0) = 0
      simp [hzero]
  let test : ((ℝ × PhaseProduct) × (ℝ × PhaseProduct)) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun pair ↦ last (progressionReflection pair.1 pair.2),
        (hcontinuous _ (by simp)).comp (by unfold progressionReflection; fun_prop)⟩ 2 (by
      intro left right
      change |last (progressionReflection left.1 left.2) -
        last (progressionReflection right.1 right.2)| ≤ 2
      have hl := hbound last (by simp) (progressionReflection left.1 left.2)
      have hr := hbound last (by simp) (progressionReflection right.1 right.2)
      exact abs_le.mpr ⟨by linarith [hl.1, hr.2], by linarith [hl.2, hr.1]⟩)
  have hfirst : first ∈ ({first, middle} : Set (ℝ × PhaseProduct → ℝ)) := by simp
  have hmiddle : middle ∈ ({first, middle} : Set (ℝ × PhaseProduct → ℝ)) := by simp
  have hlim := tendsto_sum_mul_prod_of_tendsto_integral window window sample sample
    (atom first) (atom middle) (tilt first hfirst) (tilt middle hmiddle)
    (htested hfirst) (htested hmiddle) test
  have hmeasure : (∫ pair, test pair ∂(tilt first hfirst).toMeasure.prod
      (tilt middle hmiddle).toMeasure) =
      ∫ pair, first pair.1 * middle pair.2 * test pair ∂base.prod base := by
    have hdom : Integrable (fun pair ↦ first pair.1 * middle pair.2 * test pair) (base.prod base) :=
      ((hint hfirst).mul_prod (hint hmiddle)).mul_bdd test.continuous.aestronglyMeasurable
        (ae_of_all _ fun pair ↦ test.norm_coe_le_norm pair)
    rw [integral_prod _ (test.integrable (μ := (tilt first hfirst).toMeasure.prod
      (tilt middle hmiddle).toMeasure)), integral_prod _ hdom]
    rw [integral_phaseSampleFiniteMeasure (hcontinuous first (by simp)).measurable]
    apply integral_congr_ae
    filter_upwards [] with point
    rw [integral_phaseSampleFiniteMeasure (hcontinuous middle (by simp)).measurable,
      ← integral_const_mul]
    simp only [mul_assoc]
  rw [hmeasure] at hlim
  refine hlim.congr (fun index ↦ ?_)
  change _ = progressionCount (scale index) (first ∘ sample index) (middle ∘ sample index)
    (last ∘ sample index)
  rw [progressionCount, tsum_eq_sum (s := (window index) ×ˢ (window index)) (fun pair hout ↦ ?_),
    Finset.sum_product, Finset.sum_div]
  · refine Finset.sum_congr rfl fun left _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun right _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [hatom hfirst, hatom hmiddle, show sample index (progressionReflection left right) = _
      from phaseSample_progressionReflection _ _ _ _]
    change (_ / _) * (_ / _) * last _ = _
    ring
  · dsimp only [Function.comp_apply]
    by_cases hleft : first (sample index pair.1) = 0
    · simp only [hleft, zero_mul]
    by_cases hright : middle (sample index pair.2) = 0
    · simp only [hright, mul_zero, zero_mul]
    exact (hout (Finset.mem_product.mpr ⟨hwindow hfirst hleft, hwindow hmiddle hright⟩)).elim

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
