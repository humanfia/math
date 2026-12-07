-- Adapted from: here:o009
import Submission.Lib.RankedDilation

namespace Submission.Lib.RankInheritance

open Submission.Lib.RankedDilation
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

def dilationDensity (t x : ℝ) := ENNReal.ofReal (Real.exp (x - x / t) / t)

def reweighted (t : ℝ) (P : Law) :=
  (P : Measure Entry).withDensity fun u ↦ dilationDensity t u.1.1

def rankMap (μ : Measure Entry) (c : Bool) (v : ℝ) := (rankMarginal μ c (Iio v)).toReal

def dilatedEntry (t : ℝ) (P : Law) (u : Entry) : Entry :=
  ((u.1.1 / t, u.1.2), u.2.1, rankMap (reweighted t P) u.2.1 u.2.2)

theorem measurable_dilationDensity (t : ℝ) : Measurable (dilationDensity t) := by
  unfold dilationDensity
  fun_prop

theorem measurable_rankMap (μ : Measure Entry) (c : Bool) : Measurable (rankMap μ c) := by
  have hm : Monotone (fun r : ℝ ↦ rankMarginal μ c (Iio r)) :=
    fun _ _ h ↦ measure_mono (Iio_subset_Iio h)
  exact hm.measurable.ennreal_toReal

theorem measurable_dilatedEntry (t : ℝ) (P : Law) : Measurable (dilatedEntry t P) := by
  have hr : Measurable (fun u : Bool × ℝ ↦ rankMap (reweighted t P) u.1 u.2) :=
    measurable_from_prod_countable_right (measurable_rankMap _)
  exact ((measurable_fst.fst.div_const t).prodMk measurable_fst.snd).prodMk
    (measurable_snd.fst.prodMk (hr.comp measurable_snd))

theorem map_dilatedEntry (t : ℝ) (P : Law) :
    Measure.map (dilatedEntry t P) (reweighted t P) = dilate t P := rfl

theorem reweighted_prob {t : ℝ} {P Q : Law} (hQ : (Q : Measure Entry) = dilate t P) :
    IsProbabilityMeasure (reweighted t P) := by
  constructor
  have hm := measure_univ (μ := (Q : Measure Entry))
  rw [hQ, ← map_dilatedEntry, Measure.map_apply (measurable_dilatedEntry t P) MeasurableSet.univ,
    preimage_univ] at hm
  exact hm

theorem rankMap_mono_bound (μ : Measure Entry) [IsProbabilityMeasure μ] (c : Bool) :
    Monotone (rankMap μ c) ∧ ∀ r, rankMap μ c r ∈ Icc 0 1 := by
  let : IsFiniteMeasure (rankMarginal μ c) := (μ.restrict _).isFiniteMeasure_map _
  refine ⟨fun _ _ h ↦ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h)),
    fun r ↦ ⟨ENNReal.toReal_nonneg, ?_⟩⟩
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num : (0 : ℝ) ≤ 1)
  rw [ENNReal.ofReal_one]
  calc
    rankMarginal μ c (Iio r) ≤ rankMarginal μ c univ := measure_mono (subset_univ _)
    _ = μ {u | u.2.1 = c} := by
      rw [rankMarginal, Measure.map_apply measurable_snd.snd MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
    _ ≤ 1 := prob_le_one

theorem dilate_phase_marginal {P Q : Law} {haar : Measure Phase} [IsProbabilityMeasure haar]
    {t : ℝ} (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar)
    (hQ : (Q : Measure Entry) = dilate t P) :
    Measure.map (fun u : Entry ↦ u.1.2) Q = haar := by
  let ν := (expMeasure 1).withDensity (dilationDensity t)
  have hw : Measure.map Prod.fst (reweighted t P) = ν.prod haar := by
    rw [prod_withDensity_left (measurable_dilationDensity t), ← hbase]
    ext A hA
    rw [Measure.map_apply measurable_fst hA, withDensity_apply _ hA,
      setLIntegral_map (f := fun z : ℝ × Phase ↦ dilationDensity t z.1) hA
        ((measurable_dilationDensity t).comp measurable_fst) measurable_fst]
    exact withDensity_apply _ (measurable_fst hA)
  have hmap : Measure.map (fun u : Entry ↦ u.1.2) Q = ν univ • haar := by
    rw [hQ, ← map_dilatedEntry, Measure.map_map measurable_fst.snd (measurable_dilatedEntry t P)]
    change Measure.map (Prod.snd ∘ Prod.fst) _ = _
    rw [← Measure.map_map measurable_snd measurable_fst, hw, Measure.map_snd_prod]
  have hprob : IsProbabilityMeasure (Measure.map (fun u : Entry ↦ u.1.2) Q) := inferInstance
  have hmass := hprob.measure_univ
  rw [hmap, smul_apply, smul_eq_mul, measure_univ (μ := haar), mul_one] at hmass
  simpa [hmass] using hmap

theorem old_real_pos {P : Law} {haar : Measure Phase} [IsProbabilityMeasure haar]
    (hbase : Measure.map Prod.fst (P : Measure Entry) = (expMeasure 1).prod haar) :
    ∀ᵐ u ∂(P : Measure Entry), 0 < u.1.1 := by
  have hx : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), 0 < x
    rw [ae_withDensity_iff (f := exponentialPDF 1) ((measurable_exponentialPDFReal 1).ennreal_ofReal)]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := (volume : Measure ℝ)) (0 : ℝ))] with x hx hnonzero
    exact lt_of_le_of_ne (le_of_not_gt fun h ↦ hnonzero (exponentialPDF_of_neg h)) (Ne.symm hx)
  have hreal : Measure.map (fun u : Entry ↦ u.1.1) P = expMeasure 1 := by
    change Measure.map (Prod.fst ∘ Prod.fst) _ = _
    rw [← Measure.map_map measurable_fst measurable_fst, hbase, Measure.map_fst_prod, measure_univ,
      one_smul]
  exact ae_of_ae_map measurable_fst.fst.aemeasurable (hreal.symm ▸ hx)

end
end Submission.Lib.RankInheritance
