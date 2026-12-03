-- Adapted from: here:o007
import Submission.Lib.NormalizedDilation.Projection

open Filter Set MeasureTheory Function
open scoped ENNReal Topology

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

noncomputable def cumulative (μ : Measure ℝ) (r : ℝ) : ℝ := (μ (Iio r)).toReal

theorem measurable_cumulative (μ : Measure ℝ) : Measurable (cumulative μ) :=
  ENNReal.measurable_toReal.comp
    (show Monotone (fun r : ℝ ↦ μ (Iio r)) from fun _ _ h ↦ measure_mono (Iio_subset_Iio h)).measurable

/-- A flat part of a cumulative function below a specified cut has zero measure.
Using the left cumulative includes atoms at their proper ranks. -/
theorem cumulative_preimage_cut (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) :
    cumulative μ ⁻¹' Iio (cumulative μ r) =ᵐ[μ] Iio r := by
  let B := {s : ℝ | s < r ∧ μ (Iio s) = μ (Iio r)}
  obtain ⟨d, hd, hcount, hcover⟩ := exists_countable_subset_mem_closure_inter_Iic B
  have hnull (s : ℝ) (hs : s ∈ B) : μ (Ico s r) = 0 := by
    have heq : Ico s r = Iio r \ Iio s := by ext; simp
    rw [heq, measure_sdiff (Iio_subset_Iio hs.1.le) measurableSet_Iio.nullMeasurableSet
      (measure_ne_top _ _), hs.2, tsub_self]
  have hB : μ B = 0 := by
    apply measure_mono_null (t := ⋃ s ∈ d, Ico s r)
    · intro x hx
      have hne : (closure (d ∩ Iic x)).Nonempty := ⟨x, hcover x hx⟩
      obtain ⟨s, hs, hsx⟩ := hne.of_closure
      exact mem_iUnion₂.mpr ⟨s, hs, hsx, hx.1⟩
    · exact (measure_biUnion_null_iff hcount).mpr fun s hs ↦ hnull s (hd hs)
  filter_upwards [compl_mem_ae_iff.mpr hB] with x hx
  change cumulative μ x < cumulative μ r ↔ x < r
  rw [cumulative, cumulative, ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)]
  constructor
  · exact fun h ↦ lt_of_not_ge fun hge ↦ h.not_ge (measure_mono (Iio_subset_Iio hge))
  · exact fun h ↦ (measure_mono (Iio_subset_Iio h.le)).lt_of_ne (fun heq ↦ hx ⟨h, heq⟩)

/-- Further reweighting can be done before or after the old rank is replaced by its cumulative. -/
theorem map_cumulative_cut {μ ν : Measure ℝ} [IsFiniteMeasure μ] (hν : ν ≪ μ) (r : ℝ) :
    (ν.map (cumulative μ)) (Iio (cumulative μ r)) = ν (Iio r) := by
  rw [Measure.map_apply (measurable_cumulative _) measurableSet_Iio]
  exact measure_congr (hν.ae_le (cumulative_preimage_cut _ r))

theorem rankMarginal_map_rankChange (t : ℝ) (μ ν : Measure Entry) (c : Bool) :
    rankMarginal (ν.map (rankChange t μ)) c =
      (rankMarginal ν c).map (cumulative (rankMarginal μ c)) := by
  have hs : MeasurableSet {u : Entry | u.2.1 = c} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  delta rankMarginal
  rw [Measure.restrict_map (measurable_rankChange _ _) hs,
    Measure.map_map (g := fun u : Entry ↦ u.2.2) (measurable_snd.comp measurable_snd)
      (measurable_rankChange _ _),
    Measure.map_map (f := fun u : Entry ↦ u.2.2) (measurable_cumulative _) (measurable_snd.comp measurable_snd)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem hs] with u hu
  change cumulative (rankMarginal μ u.2.1) u.2.2 = cumulative (rankMarginal μ c) u.2.2
  rw [show u.2.1 = c from hu]

theorem rankMarginal_ac {μ ν : Measure Entry} (h : μ ≪ ν) (c : Bool) :
    rankMarginal μ c ≪ rankMarginal ν c :=
  (h.restrict _).map (measurable_snd.comp measurable_snd)

theorem densityChange_mul {t s : ℝ} (ht : 0 < t) (μ : Measure Entry) :
    densityChange t * (densityChange s ∘ rankChange t μ) = densityChange (t*s) := by
  funext u
  change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ht.le), div_mul_div_comm,
    ← Real.exp_add]
  congr 2
  simp [rankChange]
  ring

noncomputable def rescale (t : ℝ) (P : Measure Entry) : Measure Entry :=
  let μ := P.withDensity (densityChange t)
  μ.map (rankChange t μ)

/-- Composition works even for empirical ranks: each successive cumulative
tests exactly the same lower cut, up to null sets. -/
theorem rescale_rescale {t s : ℝ} (ht : 0 < t) (P : Measure Entry)
    [IsFiniteMeasure (P.withDensity (densityChange t))] :
    rescale s (rescale t P) = rescale (t*s) P := by
  let μ := P.withDensity (densityChange t)
  let ν := P.withDensity (densityChange (t*s))
  have hμν : μ.withDensity (densityChange s ∘ rankChange t μ) = ν := by
    rw [show μ = _ from rfl, ← withDensity_mul _ (measurable_densityChange t)
      ((measurable_densityChange s).comp (measurable_rankChange t μ)), densityChange_mul ht]
  have hν : ν ≪ μ := hμν ▸ withDensity_absolutelyContinuous _ _
  have hr (c : Bool) (r : ℝ) :
      (rankMarginal (ν.map (rankChange t μ)) c)
          (Iio (cumulative (rankMarginal μ c) r)) = rankMarginal ν c (Iio r) := by
    have : IsFiniteMeasure (rankMarginal μ c) := (μ.restrict _).isFiniteMeasure_map _
    rw [rankMarginal_map_rankChange]
    exact map_cumulative_cut (rankMarginal_ac hν c) r
  change ((Measure.map (rankChange t μ) μ).withDensity (densityChange s)).map
    (rankChange s ((Measure.map (rankChange t μ) μ).withDensity (densityChange s))) = _
  rw [withDensity_map_eq μ (measurable_rankChange t μ) (measurable_densityChange s), hμν,
    Measure.map_map (measurable_rankChange _ _) (measurable_rankChange _ _)]
  change Measure.map _ ν = Measure.map (rankChange (t*s) ν) ν
  congr 1
  funext u
  change ((u.1.1/t/s,u.1.2),u.2.1, ((rankMarginal _ u.2.1)
    (Iio (cumulative (rankMarginal μ _) _))).toReal) = _
  rw [div_div, hr]
  rfl

end Submission.Lib.NormalizedDilation
