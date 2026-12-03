-- Adapted from: here:o007
import Submission.Lib.RankedDilation

open Filter MeasureTheory Set Function
open scoped ENNReal Topology

namespace Submission.Lib.NormalizedDilation

open Submission.Lib.RankedDilation

def projectEntry (i : ℕ → ℕ) (u : Entry) : Entry := ((u.1.1, project i u.1.2), u.2)

theorem continuous_projectEntry (i : ℕ → ℕ) : Continuous (projectEntry i) := by
  delta projectEntry project
  fun_prop

theorem continuous_projectLaw (i : ℕ → ℕ) : Continuous (projectLaw i) :=
  ProbabilityMeasure.continuous_map (continuous_projectEntry i)

theorem projectLaw_comp (i j : ℕ → ℕ) (P : Law) :
    projectLaw i (projectLaw j P) = projectLaw (j ∘ i) P := by
  apply ProbabilityMeasure.toMeasure_injective
  exact Measure.map_map (continuous_projectEntry i).measurable (continuous_projectEntry j).measurable

theorem factor_comp {a b c : Model} {i j : ℕ → ℕ} (hab : IsFactor a b i) (hbc : IsFactor b c j) :
    IsFactor a c (i ∘ j) := by
  obtain ⟨hab, hs, ho⟩ := hab
  obtain ⟨hbc, ht, hp⟩ := hbc
  refine ⟨?_, ?_, ?_⟩
  · change (fun p ↦ project j (project i p)) '' _ = _
    rw [← image_image (project j) (project i), hab, hbc]
  · change project j (project i _) = _
    rw [hs, ht]
  · intro p h d
    have hp' : project i p ∈ (b.group : Set Phase) := hab ▸ mem_image_of_mem _ h
    exact (ho p h d).trans (hp (project i p) hp' d)

theorem rankMarginal_map_projectEntry (μ : Measure Entry) (i : ℕ → ℕ) (c : Bool) :
    rankMarginal (μ.map (projectEntry i)) c = rankMarginal μ c := by
  have hs : MeasurableSet {u : Entry | u.2.1 = c} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const
  delta rankMarginal
  rw [Measure.restrict_map (continuous_projectEntry i).measurable hs,
    Measure.map_map (g := fun u : Entry ↦ u.2.2) (measurable_snd.comp measurable_snd) (continuous_projectEntry i).measurable]
  rfl

noncomputable def rankChange (t : ℝ) (μ : Measure Entry) (u : Entry) : Entry :=
  ((u.1.1 / t, u.1.2), u.2.1, (rankMarginal μ u.2.1 (Iio u.2.2)).toReal)

noncomputable def densityChange (t : ℝ) (u : Entry) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (u.1.1 - u.1.1/t)/t)

theorem measurable_densityChange (t : ℝ) : Measurable (densityChange t) := by
  unfold densityChange
  fun_prop

theorem measurable_rankChange (t : ℝ) (μ : Measure Entry) : Measurable (rankChange t μ) := by
  have hc : Measurable (fun z : Bool × ℝ ↦ (rankMarginal μ z.1 (Iio z.2)).toReal) := by
    apply measurable_from_prod_countable_right
    intro c
    have hmono : Monotone (fun r : ℝ ↦ rankMarginal μ c (Iio r)) :=
      fun _ _ h ↦ measure_mono (Iio_subset_Iio h)
    exact ENNReal.measurable_toReal.comp hmono.measurable
  exact ((measurable_fst.comp measurable_fst |>.div_const t).prodMk
    (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_snd).prodMk (hc.comp measurable_snd))

theorem withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {w : β → ℝ≥0∞} (hw : Measurable w) :
    (μ.map f).withDensity w = (μ.withDensity (w ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs)]
  exact setLIntegral_map hs hw hf

theorem map_dilate_eq (i : ℕ → ℕ) (t : ℝ) (P : Law) :
    (dilate t P).map (projectEntry i) = dilate t (projectLaw i P) := by
  let w := densityChange t
  let μ := (P : Measure Entry).withDensity w
  have hf := (continuous_projectEntry i).measurable
  change Measure.map (projectEntry i) (Measure.map (rankChange t μ) μ) =
    let μ' := ((P : Measure Entry).map (projectEntry i)).withDensity w
    Measure.map (rankChange t μ') μ'
  rw [withDensity_map_eq (P : Measure Entry) hf (measurable_densityChange t)]
  change _ = Measure.map (rankChange t (μ.map (projectEntry i))) (μ.map (projectEntry i))
  rw [Measure.map_map hf (measurable_rankChange _ _),
    Measure.map_map (measurable_rankChange _ _) hf]
  congr 1
  funext u
  simp only [comp_apply, projectEntry, rankChange, rankMarginal_map_projectEntry]

theorem accumulates_project {P Q : Law} (i : ℕ → ℕ) (h : Accumulates P Q) :
    Accumulates (projectLaw i P) (projectLaw i Q) := by
  obtain ⟨s, k, hk, hs, heq⟩ := h
  refine ⟨projectLaw i ∘ s, k, hk, (continuous_projectLaw i).continuousAt.tendsto.comp hs,
    fun j ↦ ?_⟩
  change Measure.map (projectEntry i) (s j : Measure Entry) = _
  rw [heq, map_dilate_eq]

theorem descends_trans_of_accumulates {a b c : Model}
    (hab : Descends a b) (hbc : Descends b c)
    (hacc : ∀ P Q : Law, Accumulates c.law P → Accumulates P Q → Accumulates c.law Q) :
    Descends a c := by
  obtain ⟨i, hab, ha⟩ := hab
  obtain ⟨j, hbc, hb⟩ := hbc
  refine ⟨i ∘ j, factor_comp hab hbc, hacc _ _ hb ?_⟩
  rw [← projectLaw_comp]
  exact accumulates_project j ha

end Submission.Lib.NormalizedDilation
