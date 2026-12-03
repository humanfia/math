module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/RankDensity.lean.

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankNormalization
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.VectorSpace
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

theorem countable_setOf_pos_measure_rank_eq {support : Set ℝ} {rank : ℝ → ℝ}
    (hrank : Measurable rank) :
    {value : ℝ | 0 < volume {point ∈ support | rank point = value}}.Countable := by
  convert Measure.countable_meas_level_set_pos (μ := (volume : Measure ℝ).restrict support)
    hrank using 1
  ext value
  change 0 < volume (support ∩ {point | rank point = value}) ↔
    0 < (volume.restrict support) {point | rank point = value}
  rw [Measure.restrict_apply (measurableSet_eq_fun hrank measurable_const), inter_comm]

theorem exists_isCompact_pos_measure_rank_eq_zero_of_not_ae_pos {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ} (hrank : Measurable rank)
    (hnot : ¬ ∀ᵐ time ∂(volume : Measure ℝ).restrict support,
      0 < volume {point ∈ support | rank point = rank time}) :
    ∃ part : Set ℝ, IsCompact part ∧ part ⊆ support ∧ 0 < volume part ∧
      ∀ value : ℝ, volume {point ∈ part | rank point = value} = 0 := by
  let atoms := {value : ℝ | 0 < volume {point ∈ support | rank point = value}}
  have hatoms : atoms.Countable := countable_setOf_pos_measure_rank_eq hrank
  let diffuse := support \ rank ⁻¹' atoms
  have hdiffuse : MeasurableSet diffuse := hsupport.diff (hrank hatoms.measurableSet)
  have hpos : 0 < volume diffuse := by
    by_contra! hnonpos
    apply hnot
    apply (ae_restrict_iff' hsupport).mpr
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp hnonpos)]
      with point hpoint hmem
    by_contra hzero
    exact hpoint ⟨hmem, hzero⟩
  obtain ⟨part, hpart, hcompact, hpartPos⟩ := hdiffuse.exists_lt_isCompact hpos
  refine ⟨part, hcompact, hpart.trans sdiff_subset, hpartPos, fun value ↦ ?_⟩
  by_cases hvalue : value ∈ atoms
  · have hempty : {point ∈ part | rank point = value} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro point ⟨hpoint, heq⟩
      apply (hpart hpoint).2
      change rank point ∈ atoms
      rw [heq]
      exact hvalue
    rw [hempty, measure_empty]
  · have hzero : volume {point ∈ support | rank point = value} = 0 :=
      nonpos_iff_eq_zero.mp (not_lt.mp hvalue)
    refine measure_mono_null (t := {point ∈ support | rank point = value}) ?_ hzero
    rintro point ⟨hpoint, heq⟩
    exact ⟨(hpart hpoint).1, heq⟩

private theorem tendsto_volume_rescaled_inter {sites : Set ℝ} {center : ℝ}
    (hcenter : Tendsto (fun radius ↦ volume (sites ∩ Metric.closedBall center radius) /
      volume (Metric.closedBall center radius)) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun radius : ℝ ↦ volume (Ioo (1 : ℝ) 2 ∩
      (fun time ↦ center + radius * time) ⁻¹' sites)) (𝓝[>] 0) (𝓝 1) := by
  let window := Ioo (1 : ℝ) 2
  have hwindow : volume window = 1 := by norm_num [window, Real.volume_Ioo]
  have hlimit := Measure.tendsto_addHaar_inter_smul_one_of_density_one volume sites center hcenter
    window measurableSet_Ioo (by simp [hwindow]) (by simp [hwindow])
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with radius hradius
  have hpos : 0 < radius := hradius
  let source := window ∩ (fun time ↦ center + radius * time) ⁻¹' sites
  have hregion : sites ∩ ({center} + radius • window) = {center} + radius • source := by
    simp only [singleton_add, ← image_smul, image_image]
    ext point
    constructor
    · rintro ⟨hsite, time, htime, rfl⟩
      exact ⟨time, ⟨htime, hsite⟩, rfl⟩
    · rintro ⟨time, htime, rfl⟩
      exact ⟨htime.2, time, htime.1, rfl⟩
  have hscale (region : Set ℝ) :
      volume ({center} + radius • region) = ENNReal.ofReal radius * volume region := by
    rw [singleton_add, image_add_left, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume hpos.le, Module.finrank_self, pow_one]
  rw [hregion, hscale, hscale, hwindow, mul_one, mul_comm,
    ENNReal.mul_div_cancel_right (by positivity : ENNReal.ofReal radius ≠ 0) ENNReal.ofReal_ne_top]

private theorem quasiMeasurePreserving_affine_pair (center : ℝ) {radius : ℝ}
    (hradius : radius ≠ 0) :
    QuasiMeasurePreserving
      (fun pair : ℝ × ℝ ↦ (center + radius * pair.1, center + radius * pair.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let product : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  have hscale := Measure.quasiMeasurePreserving_smul product hradius
  have htranslate := measurePreserving_add_left product (center, center)
  exact htranslate.quasiMeasurePreserving.comp hscale

private theorem volume_rescaled_rank_level_eq_zero {sites : Set ℝ} {rank : ℝ → ℝ}
    (hrank : Measurable rank) (center : ℝ) {radius : ℝ} (hradius : radius ≠ 0)
    (hatom : ∀ value, volume {point ∈ sites | rank point = value} = 0)
    (value : ℝ) :
    (volume.restrict (Ioo (1 : ℝ) 2 ∩ (fun time ↦ center + radius * time) ⁻¹' sites))
      ((fun time ↦ rank (center + radius * time)) ⁻¹' {value}) = 0 := by
  have hpath : QuasiMeasurePreserving (fun time : ℝ ↦ center + radius * time)
      volume volume := by
    simpa only [smul_eq_mul, add_comm center] using
      quasiMeasurePreserving_smul_add (volume : Measure ℝ) hradius center
  have hmeas : Measurable (fun time ↦ rank (center + radius * time)) := by fun_prop
  rw [Measure.restrict_apply (hmeas (measurableSet_singleton value))]
  apply measure_mono_null (t := (fun time ↦ center + radius * time) ⁻¹'
    {point ∈ sites | rank point = value})
  · exact fun _ hmem ↦ ⟨hmem.2.2, hmem.1⟩
  · exact hpath.preimage_null (hatom value)

theorem exists_tendsto_volume_uniform_rank_of_diffuse_reflection {sites : Set ℝ}
    (hsites : MeasurableSet sites) (hpos : volume sites ≠ 0) {rank : ℝ → ℝ}
    (hrank : Measurable rank) (hatom : ∀ value, volume {point ∈ sites | rank point = value} = 0)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ sites → pair.2 ∈ sites → 2 * pair.2 - pair.1 ∈ sites →
        rank pair.2 ∉ uIoo (rank pair.1) (rank (2 * pair.2 - pair.1))) :
    ∃ (sets : ℕ → Set ℝ) (ranks : ℕ → ℝ → ℝ),
      (∀ index, MeasurableSet (sets index) ∧ sets index ⊆ Ioo (1 : ℝ) 2 ∧
        Measurable (ranks index) ∧
        Measure.map (ranks index) (volume.restrict (sets index)) =
          volume (sets index) • volume.restrict (Icc (0 : ℝ) 1)) ∧
      Tendsto (fun index ↦ volume (sets index)) atTop (𝓝 1) ∧
      (∀ index, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
        pair.1 ∈ sets index → pair.2 ∈ sets index → 2 * pair.2 - pair.1 ∈ sets index →
          ranks index pair.2 ∉ uIoo (ranks index pair.1) (ranks index (2 * pair.2 - pair.1))) := by
  have : (ae ((volume : Measure ℝ).restrict sites)).NeBot := ae_restrict_neBot.mpr hpos
  obtain ⟨center, hcenter⟩ := (Besicovitch.ae_tendsto_measure_inter_div volume sites).exists
  let radii := fun index : ℕ ↦ 1 / ((index : ℝ) + 1)
  have hposR (index : ℕ) : 0 < radii index := by dsimp [radii]; positivity
  have hradii : Tendsto radii atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hposR⟩
  let source := fun index : ℕ ↦ Ioo (1 : ℝ) 2 ∩
    (fun time ↦ center + radii index * time) ⁻¹' sites
  have hlimit : Tendsto (fun index ↦ volume (source index)) atTop (𝓝 1) :=
    (tendsto_volume_rescaled_inter hcenter).comp hradii
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (hlimit.eventually (Ioi_mem_nhds zero_lt_one))
  let sets := fun index : ℕ ↦ source (index + start)
  let path := fun (index : ℕ) (time : ℝ) ↦ center + radii (index + start) * time
  have hset (index : ℕ) : MeasurableSet (sets index) :=
    measurableSet_Ioo.inter (hsites.preimage (by change Measurable (path index); fun_prop))
  have hsub (index : ℕ) : sets index ⊆ Ioo (1 : ℝ) 2 := inter_subset_left
  have hpath (index : ℕ) : Measurable (path index) := by fun_prop
  have hnormalize (index : ℕ) := exists_monotone_map_eq_smul_restrict_Icc
    (sites := sets index) (hrank.comp (hpath index)) (ne_of_gt (hstart _ (by omega)))
    (ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono (hsub index)))
    (volume_rescaled_rank_level_eq_zero hrank center (hposR (index + start)).ne' hatom)
  choose transform hcontinuous hmonotone hmap using hnormalize
  refine ⟨sets, fun index ↦ transform index ∘ rank ∘ path index, fun index ↦
    ⟨hset index, hsub index, (hcontinuous index).measurable.comp (hrank.comp (hpath index)),
      hmap index⟩, hlimit.comp (tendsto_add_atTop_nat start), ?_⟩
  intro index
  filter_upwards [(quasiMeasurePreserving_affine_pair center (hposR (index + start)).ne').ae
    hreflect] with pair hpair hfirst hmiddle hlast
  have hexpand : 2 * path index pair.2 - path index pair.1 = path index (2 * pair.2 - pair.1) := by
    dsimp [path]
    ring
  change path index pair.1 ∈ sites → path index pair.2 ∈ sites →
    2 * path index pair.2 - path index pair.1 ∈ sites →
    rank (path index pair.2) ∉ uIoo (rank (path index pair.1))
      (rank (2 * path index pair.2 - path index pair.1)) at hpair
  rw [hexpand] at hpair
  have havoid := hpair hfirst.2 hmiddle.2 hlast.2
  simp only [uIoo, mem_Ioo, not_and_or, not_lt] at havoid
  rcases havoid with hlow | hhigh
  · intro hbetween
    exact (not_lt_of_ge (le_min ((hmonotone index) (hlow.trans (min_le_left ..)))
      ((hmonotone index) (hlow.trans (min_le_right ..))))) hbetween.1
  · intro hbetween
    exact (not_lt_of_ge (max_le ((hmonotone index) ((le_max_left ..).trans hhigh))
      ((hmonotone index) ((le_max_right ..).trans hhigh)))) hbetween.2

theorem exists_tendsto_volume_uniform_rank_of_not_ae_rank_atom {support : Set ℝ}
    (hsupport : MeasurableSet support) {rank : ℝ → ℝ} (hrank : Measurable rank)
    (hnot : ¬ ∀ᵐ time ∂(volume : Measure ℝ).restrict support,
      0 < volume {point ∈ support | rank point = rank time})
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ support → pair.2 ∈ support → 2 * pair.2 - pair.1 ∈ support →
        rank pair.2 ∉ uIoo (rank pair.1) (rank (2 * pair.2 - pair.1))) :
    ∃ (sets : ℕ → Set ℝ) (ranks : ℕ → ℝ → ℝ),
      (∀ index, MeasurableSet (sets index) ∧ sets index ⊆ Ioo (1 : ℝ) 2 ∧
        Measurable (ranks index) ∧
        Measure.map (ranks index) (volume.restrict (sets index)) =
          volume (sets index) • volume.restrict (Icc (0 : ℝ) 1)) ∧
      Tendsto (fun index ↦ volume (sets index)) atTop (𝓝 1) ∧
      (∀ index, ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
        pair.1 ∈ sets index → pair.2 ∈ sets index → 2 * pair.2 - pair.1 ∈ sets index →
          ranks index pair.2 ∉ uIoo (ranks index pair.1) (ranks index (2 * pair.2 - pair.1))) := by
  obtain ⟨part, hcompact, hsub, hpos, hatom⟩ :=
    exists_isCompact_pos_measure_rank_eq_zero_of_not_ae_pos hsupport hrank hnot
  exact exists_tendsto_volume_uniform_rank_of_diffuse_reflection hcompact.measurableSet
    hpos.ne' hrank hatom (hreflect.mono fun _ hpair hfirst hmiddle hlast ↦
      hpair (hsub hfirst) (hsub hmiddle) (hsub hlast))

end Submission.Obl.E197__half_arc_at_two_varying_ranks
