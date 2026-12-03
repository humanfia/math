module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Group/RankAtomicity.lean.

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankIntervalPacking
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.RankDensity
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

private noncomputable abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private theorem measurePreserving_gridShear (slope : ℝ) :
    MeasurePreserving (fun pair : ℝ × ℝ ↦ (pair.1 + slope * pair.2, pair.2)) plane plane := by
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))
  have hshear : MeasurePreserving (fun pair : ℝ × ℝ ↦ (pair.1, pair.2 + slope * pair.1))
      plane plane := (MeasurePreserving.id volume).skew_product (by fun_prop)
        (Eventually.of_forall fun _ ↦ map_add_right_eq_self _ _)
  exact hswap.comp (hshear.comp hswap)

private theorem measurePreserving_gridPair (slope : ℝ) :
    MeasurePreserving (fun pair : ℝ × ℝ ↦ (pair.1 + slope * pair.2,
      pair.1 + slope * pair.2 + pair.2)) plane plane :=
  (measurePreserving_prod_add volume volume).comp (measurePreserving_gridShear slope)

private theorem quasiMeasurePreserving_gridPair {first second : ℝ} (hne : first ≠ second) :
    QuasiMeasurePreserving (fun pair : ℝ × ℝ ↦
      (pair.1 + first * pair.2, pair.1 + second * pair.2)) plane plane := by
  have hscale := MeasureTheory.QuasiMeasurePreserving.prodMap
    (MeasurePreserving.id (volume : Measure ℝ)).quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (sub_ne_zero.mpr hne.symm))
  have h := (measurePreserving_prod_add volume volume).quasiMeasurePreserving.comp
    (hscale.comp (measurePreserving_gridShear first).quasiMeasurePreserving)
  refine h.congr (Eventually.of_forall fun pair ↦ Prod.ext rfl ?_)
  change pair.1 + first * pair.2 + (second - first) * pair.2 = pair.1 + second * pair.2
  ring

private theorem measure_rankPairs_eq {sites : Set ℝ}
    {rank : ℝ → ℝ} (hrank : Measurable rank) (mass : ℝ≥0∞)
    (hmap : Measure.map rank (volume.restrict sites) = mass • volume.restrict (Icc (0 : ℝ) 1))
    {region : Set (ℝ × ℝ)} (hregion : MeasurableSet region) :
    plane ((sites ×ˢ sites) ∩ Prod.map rank rank ⁻¹' region) =
      ((mass • volume.restrict (Icc (0 : ℝ) 1)).prod
        (mass • volume.restrict (Icc (0 : ℝ) 1))) region := by
  have h := Measure.map_prod_map (volume.restrict sites) (volume.restrict sites) hrank hrank
  rw [hmap, Measure.prod_restrict] at h
  rw [h, Measure.map_apply (hrank.prodMap hrank) hregion,
    Measure.restrict_apply ((hrank.prodMap hrank) hregion), inter_comm]

private theorem measure_prod_restrict_rankStrip_le (distance : ℝ) :
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1)))
      {pair | |pair.1 - pair.2| < distance} ≤ ENNReal.ofReal (2 * distance) := by
  have hmeas : MeasurableSet {pair : ℝ × ℝ | |pair.1 - pair.2| < distance} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [Measure.prod_apply hmeas]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (2 * distance) ∂volume.restrict (Icc (0 : ℝ) 1) := by
      apply lintegral_mono
      intro value
      have hsub : Prod.mk value ⁻¹' {pair : ℝ × ℝ | |pair.1 - pair.2| < distance} ⊆
          Ioo (value - distance) (value + distance) := by
        intro point hpoint
        have h := abs_lt.mp (show |value - point| < distance from hpoint)
        exact ⟨by linarith, by linarith⟩
      refine (Measure.restrict_le_self _).trans ((measure_mono hsub).trans_eq ?_)
      rw [Real.volume_Ioo, show value + distance - (value - distance) = 2 * distance by ring]
    _ = _ := by simp [Real.volume_Icc]

private abbrev gridSize : ℕ := 2 ^ 13

private noncomputable abbrev gridPoint (pair : ℝ × ℝ) (index : ℤ) : ℝ :=
  pair.1 + (index / (gridSize : ℝ)) * pair.2

private noncomputable abbrev gridBox : Set (ℝ × ℝ) :=
  Ioo (23 / 16) (24 / 16) ×ˢ Ioo 0 (1 / 16)

private theorem gridPoint_mem_Ioo {pair : ℝ × ℝ} (hpair : pair ∈ gridBox) {index : ℤ}
    (hlo : -2 * (gridSize : ℤ) ≤ index) (hhi : index ≤ 4 * (gridSize : ℤ)) :
    gridPoint pair index ∈ Ioo (1 : ℝ) 2 := by
  have hlo' : -2 * (gridSize : ℝ) ≤ (index : ℝ) := by
    have hcast : (((-2 * (gridSize : ℤ) : ℤ) : ℝ) ≤ (index : ℝ)) := Int.cast_le.mpr hlo
    simpa only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast] using hcast
  have hhi' : (index : ℝ) ≤ 4 * (gridSize : ℝ) := by
    have hcast : (index : ℝ) ≤ ((4 * (gridSize : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hhi
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hcast
  have hsize : 0 < (gridSize : ℝ) := by positivity
  have hleft : -2 ≤ (index : ℝ) / gridSize := (le_div_iff₀ hsize).mpr hlo'
  have hright : (index : ℝ) / gridSize ≤ 4 := (div_le_iff₀ hsize).mpr hhi'
  obtain ⟨⟨hbase, hbase'⟩, hstep, hstep'⟩ := hpair
  have hlow := mul_le_mul_of_nonneg_right hleft hstep.le
  have hhigh := mul_le_mul_of_nonneg_right hright hstep.le
  change 1 < pair.1 + (index / (gridSize : ℝ)) * pair.2 ∧
    pair.1 + (index / (gridSize : ℝ)) * pair.2 < 2
  exact ⟨by linarith, by linarith⟩

private noncomputable def gridSamples (sites : Set ℝ) : Set (ℝ × ℝ) := gridBox ∩
  {pair | ∀ index : ℤ, -2 * (gridSize : ℤ) ≤ index → index ≤ 4 * (gridSize : ℤ) →
    gridPoint pair index ∈ sites}

private theorem measurableSet_gridSamples {sites : Set ℝ} (hsites : MeasurableSet sites) :
    MeasurableSet (gridSamples sites) := by
  refine (measurableSet_Ioo.prod measurableSet_Ioo).inter ?_
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun index ↦ ?_
  by_cases hlo : -2 * (gridSize : ℤ) ≤ index <;> by_cases hhi : index ≤ 4 * (gridSize : ℤ)
  all_goals simp only [hlo, hhi, true_implies, false_implies, ofPred_true]
  · exact hsites.preimage (by fun_prop)
  all_goals exact MeasurableSet.univ

private theorem ofReal_one_div (denominator : ℕ) (hpos : 0 < denominator) :
    ENNReal.ofReal (1 / (denominator : ℝ)) = 1 / (denominator : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

private theorem measure_gridBox : plane gridBox = 1 / 256 := by
  rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have h := ofReal_one_div 16 (by decide)
  norm_num only [show (24 / 16 - 23 / 16 : ℝ) = 1 / 16 by norm_num, sub_zero]
  rw [show ENNReal.ofReal (1 / 16) = 1 / 16 from h]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]

private theorem measure_gridSamples_ge {sites : Set ℝ} (hsites : MeasurableSet sites)
    (hsmall : volume (Ioo (1 : ℝ) 2 \ sites) ≤ 1 / 4294967296) :
    3 / 1024 ≤ plane (gridSamples sites) := by
  let bad : Fin (6 * gridSize + 1) → Set (ℝ × ℝ) := fun index ↦ gridBox ∩
    (fun pair ↦ gridPoint pair ((index.val : ℤ) - 2 * gridSize)) ⁻¹' (Ioo (1 : ℝ) 2 \ sites)
  have hsub : gridBox \ gridSamples sites ⊆ ⋃ index, bad index := by
    rintro pair ⟨hbox, hnot⟩
    have hnot' : ¬ ∀ index : ℤ, -2 * (gridSize : ℤ) ≤ index →
        index ≤ 4 * (gridSize : ℤ) → gridPoint pair index ∈ sites := fun h ↦ hnot ⟨hbox, h⟩
    push Not at hnot'
    obtain ⟨index, hlo, hhi, hmiss⟩ := hnot'
    have hnat : 0 ≤ index + 2 * (gridSize : ℤ) := by omega
    let label : Fin (6 * gridSize + 1) := ⟨(index + 2 * gridSize).toNat, by
      norm_num [gridSize] at hhi ⊢
      omega⟩
    have heq : (label.val : ℤ) - 2 * gridSize = index := by
      change ((index + 2 * (gridSize : ℤ)).toNat : ℤ) - 2 * (gridSize : ℤ) = index
      rw [Int.toNat_of_nonneg hnat]
      abel
    exact mem_iUnion.mpr ⟨label, hbox, by simpa only [mem_preimage, heq] using
      (show gridPoint pair index ∈ Ioo (1 : ℝ) 2 \ sites from
        ⟨gridPoint_mem_Ioo hbox hlo hhi, hmiss⟩)⟩
  have hind (index : Fin (6 * gridSize + 1)) : plane (bad index) ≤ (1 / 4294967296) * (1 / 16) := by
    let slope : ℝ := (((index.val : ℤ) - 2 * gridSize : ℤ) : ℝ) / gridSize
    let target := (Ioo (1 : ℝ) 2 \ sites) ×ˢ Ioo (0 : ℝ) (1 / 16)
    have htarget : MeasurableSet target := (measurableSet_Ioo.diff hsites).prod measurableSet_Ioo
    calc
      plane (bad index) ≤ plane ((fun pair : ℝ × ℝ ↦ (pair.1 + slope * pair.2, pair.2)) ⁻¹'
          target) := measure_mono fun _ h ↦ ⟨h.2, h.1.2⟩
      _ = plane target :=
        (measurePreserving_gridShear slope).measure_preimage htarget.nullMeasurableSet
      _ ≤ _ := by
        rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]
        have heq : ENNReal.ofReal (1 / 16) = 1 / 16 := ofReal_one_div 16 (by decide)
        rw [heq]
        gcongr
  have hbound : plane (gridBox \ gridSamples sites) ≤ 1 / 1024 := calc
    _ ≤ plane (⋃ index, bad index) := measure_mono hsub
    _ ≤ ∑ index, plane (bad index) := by simpa only [tsum_fintype] using measure_iUnion_le bad
    _ ≤ ∑ _ : Fin (6 * gridSize + 1), (1 / 4294967296 : ℝ≥0∞) * (1 / 16) :=
      Finset.sum_le_sum fun index _ ↦ hind index
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [gridSize, ENNReal.toReal_mul, ENNReal.toReal_div]
  have h := le_measure_sdiff (μ := plane) (s₁ := gridBox) (s₂ := gridSamples sites)
  rw [measure_gridBox] at h
  have hle : 1 / 256 ≤ 1 / 1024 + plane (gridSamples sites) :=
    (tsub_le_iff_right.mp h).trans (add_le_add_left hbound _)
  apply (ENNReal.le_of_add_le_add_left (by norm_num : (1 / 1024 : ℝ≥0∞) ≠ ∞))
  rwa [show (1 / 1024 + 3 / 1024 : ℝ≥0∞) = 1 / 256 by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_div]]

private theorem ae_rank_ne_of_map_rank_eq {sites : Set ℝ} {rank : ℝ → ℝ}
    (hrank : Measurable rank) (hfinite : volume sites ≠ ∞)
    (hmap : Measure.map rank (volume.restrict sites) =
      volume sites • volume.restrict (Icc (0 : ℝ) 1)) :
    ∀ᵐ pair ∂plane, pair.1 ∈ sites → pair.2 ∈ sites → rank pair.1 ≠ rank pair.2 := by
  let diag := {pair : ℝ × ℝ | pair.1 = pair.2}
  have hm : MeasurableSet diag := measurableSet_eq_fun measurable_fst measurable_snd
  have hz := measure_rankPairs_eq hrank (volume sites) hmap hm
  let : IsFiniteMeasure (volume sites • volume.restrict (Icc (0 : ℝ) 1)) :=
    Measure.smul_finite _ hfinite
  rw [Measure.prod_apply hm] at hz
  have hzero (value : ℝ) : Prod.mk value ⁻¹' diag = {value} := by
    ext point
    change (value = point) ↔ point = value
    exact eq_comm
  have hnull (value : ℝ) : (volume.restrict (Icc (0 : ℝ) 1)) {value} = 0 :=
    measure_mono_null (μ := volume.restrict (Icc (0 : ℝ) 1)) (subset_refl _)
      (nonpos_iff_eq_zero.mp ((Measure.restrict_le_self _).trans_eq (measure_singleton _)))
  simp_rw [hzero, smul_apply, hnull, smul_zero, lintegral_zero] at hz
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with pair hpair hfirst hsecond heq
  exact hpair ⟨⟨hfirst, hsecond⟩, heq⟩

private theorem ae_compare_grid {sites : Set ℝ} {rank : ℝ → ℝ}
    (hreflect : ∀ᵐ pair ∂plane,
      pair.1 ∈ sites → pair.2 ∈ sites → 2 * pair.2 - pair.1 ∈ sites →
        rank pair.2 ∉ uIoo (rank pair.1) (rank (2 * pair.2 - pair.1)))
    (hne : ∀ᵐ pair ∂plane, pair.1 ∈ sites → pair.2 ∈ sites → rank pair.1 ≠ rank pair.2) :
    ∀ᵐ pair ∂plane, pair ∈ gridSamples sites → ∀ pivot radius : ℤ, 0 < radius →
      -2 * (gridSize : ℤ) ≤ pivot - radius → pivot + radius ≤ 4 * (gridSize : ℤ) →
      compare (rank (gridPoint pair pivot)) (rank (gridPoint pair (pivot - radius))) =
        compare (rank (gridPoint pair pivot)) (rank (gridPoint pair (pivot + radius))) := by
  suffices ∀ᵐ pair ∂plane, ∀ pivot radius : ℤ, pair ∈ gridSamples sites → 0 < radius →
      -2 * (gridSize : ℤ) ≤ pivot - radius → pivot + radius ≤ 4 * (gridSize : ℤ) →
      compare (rank (gridPoint pair pivot)) (rank (gridPoint pair (pivot - radius))) =
        compare (rank (gridPoint pair pivot)) (rank (gridPoint pair (pivot + radius))) from
    this.mono fun _ h hgrid pivot radius ↦ h pivot radius hgrid
  refine ae_all_iff.mpr fun pivot ↦ ae_all_iff.mpr fun radius ↦ ?_
  by_cases hpos : 0 < radius
  · have hdistinct {left right : ℤ} (h : left < right) :
        (left : ℝ) / gridSize ≠ (right : ℝ) / gridSize :=
      ne_of_lt (div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity))
    have hleft := quasiMeasurePreserving_gridPair
      (hdistinct (show pivot - radius < pivot by omega))
    have hright := quasiMeasurePreserving_gridPair
      (hdistinct (show pivot < pivot + radius by omega))
    filter_upwards [hleft.ae hreflect, hleft.ae hne, hright.ae hne]
      with pair hpair hneLeft hneRight hgrid _ hlo hhi
    have hsite (index : ℤ) (hle : -2 * (gridSize : ℤ) ≤ index)
        (hge : index ≤ 4 * (gridSize : ℤ)) := hgrid.2 index hle hge
    have hfirst := hsite (pivot - radius) hlo (by omega)
    have hmiddle := hsite pivot (by omega) (by omega)
    have hlast := hsite (pivot + radius) (by omega) hhi
    have heval : 2 * gridPoint pair pivot - gridPoint pair (pivot - radius) =
        gridPoint pair (pivot + radius) := by
      dsimp [gridPoint]
      push_cast
      ring
    change gridPoint pair (pivot - radius) ∈ sites → gridPoint pair pivot ∈ sites →
      2 * gridPoint pair pivot - gridPoint pair (pivot - radius) ∈ sites →
      rank (gridPoint pair pivot) ∉ uIoo (rank (gridPoint pair (pivot - radius)))
        (rank (2 * gridPoint pair pivot - gridPoint pair (pivot - radius))) at hpair
    rw [heval] at hpair
    have havoid := hpair hfirst hmiddle hlast
    have hneqL := hneLeft hfirst hmiddle
    have hneqR := hneRight hmiddle hlast
    rcases lt_or_gt_of_ne hneqL with hlt | hgt
    · have hlt' := lt_of_not_ge fun hle ↦ havoid
        (mem_uIoo_of_lt hlt (hle.lt_of_ne hneqR))
      rw [compare_gt_iff_gt.mpr hlt, compare_gt_iff_gt.mpr hlt']
    · have hgt' := lt_of_not_ge fun hle ↦ havoid
        (mem_uIoo_of_gt (hle.lt_of_ne hneqR.symm) hgt)
      rw [compare_lt_iff_lt.mpr hgt, compare_lt_iff_lt.mpr hgt']
  · exact Eventually.of_forall fun _ _ h ↦ (hpos h).elim

private theorem not_ae_notMem_uIoo_of_map_rank_eq {sites : Set ℝ} (hsites : MeasurableSet sites)
    (hsub : sites ⊆ Ioo (1 : ℝ) 2) {rank : ℝ → ℝ} (hrank : Measurable rank)
    (hmap : Measure.map rank (volume.restrict sites) =
      volume sites • volume.restrict (Icc (0 : ℝ) 1))
    (hsmall : volume (Ioo (1 : ℝ) 2 \ sites) ≤ 1 / 4294967296) :
    ¬ ∀ᵐ pair ∂plane, pair.1 ∈ sites → pair.2 ∈ sites → 2 * pair.2 - pair.1 ∈ sites →
      rank pair.2 ∉ uIoo (rank pair.1) (rank (2 * pair.2 - pair.1)) := by
  intro hreflect
  let eligible := sites ∩ rank ⁻¹' Icc (0 : ℝ) 1
  have heligible : MeasurableSet eligible := hsites.inter (hrank measurableSet_Icc)
  have heligibleMass : volume eligible = volume sites := by
    have h := congrArg (fun μ : Measure ℝ ↦ μ (Icc (0 : ℝ) 1)) hmap
    simpa only [Measure.map_apply hrank measurableSet_Icc,
      Measure.restrict_apply (hrank measurableSet_Icc), inter_comm, smul_apply,
      Measure.restrict_apply_self, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      smul_eq_mul, mul_one, eligible] using h
  have hmassSites : volume sites ≤ 1 :=
    (measure_mono hsub).trans_eq (by norm_num [Real.volume_Ioo])
  have hfinite : volume sites ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hmassSites
  have hfinite' : volume eligible ≠ ∞ := heligibleMass.trans_ne hfinite
  have hsmall' : volume (Ioo (1 : ℝ) 2 \ eligible) ≤ 1 / 4294967296 := by
    rwa [measure_sdiff (inter_subset_left.trans hsub) heligible.nullMeasurableSet hfinite',
      heligibleMass, ← measure_sdiff hsub hsites.nullMeasurableSet hfinite]
  let good := gridSamples eligible
  have hgood := measurableSet_gridSamples heligible
  have hmass := measure_gridSamples_ge heligible hsmall'
  have hmassLe : plane good ≤ 1 / 256 :=
    (measure_mono (show good ⊆ gridBox from inter_subset_left)).trans_eq measure_gridBox
  let near := {pair : ℝ × ℝ | |pair.1 - pair.2| < 1 / 1024}
  have hnear : MeasurableSet near := measurableSet_lt (by fun_prop) measurable_const
  have hnearBound : plane ((sites ×ˢ sites) ∩ Prod.map rank rank ⁻¹' near) ≤ 2 / 1024 := by
    let : IsFiniteMeasure (volume sites • volume.restrict (Icc (0 : ℝ) 1)) :=
      Measure.smul_finite _ hfinite
    rw [measure_rankPairs_eq hrank _ hmap hnear]
    have hscaled : volume sites • volume.restrict (Icc (0 : ℝ) 1) ≤
        volume.restrict (Icc (0 : ℝ) 1) := by
      refine Measure.le_iff.mpr fun region _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left' hmassSites
    refine (Measure.prod_mono hscaled hscaled _).trans ?_
    refine (measure_prod_restrict_rankStrip_le (1 / 1024)).trans_eq ?_
    rw [show (2 * (1 / 1024) : ℝ) = 2 / 1024 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1024), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_ofNat]
  let pairPoints (index : Fin gridSize) (pair : ℝ × ℝ) :=
    (gridPoint pair index.val, gridPoint pair ((index.val : ℤ) + gridSize))
  have hpointPres (index : Fin gridSize) : MeasurePreserving (pairPoints index) plane plane := by
    convert measurePreserving_gridPair ((index.val : ℝ) / gridSize) using 1
    ext1 pair
    exact Prod.ext rfl (by
      dsimp [pairPoints, gridPoint]
      push_cast
      have hsize : (gridSize : ℝ) ≠ 0 := by positivity
      field_simp
      ring)
  have hsitesPoint {pair : ℝ × ℝ} (hpair : pair ∈ good) (index : Fin gridSize) :
      (pairPoints index pair).1 ∈ eligible ∧ (pairPoints index pair).2 ∈ eligible := by
    have hi := index.isLt
    exact ⟨hpair.2 _ (by omega) (by omega), hpair.2 _ (by omega) (by omega)⟩
  let separated (index : Fin gridSize) := good \ (Prod.map rank rank ∘ pairPoints index) ⁻¹' near
  have hsep (index : Fin gridSize) : MeasurableSet (separated index) :=
    hgood.diff (((hrank.prodMap hrank).comp (hpointPres index).measurable) hnear)
  have hsepMass (index : Fin gridSize) : 1 / 1024 ≤ plane (separated index) := by
    let bad := pairPoints index ⁻¹' ((sites ×ˢ sites) ∩ Prod.map rank rank ⁻¹' near)
    have hbad : plane bad ≤ 2 / 1024 :=
      ((hpointPres index).measure_preimage
        ((hsites.prod hsites).inter ((hrank.prodMap hrank) hnear)).nullMeasurableSet).le.trans
        hnearBound
    have heq : separated index = good \ bad := by
      ext pair
      refine ⟨fun ⟨hmem, hnot⟩ ↦ ⟨hmem, fun h ↦ hnot h.2⟩, fun ⟨hmem, hnot⟩ ↦ ⟨hmem, ?_⟩⟩
      have h := hsitesPoint hmem index
      exact fun hclose ↦ hnot ⟨⟨h.1.1, h.2.1⟩, hclose⟩
    rw [heq]
    refine le_measure_sdiff.trans' (ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top (by finiteness) hbad) ?_)
    calc
      plane bad + 1 / 1024 ≤ 2 / 1024 + 1 / 1024 := add_le_add_left hbad _
      _ = 3 / 1024 := by rw [ENNReal.div_add_div_same]; norm_num
      _ ≤ plane good := hmass
  let weight (index : Fin gridSize) := (separated index).indicator (fun _ ↦ (1 / 1024 : ℝ≥0∞))
  have hsum : ∀ᵐ pair ∂plane, ∑ index, weight index pair ≤ (1 : ℝ≥0∞) := by
    filter_upwards [ae_compare_grid hreflect (ae_rank_ne_of_map_rank_eq hrank hfinite hmap)]
      with pair hc
    by_cases hpair : pair ∈ good
    · let ranges (index : Fin gridSize) :=
        uIoo (rank (pairPoints index pair).1) (rank (pairPoints index pair).2)
      have hdisj : Pairwise (fun first second ↦ Disjoint (ranges first) (ranges second)) :=
        pairwise_disjoint_rankIntervals_of_reflection 13 (rank ∘ gridPoint pair)
          (hc ⟨hpair.1, fun index hlo hhi ↦ (hpair.2 index hlo hhi).1⟩)
      have hinside (index : Fin gridSize) : ranges index ⊆ Icc 0 1 := by
        obtain ⟨hleft, hright⟩ := hsitesPoint hpair index
        exact uIoo_subset_uIcc_self.trans (uIcc_subset_Icc hleft.2 hright.2)
      have hlength (index : Fin gridSize) :
          volume (ranges index) = ENNReal.ofReal
            |rank (pairPoints index pair).1 - rank (pairPoints index pair).2| := by
        rw [show ranges index = Ioo (min (rank (pairPoints index pair).1)
          (rank (pairPoints index pair).2)) (max (rank (pairPoints index pair).1)
          (rank (pairPoints index pair).2)) from rfl, Real.volume_Ioo, max_sub_min_eq_abs,
          abs_sub_comm]
      calc
        _ ≤ ∑ index, volume (ranges index) := by
          refine Finset.sum_le_sum fun index _ ↦ ?_
          change (separated index).indicator (fun _ ↦ (1 / 1024 : ℝ≥0∞)) pair ≤ _
          by_cases hmem : pair ∈ separated index
          · rw [indicator_of_mem hmem, hlength]
            have h := le_of_not_gt (show ¬ |rank (pairPoints index pair).1 -
              rank (pairPoints index pair).2| < 1 / 1024 from hmem.2)
            exact (show ENNReal.ofReal (1 / 1024) = 1 / 1024 from ofReal_one_div 1024 (by decide)) ▸
              ENNReal.ofReal_le_ofReal h
          · rw [indicator_of_notMem hmem]; exact bot_le
        _ = volume (⋃ index ∈ (Finset.univ : Finset (Fin gridSize)), ranges index) :=
          (measure_biUnion_finset (hdisj.set_pairwise _) fun _ _ ↦ measurableSet_Ioo).symm
        _ ≤ volume (Icc (0 : ℝ) 1) := by
          apply measure_mono
          simp only [Finset.mem_univ, iUnion_true]
          exact iUnion_subset hinside
        _ = 1 := by simp [Real.volume_Icc]
    · have hz (index : Fin gridSize) : weight index pair = 0 :=
        indicator_of_notMem (fun (h : pair ∈ separated index) ↦ hpair h.1) _
      simp [hz]
  have hw (index : Fin gridSize) : Measurable (weight index) :=
    measurable_const.indicator (hsep index)
  have hup : ∑ index, (1 / 1024 : ℝ≥0∞) * plane (separated index) ≤ 1 / 256 := by
    calc
      _ = ∫⁻ pair, ∑ index, weight index pair ∂plane := by
        rw [lintegral_finsetSum _ fun index _ ↦ hw index]
        simp [weight, lintegral_indicator, hsep]
      _ ≤ ∫⁻ pair, good.indicator (fun _ ↦ (1 : ℝ≥0∞)) pair ∂plane := by
        apply lintegral_mono_ae
        filter_upwards [hsum] with pair hpair
        by_cases hg : pair ∈ good
        · rwa [indicator_of_mem hg]
        · simp [weight, hg, separated]
      _ ≤ _ := by rwa [lintegral_indicator_const hgood, one_mul]
  have hlow : (∑ _ : Fin gridSize, (1 / 1024 : ℝ≥0∞) * (1 / 1024)) ≤ 1 / 256 :=
    (Finset.sum_le_sum fun index _ ↦ by gcongr; exact hsepMass index).trans hup
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  have h := (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mpr hlow
  norm_num [gridSize, ENNReal.toReal_mul, ENNReal.toReal_div] at h

theorem ae_measure_rank_eq_pos_of_ae_rank_reflection {sites : Set ℝ} {rank : ℝ → ℝ}
    (hsites : MeasurableSet sites) (hrank : Measurable rank)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ sites → pair.2 ∈ sites → 2 * pair.2 - pair.1 ∈ sites →
        rank pair.2 ∉ uIoo (rank pair.1) (rank (2 * pair.2 - pair.1))) :
    ∀ᵐ time ∂volume.restrict sites, 0 < volume {point ∈ sites | rank point = rank time} := by
  by_contra hnot
  obtain ⟨sets, ranks, hw, hlimit, hreflect⟩ :=
    exists_tendsto_volume_uniform_rank_of_not_ae_rank_atom hsites hrank hnot hreflect
  have hthreshold : (1 - 1 / 4294967296 : ℝ≥0∞) < 1 := by
    apply ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
    rw [one_div, ENNReal.inv_ne_zero]
    finiteness
  obtain ⟨index, hindex⟩ := (hlimit.eventually (Ioi_mem_nhds hthreshold)).exists
  obtain ⟨hset, hsub, hmeas, hmap⟩ := hw index
  have hle : 1 - (1 / 4294967296 : ℝ≥0∞) ≤ volume (sets index) := le_of_lt hindex
  apply not_ae_notMem_uIoo_of_map_rank_eq hset hsub hmeas hmap _ (hreflect index)
  have hfinite : volume (sets index) ≠ ∞ := ne_top_of_le_ne_top (by norm_num [Real.volume_Ioo])
    (measure_mono hsub)
  rw [measure_sdiff hsub hset.nullMeasurableSet hfinite, Real.volume_Ioo]
  norm_num only [Nat.cast_ofNat, sub_self, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one]
  rw [tsub_le_iff_right, add_comm]
  exact tsub_le_iff_right.mp hle

end Submission.Obl.E197__half_arc_at_two_varying_ranks
