import Submission.Obl.E197__half_arc_at_two_varying_ranks.ConditionalMeasure

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks
open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set
open Submission.Lib.RankedDilation
open Submission.Lib.OrdinaryResidueCells (isAddHaarMeasure_comap_subgroupCoe measurePreserving_subtype_coe_comap_of_ae_mem)
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (HasMonotoneThreeTermAP monotone_rankAt map_fst_restrict_le)
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section

private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private local instance : Countable Label := by
  let f (l : Label) : Bool × ℚ × ℚ × ℚ × ℚ := (l.colour,l.realLower,l.realUpper,l.rankLower,l.rankUpper)
  exact Function.Injective.countable (f := f) (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simpa [f] using h)

-- Adapted from the supplied Submission/Erdos197/Analysis/Fourier/ProgressionCounts.lean.
noncomputable def progressionCount (scale : ℝ) (first middle last : ℤ → ℝ) : ℝ :=
  (∑' pair : ℤ × ℤ,
    first pair.1 * middle pair.2 * last (progressionReflection pair.1 pair.2)) / scale ^ 2

-- Adapted from the supplied Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/EnumerationPhaseLimit.lean.
private def countsArray (model : Model)
    (enumerations : ℕ → Bool → ℕ → ℕ) : Prop :=
  let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
  ∀ first middle last : Label,
    Tendsto (fun index ↦
      let weights := fun label : Label ↦
        label.weight (enumerations index) (model.scale index)
      progressionCount (model.scale index) (weights first) (weights middle) (weights last)) atTop
      (𝓝 (∫ pair, first.density model pair.1 * middle.density model pair.2 *
        (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (progressionReflection pair.1 pair.2))
          (progressionReflection pair.1 pair.2).1 ∂base.prod base))

-- Adapted from the supplied Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/ConditionalRanks.lean.
noncomputable def phaseRank (model : Model) (colour : Bool)
    (point : ℝ × Phase) : ℝ :=
  ∫ rank, rank ∂(layerRanks model.law colour).condKernel point

theorem measurable_phaseWeight (model : Model) (colour : Bool) :
    Measurable (weight model.law model.haar colour) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem measurable_phaseRank (model : Model) (colour : Bool) :
    Measurable (phaseRank model colour) :=
  (stronglyMeasurable_id.integral_kernel
    (κ := (layerRanks model.law colour).condKernel)).measurable

theorem map_snd_phaseColourLaw (model : Model) (colour : Bool) :
    Measure.map Prod.snd (layerRanks model.law colour) =
      rankMarginal (model.law : Measure Entry) colour := by
  rw [layerRanks, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem map_fst_phaseColourLaw_le {model : Model}
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (colour : Bool) :
    Measure.map Prod.fst (layerRanks model.law colour) ≤ (expMeasure 1).prod model.haar := by
  rw [layerRanks, Measure.map_map measurable_fst (by fun_prop), ← hbase]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

theorem ae_phaseWeight_false_add_phaseWeight_true_eq_one {model : Model}
    [IsFiniteMeasure model.haar]
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      weight model.law model.haar false point + weight model.law model.haar true point = 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let base := (expMeasure 1).prod model.haar
  let law := (model.law : Measure Entry)
  have htrue : MeasurableSet {entry : Entry | entry.2.1 = true} :=
    (measurable_fst.comp measurable_snd) (measurableSet_singleton true)
  have hdisjoint : Disjoint {entry : Entry | entry.2.1 = false}
      {entry : Entry | entry.2.1 = true} :=
    disjoint_left.mpr fun _ hf ht ↦ Bool.false_ne_true (hf.symm.trans ht)
  have hcover : {entry : Entry | entry.2.1 = false} ∪
      {entry : Entry | entry.2.1 = true} = univ := by
    ext entry
    simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact (Bool.eq_false_or_eq_true _).symm
  have hfst (colour : Bool) : Measure.map Prod.fst (layerRanks model.law colour) =
      Measure.map Prod.fst (law.restrict {entry | entry.2.1 = colour}) := by
    rw [layerRanks, Measure.map_map measurable_fst (by fun_prop)]
    rfl
  have hsum : Measure.map Prod.fst (layerRanks model.law false) +
      Measure.map Prod.fst (layerRanks model.law true) = base := by
    rw [hfst, hfst, ← Measure.map_add _ _ measurable_fst,
      ← Measure.restrict_union hdisjoint htrue, hcover, Measure.restrict_univ, hbase]
  have hadd := Measure.rnDeriv_add' (Measure.map Prod.fst (layerRanks model.law false))
    (Measure.map Prod.fst (layerRanks model.law true)) base
  rw [hsum] at hadd
  filter_upwards [hadd, Measure.rnDeriv_self base] with point hpoint hself
  have hone : (Measure.map Prod.fst (layerRanks model.law false)).rnDeriv base point +
      (Measure.map Prod.fst (layerRanks model.law true)).rnDeriv base point = 1 :=
    hpoint.symm.trans hself
  have hfinite := ENNReal.add_ne_top.mp (hone.trans_ne ENNReal.one_ne_top)
  change ((Measure.map Prod.fst (layerRanks model.law false)).rnDeriv base point).toReal +
    ((Measure.map Prod.fst (layerRanks model.law true)).rnDeriv base point).toReal = 1
  rw [← ENNReal.toReal_add hfinite.1 hfinite.2, hone, ENNReal.toReal_one]

theorem ae_phaseWeight_le_one {model : Model} [IsFiniteMeasure model.haar]
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (colour : Bool) :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar, weight model.law model.haar colour point ≤ 1 := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hle := map_fst_phaseColourLaw_le hbase colour
  filter_upwards [Measure.rnDeriv_le_one_of_le hle] with point hp
  simpa only [weight, ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hp

theorem phaseColourLaw_fst_ae_iff {model : Model} [IsFiniteMeasure model.haar]
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) {colour : Bool}
    {predicate : ℝ × Phase → Prop} :
    (∀ᵐ point ∂(layerRanks model.law colour).fst, predicate point) ↔
      ∀ᵐ point ∂(expMeasure 1).prod model.haar, 0 < weight model.law model.haar colour point →
        predicate point := by
  let base := (expMeasure 1).prod model.haar
  let marginal := (layerRanks model.law colour).fst
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  change (∀ᵐ point ∂marginal, predicate point) ↔ ∀ᵐ point ∂base, _
  have hle : marginal ≤ base := map_fst_phaseColourLaw_le hbase colour
  have hmeasure := Measure.withDensity_rnDeriv_eq marginal base
    (Measure.absolutelyContinuous_of_le hle)
  conv_lhs => rw [← hmeasure,
    ae_withDensity_iff (Measure.measurable_rnDeriv _ _)]
  apply eventually_congr
  filter_upwards [Measure.rnDeriv_lt_top marginal base] with point hfinite
  change (_ → predicate point) ↔ (0 < (marginal.rnDeriv base point).toReal → predicate point)
  simp only [ENNReal.toReal_pos_iff, hfinite, and_true, pos_iff_ne_zero]

theorem map_snd_phaseColourLaw_apply_singleton_of_eq_restrict_Icc {model : Model}
    {colour : Bool} {mass : ℝ}
    (hmarginal : rankMarginal (model.law : Measure Entry) colour =
      volume.restrict (Icc 0 mass)) (rank : ℝ) :
    Measure.map Prod.snd (layerRanks model.law colour) {rank} = 0 := by
  rw [map_snd_phaseColourLaw, hmarginal, Measure.restrict_apply (measurableSet_singleton rank)]
  exact measure_mono_null inter_subset_left (measure_singleton rank)

theorem map_snd_phaseColourLaw_apply_singleton {model : Model}
    {enumeration : Bool → ℕ → ℕ} (hmodel : model.Realizes enumeration) (colour : Bool)
    (rank : ℝ) : Measure.map Prod.snd (layerRanks model.law colour) {rank} = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcolour, _⟩ := hmodel
  obtain ⟨_, -, hmarginal⟩ := hcolour colour
  exact map_snd_phaseColourLaw_apply_singleton_of_eq_restrict_Icc hmarginal rank

theorem ae_condKernel_apply_singleton_eq_zero {model : Model}
    [IsFiniteMeasure model.haar] (colour : Bool)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (rank : ℝ)
    (hatom : rankMarginal (model.law : Measure Entry) colour
      {rank} = 0) : ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      0 < weight model.law model.haar colour point → (layerRanks model.law colour).condKernel point {rank} =
        0 := by
  apply (phaseColourLaw_fst_ae_iff hbase).mp
  let law := layerRanks model.law colour
  change ∀ᵐ point ∂law.fst, law.condKernel point {rank} = 0
  have hmeas := law.condKernel.measurable_coe (measurableSet_singleton rank)
  apply (lintegral_eq_zero_iff hmeas).mp
  have hset := Measure.setLIntegral_condKernel_eq_measure_prod (ρ := law)
    MeasurableSet.univ (measurableSet_singleton rank)
  rw [Measure.restrict_univ, show (univ ×ˢ ({rank} : Set ℝ) : Set ((ℝ × Phase) × ℝ)) =
    Prod.snd ⁻¹' {rank} by ext; simp, ← Measure.map_apply measurable_snd
      (measurableSet_singleton rank)] at hset
  rw [map_snd_phaseColourLaw] at hset
  exact hset.trans hatom

private theorem ae_progressionReflection_of_ae {model : Model}
    (hclosed : IsClosed (model.group : Set Phase)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    {predicate : ℝ × Phase → Prop} :
    let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
    (∀ᵐ point ∂base, predicate point) → ∀ᵐ pair ∂base.prod base,
      let last := progressionReflection pair.1 pair.2
      0 < last.1 → predicate last := by
  let ambient := (volume : Measure ℝ).prod model.haar
  let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
  let band := Ioi (0 : ℝ) ×ˢ (univ : Set Phase)
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  have hreflect := quasiMeasurePreserving_progressionReflection model.group hclosed
    model.haar hsupport hhaar
  dsimp only
  intro h
  have hbase : base = ambient.restrict band := Measure.restrict_prod_eq_prod_univ _
  change ∀ᵐ point ∂base, predicate point at h
  rw [hbase, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)] at h
  have hambient := hreflect.ae h
  have hle : base.prod base ≤ ambient.prod ambient :=
    Measure.prod_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  filter_upwards [(Measure.absolutelyContinuous_of_le hle).ae_le hambient] with pair hpair
  exact fun hlast ↦ hpair ⟨hlast, mem_univ _⟩

theorem ae_density_eq_phaseWeight_mul_condKernel_of_map_fst {model : Model}
    (hmass : model.haar univ = 1)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (label : Label) :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      label.density model point =
        {point : ℝ × Phase | 0 < point.1 ∧
          point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper}.indicator
          (fun point ↦ weight model.law model.haar label.colour point *
            ((layerRanks model.law label.colour).condKernel point
              (Ioo (label.rankLower : ℝ) label.rankUpper)).toReal) point := by
  let base := (expMeasure 1).prod model.haar
  let law := layerRanks model.law label.colour
  let rankBin := Ioo (label.rankLower : ℝ) label.rankUpper
  let band := {point : ℝ × Phase | 0 < point.1 ∧
    point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper}
  let rankMass := fun point ↦ law.condKernel point rankBin
  let project := Measure.map Prod.fst
    ((model.law : Measure Entry).restrict label.window)
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hband : MeasurableSet band := by
    change MeasurableSet (Prod.fst ⁻¹' (Ioi (0:ℝ) ∩ Ioo (label.realLower : ℝ) label.realUpper) : Set (ℝ × Phase))
    exact measurable_fst (measurableSet_Ioi.inter measurableSet_Ioo)
  have hbin : MeasurableSet rankBin := measurableSet_Ioo
  have hrankMass : Measurable rankMass := law.condKernel.measurable_coe hbin
  have hderiv := Measure.measurable_rnDeriv law.fst base
  have hcount : project = base.withDensity (band.indicator (law.fst.rnDeriv base * rankMass)) := by
    have hlaw := Measure.withDensity_rnDeriv_eq law.fst base
      (Measure.absolutelyContinuous_of_le (map_fst_phaseColourLaw_le hbase label.colour))
    ext1 subset hsubset
    have hrect : project subset = law ((subset ∩ band) ×ˢ rankBin) := by
      dsimp only [project, law, layerRanks]
      rw [Measure.map_apply measurable_fst hsubset,
        Measure.map_apply (by fun_prop) ((hsubset.inter hband).prod hbin),
        Measure.restrict_apply (measurable_fst hsubset),
        Measure.restrict_apply ((by fun_prop : Measurable
          (fun entry : Entry ↦ (entry.1, entry.2.2)))
            ((hsubset.inter hband).prod hbin))]
      congr 1
      ext entry
      simp only [Label.window, band, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, rankBin]
      tauto
    rw [hrect, ← Measure.setLIntegral_condKernel_eq_measure_prod (hsubset.inter hband) hbin]
    conv_lhs => rw [← hlaw]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hderiv hrankMass (hsubset.inter hband),
      withDensity_apply _ hsubset, lintegral_indicator hband, Measure.restrict_restrict hband,
      inter_comm band subset]
  have hae := Measure.rnDeriv_withDensity base (hderiv.mul hrankMass |>.indicator hband)
  rw [← hcount] at hae
  filter_upwards [hae] with point hp
  change (project.rnDeriv base point).toReal = _
  rw [hp]
  by_cases hpoint : point ∈ band
  · simp only [band, weight, Measure.fst, indicator_of_mem hpoint, Pi.mul_apply,
      ENNReal.toReal_mul, law, rankMass, rankBin, base]
  · simp only [band, indicator_of_notMem hpoint, ENNReal.toReal_zero]

theorem ae_density_eq_phaseWeight_mul_condKernel {model : Model}
    {enumeration : Bool → ℕ → ℕ} (hmodel : model.Realizes enumeration) (label : Label) :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      label.density model point =
        {point : ℝ × Phase | 0 < point.1 ∧
          point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper}.indicator
          (fun point ↦ weight model.law model.haar label.colour point *
            ((layerRanks model.law label.colour).condKernel point
              (Ioo (label.rankLower : ℝ) label.rankUpper)).toReal) point := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _, _⟩ := hmodel
  exact ae_density_eq_phaseWeight_mul_condKernel_of_map_fst hmass hbase label

private theorem not_rank_progression {enumeration : ℕ → ℕ}
    (havoid : ¬ HasMonotoneThreeTermAP enumeration) {scale : ℝ} (hscale : 0 < scale)
    {first middle last : ℕ}
    (hne : enumeration first ≠ enumeration last)
    (hmidpoint : enumeration first + enumeration last = enumeration middle + enumeration middle)
    (horder : rankAt enumeration scale middle ∈
      uIoo (rankAt enumeration scale first) (rankAt enumeration scale last)) :
    False := by
  have hmono := monotone_rankAt enumeration hscale.le
  have hlt {lower upper} (hlt : rankAt enumeration scale lower <
      rankAt enumeration scale upper) : lower < upper :=
    lt_of_not_ge fun hle ↦ hlt.not_ge (hmono hle)
  rw [uIoo_eq_union] at horder
  rcases horder with hinc | hdec
  · exact havoid ⟨first, middle, last, hlt hinc.1, hlt hinc.2, hne, hmidpoint⟩
  · exact havoid ⟨last, middle, first, hlt hdec.1, hlt hdec.2, hne.symm,
      by simpa only [add_comm] using hmidpoint⟩

private theorem entryWeight_mul_eq_zero {enumeration : Bool → ℕ → ℕ}
    {first middle last : Label} (hfirst : first.colour = middle.colour)
    (hlast : last.colour = middle.colour)
    (havoid : ¬ HasMonotoneThreeTermAP (enumeration middle.colour))
    (hordered : (first.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ last.rankLower) ∨
      (last.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ first.rankLower))
    {scale : ℝ} (hscale : 0 < scale) (pair : ℤ × ℤ) :
    first.weight enumeration scale pair.1 * middle.weight enumeration scale pair.2 *
      last.weight enumeration scale (progressionReflection pair.1 pair.2) = 0 := by
  classical
  simp only [Label.weight, hfirst, hlast]
  split_ifs with hfirstEntry hmiddleEntry hlastEntry <;> try simp only [mul_zero, zero_mul]
  exfalso
  let value := enumeration middle.colour
  let reflected := progressionReflection pair.1 pair.2
  let firstIndex := Function.invFun value pair.1.toNat
  let middleIndex := Function.invFun value pair.2.toNat
  let lastIndex := Function.invFun value reflected.toNat
  have hfirstValue : value firstIndex = pair.1.toNat := Function.invFun_eq hfirstEntry.2.1
  have hmiddleValue : value middleIndex = pair.2.toNat := Function.invFun_eq hmiddleEntry.2.1
  have hlastValue : value lastIndex = reflected.toNat := Function.invFun_eq hlastEntry.2.1
  have hfirstBin : rankAt value scale firstIndex ∈
      Ioo (first.rankLower : ℝ) first.rankUpper := hfirstEntry.2.2.2
  have hmiddleBin : rankAt value scale middleIndex ∈
      Ioo (middle.rankLower : ℝ) middle.rankUpper := hmiddleEntry.2.2.2
  have hlastBin : rankAt value scale lastIndex ∈
      Ioo (last.rankLower : ℝ) last.rankUpper := hlastEntry.2.2.2
  have horder : rankAt value scale middleIndex ∈
      uIoo (rankAt value scale firstIndex) (rankAt value scale lastIndex) := by
    rw [uIoo_eq_union]
    rcases hordered with ⟨hfm, hml⟩ | ⟨hlm, hmf⟩
    · exact Or.inl ⟨hfirstBin.2.trans ((by exact_mod_cast hfm :
        (first.rankUpper : ℝ) ≤ middle.rankLower).trans_lt hmiddleBin.1),
        hmiddleBin.2.trans ((by exact_mod_cast hml :
          (middle.rankUpper : ℝ) ≤ last.rankLower).trans_lt hlastBin.1)⟩
    · exact Or.inr ⟨hlastBin.2.trans ((by exact_mod_cast hlm :
        (last.rankUpper : ℝ) ≤ middle.rankLower).trans_lt hmiddleBin.1),
        hmiddleBin.2.trans ((by exact_mod_cast hmf :
          (middle.rankUpper : ℝ) ≤ first.rankLower).trans_lt hfirstBin.1)⟩
  have hne : value firstIndex ≠ value lastIndex := by
    intro heq
    have htoNat : pair.1.toNat = reflected.toNat := hfirstValue.symm.trans (heq.trans hlastValue)
    have hindex : firstIndex = lastIndex := congrArg (Function.invFun value) htoNat
    simp [hindex] at horder
  apply not_rank_progression havoid hscale hne _ horder
  change value firstIndex + value lastIndex = value middleIndex + value middleIndex
  rw [hfirstValue, hmiddleValue, hlastValue]
  have hfirstPos := hfirstEntry.1
  have hmiddlePos := hmiddleEntry.1
  have hlastPos : 0 < reflected := hlastEntry.1
  dsimp [reflected, progressionReflection] at hlastPos ⊢
  omega

theorem integral_density_progression_eq_zero_of_countsArrayProgressions
    {enumerations : ℕ → Bool → ℕ → ℕ} {model : Model}
    {first middle last : Label}
    (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index middle.colour))
    (hscale : ∀ index, 0 < model.scale index)
    (hcounts : countsArray model enumerations)
    (hfirst : first.colour = middle.colour)
    (hlast : last.colour = middle.colour)
    (hordered : (first.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ last.rankLower) ∨
      (last.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ first.rankLower)) :
    let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
    (∫ pair, first.density model pair.1 * middle.density model pair.2 *
      (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (progressionReflection pair.1 pair.2))
        (progressionReflection pair.1 pair.2).1 ∂base.prod base) = 0 := by
  let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
  let product : ((ℝ × Phase) × (ℝ × Phase)) → ℝ := fun pair ↦
    first.density model pair.1 * middle.density model pair.2 *
      (Ioi (0 : ℝ)).indicator (fun _ ↦ last.density model (progressionReflection pair.1 pair.2))
        (progressionReflection pair.1 pair.2).1
  change (∫ pair, product pair ∂base.prod base) = 0
  have htendsto := hcounts first middle last
  change Tendsto _ atTop (𝓝 (∫ pair, product pair ∂base.prod base)) at htendsto
  have hzero (index : ℕ) : progressionCount (model.scale index)
      (first.weight (enumerations index) (model.scale index))
      (middle.weight (enumerations index) (model.scale index))
      (last.weight (enumerations index) (model.scale index)) = 0 := by
    simp only [progressionCount, entryWeight_mul_eq_zero hfirst hlast (havoid index) hordered
      (hscale index), tsum_zero, zero_div]
  simp only [hzero] at htendsto
  exact tendsto_nhds_unique htendsto tendsto_const_nhds

private theorem ae_density_le_one {model : Model} (hmass : model.haar univ = 1)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (label : Label) :
    ∀ᵐ point ∂(volume.restrict (Ioi (0 : ℝ))).prod model.haar, label.density model point ≤ 1 := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  apply (ae_expMeasure_prod_iff model.haar one_pos).mp
  filter_upwards [Measure.rnDeriv_le_one_of_le (map_fst_restrict_le hbase label)]
    with point hpoint
  simpa only [Label.density, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top hpoint

private theorem ae_density_eq_zero_of_notMem {model : Model}
    (hmass : model.haar univ = 1)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) (label : Label) :
    ∀ᵐ point ∂(volume.restrict (Ioi (0 : ℝ))).prod model.haar,
      point.1 ∉ Ioo (label.realLower : ℝ) label.realUpper → label.density model point = 0 := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  filter_upwards [(ae_expMeasure_prod_iff model.haar one_pos).mp
    (ae_density_eq_phaseWeight_mul_condKernel_of_map_fst hmass hbase label)]
    with point hpoint hout
  rw [hpoint, indicator_of_notMem fun (hmem : 0 < point.1 ∧ point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper) ↦ hout hmem.2]

private theorem ae_density_mul_eq_zero {enumerations : ℕ → Bool → ℕ → ℕ}
    {model : Model} {first middle last : Label}
    (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index middle.colour))
    (hscale : ∀ index, 0 < model.scale index)
    (hcounts : countsArray model enumerations)
    (hclosed : IsClosed (model.group : Set Phase)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar)
    (hfirst : first.colour = middle.colour) (hlast : last.colour = middle.colour)
    (hordered : (first.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ last.rankLower) ∨
      (last.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ first.rankLower)) :
    let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
    ∀ᵐ pair ∂base.prod base, 0 < (progressionReflection pair.1 pair.2).1 →
      first.density model pair.1 * middle.density model pair.2 *
        last.density model (progressionReflection pair.1 pair.2) = 0 := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let base := ν.prod model.haar
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let reflected : (ℝ × Phase) × (ℝ × Phase) → ℝ × Phase :=
    fun pair ↦ progressionReflection pair.1 pair.2
  let lastBand := {pair | 0 < (reflected pair).1}
  let product : (ℝ × Phase) × (ℝ × Phase) → ℝ := fun pair ↦
    first.density model pair.1 * middle.density model pair.2 *
      lastBand.indicator (last.density model ∘ reflected) pair
  have hreflected : Measurable reflected := by unfold reflected progressionReflection; fun_prop
  have hlastBand : MeasurableSet lastBand := measurableSet_lt measurable_const (measurable_fst.comp hreflected)
  have hdensity (label : Label) : Measurable (label.density model) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hproduct : Measurable product :=
    ((hdensity first).comp measurable_fst).mul ((hdensity middle).comp measurable_snd) |>.mul
      (((hdensity last).comp hreflected).indicator hlastBand)
  have hnonneg (label : Label) (point : ℝ × Phase) : 0 ≤ label.density model point :=
    ENNReal.toReal_nonneg
  have hproduct_nonneg (pair) : 0 ≤ product pair :=
    mul_nonneg (mul_nonneg (hnonneg first _) (hnonneg middle _))
      (indicator_nonneg (fun _ _ ↦ hnonneg last _) pair)
  let band (label : Label) := Ioo (label.realLower : ℝ) label.realUpper ×ˢ
    (univ : Set Phase)
  let cutoff := band first ×ˢ band middle
  have hbandMeas (label : Label) : MeasurableSet (band label) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hbandFinite (label : Label) : base (band label) < ∞ := by
    rw [show base (band label) = ν (Ioo (label.realLower : ℝ) label.realUpper) *
      model.haar univ from Measure.prod_prod _ _, measure_univ, mul_one]
    exact (Measure.restrict_le_self _).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
  have hcutoff : (base.prod base) cutoff < ∞ := by
    rw [show (base.prod base) cutoff = base (band first) * base (band middle) from
      Measure.prod_prod _ _]
    exact ENNReal.mul_lt_top (hbandFinite first) (hbandFinite middle)
  have hcutoffInt : Integrable (cutoff.indicator (fun _ ↦ (1 : ℝ))) (base.prod base) :=
    (integrableOn_const (C := (1 : ℝ)) (by exact hcutoff.ne)).integrable_indicator
      ((hbandMeas first).prod (hbandMeas middle))
  have hfst : QuasiMeasurePreserving Prod.fst (base.prod base) base := quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (base.prod base) base := quasiMeasurePreserving_snd
  have hInt : Integrable product (base.prod base) := by
    apply hcutoffInt.mono' hproduct.aestronglyMeasurable
    filter_upwards [hfst.ae (ae_density_le_one hmass hbase first),
      hsnd.ae (ae_density_le_one hmass hbase middle),
      ae_progressionReflection_of_ae hclosed hmass hsupport hhaar
        (ae_density_le_one hmass hbase last),
      hfst.ae (ae_density_eq_zero_of_notMem hmass hbase first),
      hsnd.ae (ae_density_eq_zero_of_notMem hmass hbase middle)]
      with pair hfirstLe hmiddleLe hlastLe hfirstZero hmiddleZero
    rw [Real.norm_of_nonneg (hproduct_nonneg pair)]
    by_cases hcut : pair ∈ cutoff
    · rw [indicator_of_mem hcut]
      by_cases hpos : pair ∈ lastBand
      · dsimp only [product]
        rw [indicator_of_mem hpos]
        have htwo : first.density model pair.1 * middle.density model pair.2 ≤ 1 := by
          simpa only [one_mul] using mul_le_mul hfirstLe hmiddleLe (hnonneg middle _) zero_le_one
        simpa only [one_mul, Function.comp_apply, reflected] using
          mul_le_mul htwo (hlastLe hpos) (hnonneg last _) zero_le_one
      · simp [product, hpos]
    · rw [indicator_of_notMem hcut]
      have hout : pair.1.1 ∉ Ioo (first.realLower : ℝ) first.realUpper ∨
          pair.2.1 ∉ Ioo (middle.realLower : ℝ) middle.realUpper := by
        exact not_and_or.mp fun h ↦ hcut ⟨⟨h.1, mem_univ _⟩, ⟨h.2, mem_univ _⟩⟩
      rcases hout with hout | hout
      · simp [product, hfirstZero hout]
      · simp [product, hmiddleZero hout]
  have hzero : (∫ pair, product pair ∂base.prod base) = 0 :=
    integral_density_progression_eq_zero_of_countsArrayProgressions havoid hscale hcounts
      hfirst hlast hordered
  filter_upwards [(integral_eq_zero_iff_of_nonneg hproduct_nonneg hInt).mp hzero]
    with pair hpair hpos
  change product pair = (0 : ℝ) at hpair
  simpa only [product, indicator_of_mem (show pair ∈ lastBand from hpos), Function.comp_apply,
    reflected] using hpair

private def rankBin (ends : ℚ × ℚ) : Set ℝ := Ioo (ends.1 : ℝ) ends.2

private theorem ae_not_pos_condKernel_progression {enumerations : ℕ → Bool → ℕ → ℕ}
    {model : Model} (colour : Bool)
    (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index colour))
    (hscale : ∀ index, 0 < model.scale index)
    (hcounts : countsArray model enumerations)
    (hclosed : IsClosed (model.group : Set Phase)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) :
    let base := (expMeasure 1).prod model.haar
    let kernel := (layerRanks model.law colour).condKernel
    let support := fun point : ℝ × Phase ↦
      0 < point.1 ∧ 0 < weight model.law model.haar colour point
    ∀ᵐ pair ∂base.prod base, ∀ first middle last : ℚ × ℚ,
      (first.2 ≤ middle.1 ∧ middle.2 ≤ last.1 ∨ last.2 ≤ middle.1 ∧ middle.2 ≤ first.1) →
      let finalPoint := progressionReflection pair.1 pair.2
      support pair.1 → support pair.2 → support finalPoint →
      ¬ (0 < kernel pair.1 (rankBin first) ∧ 0 < kernel pair.2 (rankBin middle) ∧
        0 < kernel finalPoint (rankBin last)) := by
  let base := (volume.restrict (Ioi (0 : ℝ))).prod model.haar
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  dsimp only
  apply (ae_expMeasure_prod_prod_iff model.haar one_pos).mpr
  have hcount : ∀ᵐ pair ∂base.prod base, ∀ first middle last : Label,
      middle.colour = colour → first.colour = middle.colour → last.colour = middle.colour →
      (first.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ last.rankLower ∨
        last.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ first.rankLower) →
      0 < (progressionReflection pair.1 pair.2).1 →
      first.density model pair.1 * middle.density model pair.2 *
        last.density model (progressionReflection pair.1 pair.2) = 0 := by
    refine ae_all_iff.mpr fun first ↦ ae_all_iff.mpr fun middle ↦ ae_all_iff.mpr fun last ↦ ?_
    by_cases hmiddle : middle.colour = colour
    · have havoidMiddle : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index middle.colour) := by
        rw [hmiddle]
        exact havoid
      by_cases hfirst : first.colour = middle.colour
      · by_cases hlast : last.colour = middle.colour
        · by_cases horder : first.rankUpper ≤ middle.rankLower ∧
              middle.rankUpper ≤ last.rankLower ∨
              last.rankUpper ≤ middle.rankLower ∧ middle.rankUpper ≤ first.rankLower
          · exact (ae_density_mul_eq_zero havoidMiddle hscale hcounts hclosed hmass hsupport
              hhaar hbase hfirst hlast horder).mono fun _ hz _ _ _ _ ↦ hz
          · exact Eventually.of_forall fun _ _ _ _ h ↦ (horder h).elim
        · exact Eventually.of_forall fun _ _ _ h ↦ (hlast h).elim
      · exact Eventually.of_forall fun _ _ h ↦ (hfirst h).elim
    · exact Eventually.of_forall fun _ h ↦ (hmiddle h).elim
  have hdensity := ae_all_iff.mpr fun label ↦
    (ae_expMeasure_prod_iff model.haar one_pos).mp
      (ae_density_eq_phaseWeight_mul_condKernel_of_map_fst hmass hbase label)
  have hfst : QuasiMeasurePreserving Prod.fst (base.prod base) base := quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (base.prod base) base := quasiMeasurePreserving_snd
  filter_upwards [hcount, hfst.ae hdensity, hsnd.ae hdensity,
    ae_progressionReflection_of_ae hclosed hmass hsupport hhaar hdensity]
    with pair hzero hfirstEq hmidEq hlastEq first middle last horder hfirst hmid hlast hmasses
  let reflected := progressionReflection pair.1 pair.2
  obtain ⟨firstLower, hfirstLower⟩ := exists_rat_lt pair.1.1
  obtain ⟨firstUpper, hfirstUpper⟩ := exists_rat_gt pair.1.1
  obtain ⟨middleLower, hmiddleLower⟩ := exists_rat_lt pair.2.1
  obtain ⟨middleUpper, hmiddleUpper⟩ := exists_rat_gt pair.2.1
  obtain ⟨lastLower, hlastLower⟩ := exists_rat_lt reflected.1
  obtain ⟨lastUpper, hlastUpper⟩ := exists_rat_gt reflected.1
  let firstLabel : Label := ⟨colour, firstLower, firstUpper, first.1, first.2⟩
  let middleLabel : Label := ⟨colour, middleLower, middleUpper, middle.1, middle.2⟩
  let lastLabel : Label := ⟨colour, lastLower, lastUpper, last.1, last.2⟩
  have hcountZero := hzero firstLabel middleLabel lastLabel rfl rfl rfl horder hlast.1
  have hpos (label : Label) (point : ℝ × Phase)
      (hd : label.density model point =
        {point : ℝ × Phase | 0 < point.1 ∧
          point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper}.indicator
          (fun point ↦ weight model.law model.haar label.colour point *
            ((layerRanks model.law label.colour).condKernel point
              (Ioo (label.rankLower : ℝ) label.rankUpper)).toReal) point)
      (hreal : 0 < point.1 ∧ point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper)
      (hweight : 0 < weight model.law model.haar label.colour point)
      (hmass : 0 < (layerRanks model.law label.colour).condKernel point
        (Ioo (label.rankLower : ℝ) label.rankUpper)) : 0 < label.density model point := by
    rw [hd, indicator_of_mem (show point ∈ {point : ℝ × Phase | 0 < point.1 ∧
      point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper} from hreal)]
    exact mul_pos hweight (ENNReal.toReal_pos_iff.mpr ⟨hmass, measure_lt_top _ _⟩)
  exact (mul_pos (mul_pos
    (hpos firstLabel pair.1 (hfirstEq firstLabel) ⟨hfirst.1, hfirstLower, hfirstUpper⟩
      hfirst.2 hmasses.1)
    (hpos middleLabel pair.2 (hmidEq middleLabel) ⟨hmid.1, hmiddleLower, hmiddleUpper⟩
      hmid.2 hmasses.2.1))
    (hpos lastLabel reflected (hlastEq hlast.1 lastLabel) ⟨hlast.1, hlastLower, hlastUpper⟩
      hlast.2 hmasses.2.2)).ne' hcountZero

private theorem measure_pos_four_points {model : Model}
    (hclosed : IsClosed (model.group : Set Phase)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    {support : Set (ℝ × Phase)} (hMeas : MeasurableSet support)
    (hpos : 0 < ((expMeasure 1).prod model.haar) support) :
    let base := (expMeasure 1).prod model.haar
    0 < (base.prod base) {pair | pair.1 ∈ support ∧ pair.2 ∈ support ∧
      progressionReflection pair.1 pair.2 ∈ support ∧
      progressionReflection pair.2 pair.1 ∈ support} := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : CompactSpace model.group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let subgroupHaar := Measure.comap ((↑) : model.group → Phase) model.haar
  let : subgroupHaar.IsAddHaarMeasure :=
    isAddHaarMeasure_comap_subgroupCoe model.group hclosed model.haar hsupport hhaar
  let source := (volume : Measure ℝ).prod subgroupHaar
  let ambient := (volume : Measure ℝ).prod model.haar
  let positive := ((volume : Measure ℝ).restrict (Ioi 0)).prod model.haar
  let lift : ℝ × model.group → ℝ × Phase := Prod.map id Subtype.val
  let band := Ioi (0 : ℝ) ×ˢ (univ : Set Phase)
  let target := band ∩ support
  let : source.IsAddHaarMeasure := inferInstance
  let : SecondCountableTopology (AddCircle (1 : ℝ)) := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs
    (SecondCountableTopology ((index : ℕ) → AddCircle (1 : ℝ)))
  let : SecondCountableTopology model.group :=
    TopologicalSpace.Subtype.secondCountableTopology (model.group : Set Phase)
  have hpres : MeasurePreserving lift source ambient :=
    (MeasurePreserving.id _).prod
      (measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupport)
  have hpositive : positive = ambient.restrict band := Measure.restrict_prod_eq_prod_univ _
  have htarget : MeasurableSet target := (measurableSet_Ioi.prod MeasurableSet.univ).inter hMeas
  have hmassPositive : 0 < ambient target := by
    by_contra! hz
    have hnull : positive support = 0 := by
      rw [hpositive, Measure.restrict_apply hMeas, inter_comm]
      exact nonpos_iff_eq_zero.mp hz
    exact hpos.ne' <| (measure_eq_zero_iff_ae_notMem.mpr <|
      (ae_expMeasure_prod_iff model.haar one_pos).mpr (measure_eq_zero_iff_ae_notMem.mp hnull))
  have hlifted : 0 < source (lift ⁻¹' target) := by
    rwa [hpres.measure_preimage htarget.nullMeasurableSet]
  have hfour := measure_pos_prod_progressionReflection source (hpres.measurable htarget) hlifted
  let four : Set ((ℝ × Phase) × (ℝ × Phase)) :=
    {pair | pair.1 ∈ target ∧ pair.2 ∈ target ∧
      progressionReflection pair.1 pair.2 ∈ target ∧
      progressionReflection pair.2 pair.1 ∈ target}
  have hreflect : Measurable (fun pair : (ℝ × Phase) × (ℝ × Phase) ↦
      progressionReflection pair.1 pair.2) := by unfold progressionReflection; fun_prop
  have hfourMeas : MeasurableSet four :=
    (measurable_fst htarget).inter ((measurable_snd htarget).inter
      ((hreflect htarget).inter ((hreflect.comp measurable_swap) htarget)))
  have hposFour : 0 < (ambient.prod ambient) four := by
    rw [← (hpres.prod hpres).measure_preimage hfourMeas.nullMeasurableSet]
    exact hfour
  have hrestrict : positive.prod positive = (ambient.prod ambient).restrict (band ×ˢ band) := by
    rw [hpositive, Measure.prod_restrict]
  have hposFour' : 0 < (positive.prod positive) four := by
    have hsub : four ⊆ band ×ˢ band := fun _ h ↦ ⟨h.1.1, h.2.1.1⟩
    rw [hrestrict, Measure.restrict_apply hfourMeas, inter_eq_left.mpr hsub]
    exact hposFour
  refine pos_iff_ne_zero.mpr fun hz ↦ hposFour'.ne' (measure_eq_zero_iff_ae_notMem.mpr ?_)
  have hnull := (ae_expMeasure_prod_prod_iff model.haar one_pos).mp
    (measure_eq_zero_iff_ae_notMem.mp hz)
  filter_upwards [hnull] with pair hp hmem
  exact hp ⟨hmem.1.2, hmem.2.1.2, hmem.2.2.1.2, hmem.2.2.2.2⟩

private theorem exists_rankBins_of_lt {first middle last : ℝ}
    (hfirst : first < middle) (hlast : middle < last) :
    ∃ binFirst binMiddle binLast : ℚ × ℚ,
      binFirst.2 ≤ binMiddle.1 ∧ binMiddle.2 ≤ binLast.1 ∧
        first ∈ rankBin binFirst ∧ middle ∈ rankBin binMiddle ∧ last ∈ rankBin binLast := by
  obtain ⟨leftSplit, hleftFirst, hleftMiddle⟩ := exists_rat_btwn hfirst
  obtain ⟨rightSplit, hrightMiddle, hrightLast⟩ := exists_rat_btwn hlast
  obtain ⟨lower, hlower⟩ := exists_rat_lt first
  obtain ⟨upper, hupper⟩ := exists_rat_gt last
  exact ⟨(lower, leftSplit), (leftSplit, rightSplit), (rightSplit, upper), le_rfl, le_rfl,
    ⟨hlower, hleftFirst⟩, ⟨hleftMiddle, hrightMiddle⟩, ⟨hrightLast, hupper⟩⟩

private theorem ae_not_two_positive_rankBins {enumerations : ℕ → Bool → ℕ → ℕ}
    {model : Model} (colour : Bool)
    (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index colour))
    (hscale : ∀ index, 0 < model.scale index)
    (hcounts : countsArray model enumerations)
    (hclosed : IsClosed (model.group : Set Phase)) (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar) {mass : ℝ}
    (hmarginal : rankMarginal (model.law : Measure Entry) colour =
      volume.restrict (Icc 0 mass)) :
    let base := (expMeasure 1).prod model.haar
    let kernel := (layerRanks model.law colour).condKernel
    ∀ᵐ point ∂base, ∀ lower upper : ℚ × ℚ, lower.2 ≤ upper.1 →
      0 < point.1 → 0 < weight model.law model.haar colour point →
      ¬ (0 < kernel point (rankBin lower) ∧ 0 < kernel point (rankBin upper)) := by
  let base := (expMeasure 1).prod model.haar
  let kernel := (layerRanks model.law colour).condKernel
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  dsimp only
  refine ae_all_iff.mpr fun lower ↦ ae_all_iff.mpr fun upper ↦ ?_
  by_cases hsep : lower.2 ≤ upper.1
  · let support : Set (ℝ × Phase) := {point | 0 < point.1 ∧
      0 < weight model.law model.haar colour point ∧ 0 < kernel point (rankBin lower) ∧
        0 < kernel point (rankBin upper)}
    have hsupportMeas : MeasurableSet support := by
      change MeasurableSet ({p : ℝ × Phase | 0 < p.1} ∩
        ({p | 0 < weight model.law model.haar colour p} ∩
        ({p | 0 < kernel p (rankBin lower)} ∩ {p | 0 < kernel p (rankBin upper)})))
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const (measurable_phaseWeight model colour)).inter
          ((measurableSet_lt measurable_const (kernel.measurable_coe (s := rankBin lower) measurableSet_Ioo)).inter
            (measurableSet_lt measurable_const (kernel.measurable_coe (s := rankBin upper) measurableSet_Ioo))))
    have hnull : base support = 0 := by
      by_contra hz
      have hfour := measure_pos_four_points hclosed hmass hsupport hhaar hsupportMeas
        (pos_iff_ne_zero.mpr hz)
      have hcount := ae_not_pos_condKernel_progression colour havoid hscale hcounts hclosed hmass
        hsupport hhaar hbase
      have hswap := (Measure.measurePreserving_swap (μ := base) (ν := base)).quasiMeasurePreserving
      apply hfour.ne'
      refine measure_eq_zero_iff_ae_notMem.mpr <| (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
      · have hreflection : Measurable (fun pair : (ℝ × Phase) × (ℝ × Phase) ↦
            progressionReflection pair.1 pair.2) := by unfold progressionReflection; fun_prop
        exact ((measurable_fst hsupportMeas).inter ((measurable_snd hsupportMeas).inter
          ((hreflection hsupportMeas).inter
            ((hreflection.comp measurable_swap) hsupportMeas)))).compl
      filter_upwards [Measure.ae_ae_of_ae_prod hcount,
        Measure.ae_ae_of_ae_prod (hswap.ae hcount)] with first hforward hbackward
      by_cases hfirst : first ∈ support
      · obtain ⟨firstRank, hfirstRank⟩ :=
          (kernel first).nonempty_inter_support_of_pos hfirst.2.2.1
        have hatom : rankMarginal (model.law : Measure Entry)
            colour {firstRank} = 0 := by
          rw [← map_snd_phaseColourLaw]
          exact map_snd_phaseColourLaw_apply_singleton_of_eq_restrict_Icc hmarginal firstRank
        filter_upwards [hforward, hbackward,
          ae_condKernel_apply_singleton_eq_zero colour hbase firstRank hatom]
          with middle hcountForward hcountBackward hanti hmem
        have hmid : middle ∈ support := hmem.2.1
        have hlast : progressionReflection first middle ∈ support := hmem.2.2.1
        have hprev : progressionReflection middle first ∈ support := hmem.2.2.2
        have hdiff : 0 < kernel middle (rankBin lower \ {firstRank}) := by
          have hone : kernel middle {firstRank} = 0 := hanti hmid.2.1
          rw [measure_sdiff_null hone]
          exact hmid.2.2.1
        obtain ⟨middleRank, hmiddleRank⟩ := (kernel middle).nonempty_inter_support_of_pos hdiff
        obtain ⟨left, hleft⟩ :=
          (kernel (progressionReflection first middle)).nonempty_inter_support_of_pos hlast.2.2.2
        obtain ⟨right, hright⟩ :=
          (kernel (progressionReflection middle first)).nonempty_inter_support_of_pos hprev.2.2.2
        have hrank_lt {low high : ℝ} (hlow : low ∈ rankBin lower)
            (hhigh : high ∈ rankBin upper) : low < high :=
          hlow.2.trans ((by exact_mod_cast hsep : (lower.2 : ℝ) ≤ upper.1).trans_lt hhigh.1)
        have hbinPos {measure : Measure ℝ} {rank : ℝ} (hrank : rank ∈ measure.support)
            {bin : ℚ × ℚ} (hbin : rank ∈ rankBin bin) : 0 < measure (rankBin bin) :=
          (Measure.mem_support_iff_forall (μ := measure) rank).mp hrank _ (isOpen_Ioo.mem_nhds hbin)
        rcases lt_or_gt_of_ne (show middleRank ≠ firstRank from hmiddleRank.1.2) with hlt | hgt
        · obtain ⟨binFirst, binMiddle, binLast, hfm, hml, hf, hm, hl⟩ :=
            exists_rankBins_of_lt hlt (hrank_lt hfirstRank.1 hright.1)
          exact hcountBackward binFirst binMiddle binLast (Or.inl ⟨hfm, hml⟩)
            ⟨hmid.1, hmid.2.1⟩ ⟨hfirst.1, hfirst.2.1⟩ ⟨hprev.1, hprev.2.1⟩
            ⟨hbinPos hmiddleRank.2 hf, hbinPos hfirstRank.2 hm, hbinPos hright.2 hl⟩
        · obtain ⟨binFirst, binMiddle, binLast, hfm, hml, hf, hm, hl⟩ :=
            exists_rankBins_of_lt hgt (hrank_lt hmiddleRank.1.1 hleft.1)
          exact hcountForward binFirst binMiddle binLast (Or.inl ⟨hfm, hml⟩)
            ⟨hfirst.1, hfirst.2.1⟩ ⟨hmid.1, hmid.2.1⟩ ⟨hlast.1, hlast.2.1⟩
            ⟨hbinPos hfirstRank.2 hf, hbinPos hmiddleRank.2 hm, hbinPos hleft.2 hl⟩
      · exact Eventually.of_forall fun _ hpair ↦ hfirst hpair.1
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with point hp _ hreal hweight hbins
    exact hp ⟨hreal, hweight, hbins.1, hbins.2⟩
  · exact Eventually.of_forall fun _ h ↦ (hsep h).elim

private theorem ae_point_pos {model : Model} [SFinite model.haar] :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar, 0 < point.1 := by
  apply (ae_expMeasure_prod_iff model.haar one_pos).mpr
  exact quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

theorem ae_condKernel_eq_dirac_and_not_mem_uIoo_of_countsArrayProgressions
    {model : Model} {enumerations : ℕ → Bool → ℕ → ℕ}
    (colour : Bool) (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index colour))
    (hscale : ∀ index, 0 < model.scale index)
    (hcounts : countsArray model enumerations)
    (hclosed : IsClosed (model.group : Set Phase))
    (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar)
    (hrank : ∃ mass ∈ Icc (0 : ℝ) 1,
      rankMarginal (model.law : Measure Entry) colour =
        volume.restrict (Icc 0 mass)) :
    let base := (expMeasure 1).prod model.haar
    (∀ᵐ point ∂base, 0 < weight model.law model.haar colour point →
      (layerRanks model.law colour).condKernel point =
        Measure.dirac (phaseRank model colour point)) ∧
    (∀ᵐ pair ∂base.prod base,
      let last := progressionReflection pair.1 pair.2
      0 < last.1 → 0 < weight model.law model.haar colour pair.1 →
        0 < weight model.law model.haar colour pair.2 → 0 < weight model.law model.haar colour last →
          phaseRank model colour pair.2 ∉ Set.uIoo (phaseRank model colour pair.1)
            (phaseRank model colour last)) := by
  let base := (expMeasure 1).prod model.haar
  let kernel := (layerRanks model.law colour).condKernel
  obtain ⟨mass, -, hmarginal⟩ := hrank
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpoint : ∀ᵐ point ∂base, 0 < weight model.law model.haar colour point →
      kernel point = Measure.dirac (phaseRank model colour point) := by
    filter_upwards [ae_not_two_positive_rankBins colour havoid hscale hcounts hclosed hmass
      hsupport hhaar hbase hmarginal, ae_point_pos (model := model)]
      with point hb hp hweight
    obtain ⟨rank, hrank⟩ := exists_eq_dirac_of_not_two_pos_rat_Ioo (kernel point)
      (fun firstLower firstUpper lastLower lastUpper hsep ↦
        hb (firstLower, firstUpper) (lastLower, lastUpper) hsep hp hweight)
    have hmean : phaseRank model colour point = rank := by
      change (∫ value, value ∂kernel point) = rank
      rw [hrank, integral_dirac]
    rw [hmean, hrank]
  refine ⟨hpoint, ?_⟩
  have hfst : QuasiMeasurePreserving Prod.fst (base.prod base) base := quasiMeasurePreserving_fst
  have hsnd : QuasiMeasurePreserving Prod.snd (base.prod base) base := quasiMeasurePreserving_snd
  have hlastPoint := (ae_expMeasure_prod_prod_iff model.haar one_pos).mpr
    (ae_progressionReflection_of_ae hclosed hmass hsupport hhaar
      ((ae_expMeasure_prod_iff model.haar one_pos).mp hpoint))
  filter_upwards [ae_not_pos_condKernel_progression colour havoid hscale hcounts hclosed hmass
    hsupport hhaar hbase, hfst.ae hpoint, hsnd.ae hpoint, hlastPoint,
    hfst.ae (ae_point_pos (model := model)), hsnd.ae (ae_point_pos (model := model))]
    with pair hcount hfirst hmid hlast hrFirst hrMid
  dsimp only
  intro hl hwFirst hwMid hwLast hbetween
  have hbinPos {point : ℝ × Phase} (hp : kernel point =
      Measure.dirac (phaseRank model colour point)) {bin : ℚ × ℚ}
      (hbin : phaseRank model colour point ∈ rankBin bin) : 0 < kernel point (rankBin bin) := by
    rw [hp, Measure.dirac_apply_of_mem hbin]
    exact zero_lt_one
  rw [uIoo_eq_union] at hbetween
  rcases hbetween with hinc | hdec
  · obtain ⟨binFirst, binMiddle, binLast, hfm, hml, hf, hm, hfinal⟩ :=
      exists_rankBins_of_lt hinc.1 hinc.2
    exact hcount binFirst binMiddle binLast (Or.inl ⟨hfm, hml⟩)
      ⟨hrFirst, hwFirst⟩ ⟨hrMid, hwMid⟩ ⟨hl, hwLast⟩
      ⟨hbinPos (hfirst hwFirst) hf, hbinPos (hmid hwMid) hm,
        hbinPos (hlast hl hwLast) hfinal⟩
  · obtain ⟨binLast, binMiddle, binFirst, hlm, hmf, hfinal, hm, hf⟩ :=
      exists_rankBins_of_lt hdec.1 hdec.2
    exact hcount binFirst binMiddle binLast (Or.inr ⟨hlm, hmf⟩)
      ⟨hrFirst, hwFirst⟩ ⟨hrMid, hwMid⟩ ⟨hl, hwLast⟩
      ⟨hbinPos (hfirst hwFirst) hf, hbinPos (hmid hwMid) hm,
        hbinPos (hlast hl hwLast) hfinal⟩

theorem ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull {enumeration : Bool → ℕ → ℕ}
    (havoid : ∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour))
    {model : Model} (hmodel : model.Full enumeration) (colour : Bool) :
    let base := (ProbabilityTheory.expMeasure 1).prod model.haar
    (∀ᵐ point ∂base, 0 < weight model.law model.haar colour point →
      (layerRanks model.law colour).condKernel point =
        Measure.dirac (phaseRank model colour point)) ∧
    (∀ᵐ pair ∂base.prod base,
      let last := progressionReflection pair.1 pair.2
      0 < last.1 → 0 < weight model.law model.haar colour pair.1 →
        0 < weight model.law model.haar colour pair.2 → 0 < weight model.law model.haar colour last →
          phaseRank model colour pair.2 ∉ Set.uIoo (phaseRank model colour pair.1)
            (phaseRank model colour last)) := by
  obtain ⟨⟨hscale, _, hclosed, _, hmass, hsupport, hhaar, _, _, _, hbase, hrank, _⟩, hcounts,
    -, -⟩ := hmodel
  exact ae_condKernel_eq_dirac_and_not_mem_uIoo_of_countsArrayProgressions
    (enumerations := fun _ ↦ enumeration) colour (fun _ ↦ havoid colour) hscale hcounts hclosed
    hmass hsupport hhaar hbase (hrank colour)

theorem ae_phaseRank_ne {model : Model} [IsFiniteMeasure model.haar]
    (colour : Bool)
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (expMeasure 1).prod model.haar)
    (rank : ℝ)
    (hatom : rankMarginal (model.law : Measure Entry) colour
      {rank} = 0)
    (hpointMass : ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      0 < weight model.law model.haar colour point →
        (layerRanks model.law colour).condKernel point =
          Measure.dirac (phaseRank model colour point)) :
    ∀ᵐ point ∂(expMeasure 1).prod model.haar,
      0 < weight model.law model.haar colour point → phaseRank model colour point ≠ rank := by
  filter_upwards [hpointMass, ae_condKernel_apply_singleton_eq_zero colour hbase rank hatom]
    with point hpoint hsingleton hw heq
  have hzero := hsingleton hw
  rw [hpoint hw, heq, Measure.dirac_apply_of_mem (mem_singleton rank)] at hzero
  exact one_ne_zero hzero

end
end Submission.Obl.E197__half_arc_at_two_varying_ranks
