-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/MovingAnchors.lean
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.AnchorComparison
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.ConditionalRanks
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.PhaseDoubling

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (map_labelMarginal_withDensity_add_le_at_anchor ae_density_add_le_one_at_anchor)
open _root_.Filter _root_.MeasureTheory _root_.ProbabilityTheory Set
open Submission.Obl.E197__half_arc_at_two_varying_ranks (ae_expMeasure_prod_iff)
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Erdos197.EnumerationPhaseModel

def HasMovingAnchorInequality (model : EnumerationPhaseModel) (colour : Bool)
    (phase : PhaseProduct) : Prop :=
  ∀ᵐ source ∂(expMeasure 1).prod model.haar,
    let target := (2 * source.1, 2 • source.2 - phase)
    1 < model.phaseWeight colour source + model.phaseWeight colour target →
      model.phaseRank colour target ≤ model.phaseRank colour source


private theorem exists_separated_rankLabels (colour : Bool) {source target : ℝ × PhaseProduct}
    {sourceRank targetRank : ℝ} (hs : 0 < source.1) (ht : 0 < target.1)
    (hrank : sourceRank < targetRank) :
    ∃ first last : RankLabel, first.colour = colour ∧ last.colour = colour ∧
      0 < first.realLower ∧ (first.rankUpper : ℝ) ≤ last.rankLower ∧
      source.1 ∈ Ioo (first.realLower : ℝ) first.realUpper ∧
      target.1 ∈ Ioo (last.realLower : ℝ) last.realUpper ∧
      sourceRank ∈ Ioo (first.rankLower : ℝ) first.rankUpper ∧
      targetRank ∈ Ioo (last.rankLower : ℝ) last.rankUpper := by
  obtain ⟨sourceLower, hsl, hsourceLower⟩ := exists_rat_btwn hs
  obtain ⟨sourceUpper, hsourceUpper⟩ := exists_rat_gt source.1
  obtain ⟨targetLower, _, htargetLower⟩ := exists_rat_btwn ht
  obtain ⟨targetUpper, htargetUpper⟩ := exists_rat_gt target.1
  obtain ⟨rankLower, hrankLower⟩ := exists_rat_lt sourceRank
  obtain ⟨split, hsplitFirst, hsplitLast⟩ := exists_rat_btwn hrank
  obtain ⟨rankUpper, hrankUpper⟩ := exists_rat_gt targetRank
  exact ⟨⟨colour, sourceLower, sourceUpper, rankLower, split⟩,
    ⟨colour, targetLower, targetUpper, split, rankUpper⟩, rfl, rfl,
    by exact_mod_cast hsl, le_rfl, ⟨hsourceLower, hsourceUpper⟩,
    ⟨htargetLower, htargetUpper⟩, ⟨hrankLower, hsplitFirst⟩, ⟨hsplitLast, hrankUpper⟩⟩

private theorem density_eq_phaseWeight_of_condKernel_eq_dirac {model : EnumerationPhaseModel}
    {label : RankLabel} {point : ℝ × PhaseProduct}
    (hdensity : label.density model point =
      {point : ℝ × PhaseProduct | 0 < point.1 ∧
        point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper}.indicator
        (fun point ↦ model.phaseWeight label.colour point *
          ((model.phaseColourLaw label.colour).condKernel point
            (Ioo (label.rankLower : ℝ) label.rankUpper)).toReal) point)
    (hdirac : (model.phaseColourLaw label.colour).condKernel point =
      Measure.dirac (model.phaseRank label.colour point))
    (hpos : 0 < point.1) (hreal : point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper)
    (hrank : model.phaseRank label.colour point ∈ Ioo (label.rankLower : ℝ) label.rankUpper) :
    label.density model point = model.phaseWeight label.colour point := by
  have hmem : point ∈ {point : ℝ × PhaseProduct | 0 < point.1 ∧
      point.1 ∈ Ioo (label.realLower : ℝ) label.realUpper} := ⟨hpos, hreal⟩
  rw [hdensity, indicator_of_mem hmem, hdirac,
    Measure.dirac_apply_of_mem hrank, ENNReal.toReal_one, mul_one]

theorem hasMovingAnchorInequality_of_rankedArrayLimit
    {model : EnumerationPhaseModel} {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (colour : Bool) (havoid : ∀ index, ¬ HasMonotoneThreeTermAP (enumerations index colour))
    (hscale : ∀ index, 0 < model.scale index)
    (hclosed : IsClosed (model.group : Set PhaseProduct))
    (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hordinary : ∀ index modulus : ℕ, model.frequency index (model.ordinaryCoordinate modulus) =
      ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ)))
    (hroots : ∀ (character : ℕ →₀ ℤ) (order : ℕ), 0 < order → ∃ root : ℕ →₀ ℤ,
      ∀ point ∈ model.group, order • phaseCharacter root point = phaseCharacter character point)
    (hweak : model.HasRankedArrayLimit enumerations)
    (hbase : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (ProbabilityTheory.expMeasure 1).prod model.haar)
    (hranks : ∀ current, ∃ mass ∈ Icc (0 : ℝ) 1,
      rankedColourMarginal (model.law : Measure (RankedPhase PhaseProduct)) current =
        volume.restrict (Icc 0 mass))
    (hdirac : ∀ᵐ point ∂(ProbabilityTheory.expMeasure 1).prod model.haar,
      0 < model.phaseWeight colour point → (model.phaseColourLaw colour).condKernel point =
        Measure.dirac (model.phaseRank colour point))
    (anchorIndex : ℕ → ℕ) {phase : PhaseProduct} (hphase : phase ∈ model.group)
    (hanchor : Tendsto (fun index ↦
      enumerations index colour (anchorIndex index) • model.frequency index) atTop (𝓝 phase))
    (hprefix : Tendsto (fun index ↦
      (((Finset.range (anchorIndex index + 1)).sup (enumerations index colour) : ℕ) : ℝ) /
        model.scale index) atTop (𝓝 0)) :
    model.HasMovingAnchorInequality colour phase := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  let base := (expMeasure 1).prod model.haar
  let affine := anchorAffine phase
  have hfrequency := frequency_ordinaryCoordinate_one hordinary
  have hpush := map_weighted_base_eq_withDensity_anchorParity hpartition hscale hfrequency
    hmass hhaar ((hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure hpartition hscale).mp hweak)
    hbase hphase
  have hmap := quasiMeasurePreserving_anchorAffine hpush
  have hpos : ∀ᵐ point ∂base, 0 < point.1 := by
    apply (ae_expMeasure_prod_iff model.haar one_pos).mpr
    exact (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi)).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun point hp ↦ .of_forall fun _ ↦ hp)
  have hweight := ae_phaseWeight_le_one hbase colour
  have hdensity := ae_all_iff.mpr fun label ↦
    ae_density_eq_phaseWeight_mul_condKernel_of_map_fst hmass hbase label
  have hcount : ∀ᵐ point ∂base, ∀ first last : RankLabel, first.colour = colour →
      last.colour = colour → 0 < first.realLower → (first.rankUpper : ℝ) ≤ last.rankLower →
      first.density model point + last.density model (affine point) ≤ 1 := by
    refine ae_all_iff.mpr fun first ↦ ae_all_iff.mpr fun last ↦ ?_
    by_cases h : first.colour = colour ∧ last.colour = colour ∧ 0 < first.realLower ∧
        (first.rankUpper : ℝ) ≤ last.rankLower
    · obtain ⟨_, -, hfirstMarginal⟩ := hranks first.colour
      obtain ⟨_, -, hlastMarginal⟩ := hranks last.colour
      have hdom := map_labelMarginal_withDensity_add_le_at_anchor hpartition hscale havoid
        hfrequency ((hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure hpartition hscale).mp hweak) h.1 h.2.1 h.2.2.2 h.2.2.1
        (Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.measure_frontier_set_eq_zero_of_marginals hbase first hfirstMarginal)
        (Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.measure_frontier_set_eq_zero_of_marginals hbase last hlastMarginal)
        anchorIndex hanchor hprefix
      exact (ae_density_add_le_one_at_anchor hmass hclosed hsupport hroots hbase phase first
        last hpush hdom).mono fun _ hp _ _ _ _ ↦ hp
    · exact .of_forall fun _ hf hl hp hr ↦ (h ⟨hf, hl, hp, hr⟩).elim
  change ∀ᵐ source ∂base, 1 < model.phaseWeight colour source +
    model.phaseWeight colour (affine source) →
      model.phaseRank colour (affine source) ≤ model.phaseRank colour source
  filter_upwards [hpos, hweight, hmap.ae hweight, hdirac, hmap.ae hdirac, hdensity,
    hmap.ae hdensity, hcount] with source hs hsw htw hsd htd hsf htf hbound
  change model.phaseWeight colour source ≤ 1 at hsw
  change model.phaseWeight colour (affine source) ≤ 1 at htw
  intro hsum
  by_contra! hrank
  apply not_le_of_gt hsum
  by_cases hsource : 0 < model.phaseWeight colour source
  · by_cases htarget : 0 < model.phaseWeight colour (affine source)
    · have ht : 0 < (affine source).1 := mul_pos (by norm_num) hs
      obtain ⟨first, last, hf, hl, hp, hr, hsr, htr, hsrank, htrank⟩ :=
        exists_separated_rankLabels colour hs ht hrank
      have hfirst : first.density model source = model.phaseWeight colour source := by
        simpa only [hf] using density_eq_phaseWeight_of_condKernel_eq_dirac (hsf first)
          (by simpa only [hf] using hsd hsource) hs hsr (by simpa only [hf] using hsrank)
      have hlast : last.density model (affine source) = model.phaseWeight colour (affine source) :=
        by
          simpa only [hl] using density_eq_phaseWeight_of_condKernel_eq_dirac (htf last)
            (by simpa only [hl] using htd htarget) ht htr (by simpa only [hl] using htrank)
      rw [← hfirst, ← hlast]
      exact hbound first last hf hl hp hr
    · linarith [le_of_not_gt htarget]
  · linarith [le_of_not_gt hsource]

end Erdos197.EnumerationPhaseModel

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
