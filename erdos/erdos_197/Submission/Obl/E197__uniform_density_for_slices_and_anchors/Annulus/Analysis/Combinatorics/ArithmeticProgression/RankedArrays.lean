-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/RankedArrays.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.AnnulusDensity
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.EnumerationPhaseLimit
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.PhaseDoubling
import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.PhaseEquidistribution
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Fourier.PhaseLimits

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open Submission.Lib.RankedDilation (rankAt)
open _root_.Filter Function _root_.MeasureTheory Set
open Filter MeasureTheory
open scoped ENNReal Topology

namespace Erdos197.EnumerationPhaseModel

theorem torsion_and_haar_balance_of_hasRankedArrayLimit {model : EnumerationPhaseModel}
    {enumerations : ℕ → Bool → ℕ → ℕ}
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (hscale : ∀ index, 0 < model.scale index)
    (hranked : model.HasRankedArrayLimit enumerations)
    (hmass : model.haar univ = 1)
    (hsupport : ∀ᵐ point ∂model.haar, point ∈ model.group)
    (hhaar : ∀ point ∈ model.group,
      Measure.map (fun value ↦ point + value) model.haar = model.haar)
    (hshift : model.shift ∈ model.group)
    (hfrequency : Tendsto model.frequency atTop (𝓝 model.shift))
    (hordinary : ∀ index modulus : ℕ, model.frequency index (model.ordinaryCoordinate modulus) =
      ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ)))
    (hrates : ∀ (character : ℕ →₀ ℤ),
      let rate := fun index ↦
        model.scale index * ‖phaseCharacter character (model.frequency index)‖
      ((∀ point ∈ model.group, phaseCharacter character point = 0) →
        Tendsto rate atTop (𝓝 0)) ∧
      ((∃ point ∈ model.group, phaseCharacter character point ≠ 0) →
        Tendsto rate atTop atTop))
    (hbase : Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
      (ProbabilityTheory.expMeasure 1).prod model.haar)
    {phase : PhaseProduct} (hphase : phase ∈ model.group) :
    (∀ (character : ℕ →₀ ℤ),
        (∃ order : ℕ, 0 < order ∧ ∀ point ∈ model.group,
          order • phaseCharacter character point = 0) →
        phaseCharacter character model.shift = 0 →
        ∀ point ∈ model.group, phaseCharacter character point = 0) ∧
      ENNReal.ofReal (1 / 2) •
        (Measure.map (fun point ↦ (2 : ℕ) • point - phase) model.haar +
          Measure.map (fun point ↦ (2 : ℕ) • point - phase - model.shift) model.haar) =
        model.haar := by
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  have hphaseRates : HasPhaseRates model.scale model.frequency (phaseRelations model.group) :=
    fun character ↦ ⟨(hrates character).1, (hrates character).2 ∘ not_mem_phaseRelations_iff.mp⟩
  have hrow := frequency_ordinaryCoordinate_one hordinary
  have hweak := (hasRankedArrayLimit_iff_tendsto_rankedFiniteMeasure hpartition hscale).1 hranked
  have hhalf := half_smul_map_two_nsmul_haar_of_tendsto_rankedFiniteMeasure hpartition hscale
    hweak hrow hbase hhaar hsupport hphaseRates
  exact ⟨HasPhaseRates.mem_phaseRelations_of_torsion_of_phaseCharacter_eq_zero hphaseRates hfrequency,
    half_smul_add_map_two_nsmul_sub_haar hsupport hhaar
      (fun _ ↦ coord_eq_zero_or_halfPhase_of_hasPhaseRates hphaseRates hrow) hshift
      (shift_ordinaryCoordinate_one_eq_halfPhase hfrequency hrow) hhalf hphase⟩

private theorem anchor_bounds {enumeration : ℕ → ℕ} {anchor entry : ℕ}
    (hentry : entry ∈ range enumeration) (hside : entry = anchor ∨ entry = anchor + 1)
    {scale : ℝ} (hscale : 0 < scale) :
    let position := invFun enumeration entry
    let bound := (adjacentAnchorPrefixSize enumeration anchor : ℝ) / scale
    0 ≤ (entry : ℝ) / scale ∧ (entry : ℝ) / scale ≤ bound ∧
    0 ≤ rankAt enumeration scale position ∧
    rankAt enumeration scale position ≤ bound ∧
    0 ≤ (((Finset.range (position + 1)).sup enumeration : ℕ) : ℝ) / scale ∧
    (((Finset.range (position + 1)).sup enumeration : ℕ) : ℝ) / scale ≤ bound := by
  let position := invFun enumeration entry
  let stop := max (invFun enumeration anchor) (invFun enumeration (anchor + 1))
  have hposition : position ≤ stop := by
    rcases hside with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hprefix : (Finset.range (position + 1)).sup enumeration ≤
      (Finset.range (stop + 1)).sup enumeration :=
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hposition))
  have hvalue : entry ≤ (Finset.range (position + 1)).sup enumeration := by
    rw [← invFun_eq hentry]
    exact Finset.le_sup (f := enumeration) (Finset.mem_range.mpr (Nat.lt_succ_self position))
  have hprefixBound : (Finset.range (position + 1)).sup enumeration ≤
      adjacentAnchorPrefixSize enumeration anchor := hprefix.trans (Nat.le_add_left _ _)
  have hpositionBound : position ≤ adjacentAnchorPrefixSize enumeration anchor :=
    hposition.trans (Nat.le_add_right _ _)
  have hrank : (∑ earlier ∈ Finset.range position,
      Real.exp (-(enumeration earlier : ℝ) / scale)) ≤ (position : ℝ) := by
    calc
      _ ≤ ∑ _earlier ∈ Finset.range position, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro earlier _
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) hscale.le)
      _ = _ := by simp
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ hscale.le, ?_, ?_, by positivity,
    div_le_div_of_nonneg_right ?_ hscale.le⟩
  · exact_mod_cast hvalue.trans hprefixBound
  · unfold rankAt
    positivity
  · unfold rankAt
    exact div_le_div_of_nonneg_right (hrank.trans (by exact_mod_cast hpositionBound)) hscale.le
  · exact_mod_cast hprefixBound

private theorem tendsto_anchor_of_tendsto_adjacentAnchorPrefixSize
    (enumeration : ℕ → ℕ → ℕ) {anchor entry : ℕ → ℕ} {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hentry : ∀ index, entry index ∈ range (enumeration index))
    (hside : ∀ index, entry index = anchor index ∨ entry index = anchor index + 1)
    (hprefix : Tendsto (fun index ↦
      (adjacentAnchorPrefixSize (enumeration index) (anchor index) : ℝ) / scale index)
      atTop (𝓝 0)) :
    Tendsto (fun index ↦ (entry index : ℝ) / scale index) atTop (𝓝 0) ∧
    Tendsto (fun index ↦ rankAt (enumeration index) (scale index)
      (invFun (enumeration index) (entry index))) atTop (𝓝 0) ∧
    Tendsto (fun index ↦
      (((Finset.range (invFun (enumeration index) (entry index) + 1)).sup (enumeration index) :
        ℕ) : ℝ) / scale index) atTop (𝓝 0) := by
  have hbound index := anchor_bounds (hentry index) (hside index) (hscale index)
  exact ⟨squeeze_zero (fun index ↦ (hbound index).1) (fun index ↦ (hbound index).2.1) hprefix,
    squeeze_zero (fun index ↦ (hbound index).2.2.1) (fun index ↦ (hbound index).2.2.2.1) hprefix,
    squeeze_zero (fun index ↦ (hbound index).2.2.2.2.1)
      (fun index ↦ (hbound index).2.2.2.2.2) hprefix⟩

theorem exists_rankedArrayLimit_with_adjacentAnchors
    (enumerations : ℕ → Bool → ℕ → ℕ)
    (hpartition : ∀ index, IsEnumerationPartition (enumerations index))
    (scale : ℕ → ℝ) (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) (prescribed : ℕ → PhaseProduct)
    (hprescribed : HasPhaseRateDichotomy scale prescribed)
    (colour : Bool) (anchor : ℕ → ℕ)
    (hanchor : ∀ index, anchor index ∈ range (enumerations index colour) ∧
      anchor index + 1 ∈ range (enumerations index colour))
    (hprefix : Tendsto (fun index ↦
      (adjacentAnchorPrefixSize (enumerations index colour) (anchor index) : ℝ) / scale index)
      atTop (𝓝 0)) :
    ∃ (model : EnumerationPhaseModel) (subsequence coordinate : ℕ → ℕ) (phase : PhaseProduct),
      StrictMono subsequence ∧ model.scale = scale ∘ subsequence ∧
      (∀ index, projectPhase coordinate (model.frequency index) =
        prescribed (subsequence index)) ∧
      IsClosed (model.group : Set PhaseProduct) ∧ model.shift ∈ model.group ∧
      model.haar univ = 1 ∧ (∀ᵐ point ∂model.haar, point ∈ model.group) ∧
      (∀ point ∈ model.group, Measure.map (fun value ↦ point + value) model.haar = model.haar) ∧
      Tendsto model.frequency atTop (𝓝 model.shift) ∧
      (∀ index modulus : ℕ, model.frequency index (model.ordinaryCoordinate modulus) =
        ((1 / ((modulus : ℝ) + 1) : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ (character : ℕ →₀ ℤ) (order : ℕ), 0 < order → ∃ root : ℕ →₀ ℤ,
        ∀ point ∈ model.group,
          order • phaseCharacter root point = phaseCharacter character point) ∧
      (∀ (character : ℕ →₀ ℤ),
        let rate := fun index ↦
          model.scale index * ‖phaseCharacter character (model.frequency index)‖
        ((∀ point ∈ model.group, phaseCharacter character point = 0) →
          Tendsto rate atTop (𝓝 0)) ∧
        ((∃ point ∈ model.group, phaseCharacter character point ≠ 0) →
          Tendsto rate atTop atTop)) ∧
      model.HasRankedArrayLimit (enumerations ∘ subsequence) ∧
      model.CountsArrayProgressions (enumerations ∘ subsequence) ∧
      Measure.map Prod.fst (model.law : Measure (RankedPhase PhaseProduct)) =
        (ProbabilityTheory.expMeasure 1).prod model.haar ∧
      (∀ current, ∃ mass ∈ Icc (0 : ℝ) 1,
        rankedColourMarginal (model.law : Measure (RankedPhase PhaseProduct)) current =
          volume.restrict (Icc 0 mass)) ∧
      phase ∈ model.group ∧ phase + model.shift ∈ model.group ∧
      Tendsto (fun index ↦ anchor (subsequence index) • model.frequency index) atTop (𝓝 phase) ∧
      Tendsto (fun index ↦ (anchor (subsequence index) + 1) • model.frequency index)
        atTop (𝓝 (phase + model.shift)) ∧
      let enumeration := fun index ↦ enumerations (subsequence index) colour
      let first := fun index ↦ invFun (enumeration index) (anchor (subsequence index))
      let second := fun index ↦ invFun (enumeration index) (anchor (subsequence index) + 1)
      (∀ index, enumeration index (first index) = anchor (subsequence index)) ∧
      (∀ index, enumeration index (second index) = anchor (subsequence index) + 1) ∧
      Tendsto (fun index ↦ rankAt (enumeration index) (model.scale index) (first index))
        atTop (𝓝 0) ∧
      Tendsto (fun index ↦ rankAt (enumeration index) (model.scale index) (second index))
        atTop (𝓝 0) ∧
      Tendsto (fun index ↦ (((Finset.range (first index + 1)).sup (enumeration index) : ℕ) : ℝ) /
        model.scale index) atTop (𝓝 0) ∧
      Tendsto (fun index ↦ (((Finset.range (second index + 1)).sup (enumeration index) : ℕ) : ℝ) /
        model.scale index) atTop (𝓝 0) := by
  obtain ⟨original, rows, coordinate, hmem, hrows, hscaleEq, hcoordinate, hclosed, hshiftGroup,
    hmass, hsupport, hhaar, hfrequency, hordinary, hroots, hrates, hweak, hcounts, hbase, hranks⟩ :=
    exists_rankedArrayLimit_counts_preserving_coordinates_and_phaseRelations enumerations
      hpartition scale hscale hdiverge prescribed hprescribed
  obtain ⟨phase, select, hselect, hphase⟩ := CompactSpace.tendsto_subseq
    (fun index ↦ anchor (rows index) • original.frequency index)
  let model : EnumerationPhaseModel := { original with
    scale := original.scale ∘ select
    frequency := original.frequency ∘ select }
  let subsequence := rows ∘ select
  have hsub : StrictMono subsequence := hrows.comp hselect
  have hmodelScale : model.scale = scale ∘ subsequence := by
    change original.scale ∘ select = scale ∘ subsequence
    rw [hscaleEq]
    rfl
  let enumeration := fun index ↦ enumerations (subsequence index) colour
  let firstEntry := anchor ∘ subsequence
  let secondEntry := fun index ↦ firstEntry index + 1
  change Tendsto (fun index ↦ firstEntry index • model.frequency index) atTop (𝓝 phase) at hphase
  have hpos (index : ℕ) : 0 < model.scale index := by
    rw [hmodelScale]
    exact hscale (subsequence index)
  have hprefixSub : Tendsto (fun index ↦
      (adjacentAnchorPrefixSize (enumeration index) (firstEntry index) : ℝ) / model.scale index)
      atTop (𝓝 0) := by
    rw [hmodelScale]
    exact hprefix.comp hsub.tendsto_atTop
  have hfirst (index : ℕ) : firstEntry index ∈ range (enumeration index) :=
    (hanchor (subsequence index)).1
  have hsecond (index : ℕ) : secondEntry index ∈ range (enumeration index) :=
    (hanchor (subsequence index)).2
  obtain ⟨hvalue, hfirstRank, hfirstPrefix⟩ :=
    tendsto_anchor_of_tendsto_adjacentAnchorPrefixSize enumeration hpos hfirst
      (fun _ ↦ Or.inl rfl) hprefixSub
  obtain ⟨-, hsecondRank, hsecondPrefix⟩ :=
    tendsto_anchor_of_tendsto_adjacentAnchorPrefixSize enumeration hpos hsecond
      (fun _ ↦ Or.inr rfl) hprefixSub
  have hfreq : Tendsto model.frequency atTop (𝓝 model.shift) :=
    hfrequency.comp hselect.tendsto_atTop
  have hphaseAdd : Tendsto (fun index ↦ secondEntry index • model.frequency index)
      atTop (𝓝 (phase + model.shift)) := by
    simpa only [secondEntry, add_nsmul, one_nsmul] using hphase.add hfreq
  have hphaseGroup : phase ∈ model.group := by
    apply hmem
    intro character hcharacter
    exact phaseCharacter_eq_zero_of_tendsto_nsmul hpos hphase hvalue
      (((hrates character).1 hcharacter).comp hselect.tendsto_atTop)
  refine ⟨model, subsequence, coordinate, phase, hsub, hmodelScale,
    fun index ↦ hcoordinate (select index), hclosed, hshiftGroup, hmass, hsupport, hhaar, hfreq,
    fun index modulus ↦ hordinary (select index) modulus, hroots, ?_, ?_, ?_, hbase, hranks,
    hphaseGroup, model.group.add_mem hphaseGroup hshiftGroup, hphase, hphaseAdd,
    fun index ↦ invFun_eq (hfirst index), fun index ↦ invFun_eq (hsecond index),
    hfirstRank, hsecondRank, hfirstPrefix, hsecondPrefix⟩
  · intro character
    exact ⟨fun hzero ↦ ((hrates character).1 hzero).comp hselect.tendsto_atTop,
      fun hnonzero ↦ ((hrates character).2 hnonzero).comp hselect.tendsto_atTop⟩
  · intro test
    exact (hweak test).comp hselect.tendsto_atTop
  · intro first middle last
    exact (hcounts first middle last).comp hselect.tendsto_atTop

end Erdos197.EnumerationPhaseModel

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
