-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/UniformAnnulusDensity.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.AnnulusDensity
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.ProgressionRestrictions
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.PureBands
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.RankedAnnulusDensity
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.RankedArrays
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.RealSections

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter _root_.MeasureTheory Set
open Filter MeasureTheory
open scoped Topology

namespace Erdos197

open EnumerationPhaseModel

theorem exists_pos_eventually_le_annulusProportion {lower upper : ℝ}
    (hlower : 0 < lower) (hwide : 2 * lower < upper) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ enumeration : Bool → ℕ → ℕ,
      IsEnumerationPartition enumeration →
      (∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour)) →
      ∀ colour, ∀ᶠ scale in atTop, bound ≤
        annulusProportion (range (enumeration colour)) lower upper scale := by
  by_contra hfail
  have hwidth : lower < upper := by linarith
  obtain ⟨enumerations, scale, anchor, hpartition, havoid, hscale, hdiverge, hanchor,
    hprefix, hsparse, -⟩ := exists_annulusArray_with_adjacentAnchors_of_not_uniform hlower
      hwidth hfail
  have hzeroRate : HasPhaseRateDichotomy scale (fun _ ↦ 0) := by
    intro character
    left
    have hchar : phaseCharacter character 0 = 0 := (phaseCharacterHom character).map_zero
    simpa only [hchar, norm_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))
  obtain ⟨model, subsequence, _, phase, hsub, hscaleEq, -, hclosed, hshift, hmass,
    hsupport, hhaar, hfrequency, hordinary, hroots, hrates, hlimit, hcounts, hbase, hranks,
    hphaseGroup, hphaseAddGroup, hphase, hphaseAdd, hfirstEq, hsecondEq, -, -, hfirstPrefix,
    hsecondPrefix⟩ := exists_rankedArrayLimit_with_adjacentAnchors
      enumerations hpartition scale hscale hdiverge (fun _ ↦ 0)
      hzeroRate true anchor hanchor hprefix
  let : IsProbabilityMeasure model.haar := ⟨hmass⟩
  have hrowPartition (index : ℕ) : IsEnumerationPartition ((enumerations ∘ subsequence) index) :=
    hpartition (subsequence index)
  have hrowScale (index : ℕ) : 0 < model.scale index := by
    rw [hscaleEq]
    exact hscale (subsequence index)
  have hrowAvoid (index : ℕ) :
      ¬ HasMonotoneThreeTermAP ((enumerations ∘ subsequence) index true) :=
    havoid (subsequence index) true
  have hrowSparse : Tendsto (fun index ↦
      annulusProportion (range ((enumerations ∘ subsequence) index false))
        lower upper (model.scale index)) atTop (𝓝 0) := by
    simpa only [hscaleEq, Function.comp_def] using hsparse.comp hsub.tendsto_atTop
  have hzero := model.rankedLaw_colour_realBand_eq_zero_of_annulusProportion_tendsto_zero
    hlimit (fun index ↦ (hrowPartition index).1 false) hrowSparse
  have hpure : ∀ᵐ point ∂(volume.restrict (Ioo lower upper)).prod model.haar,
      model.phaseWeight true point = 1 :=
    ae_phaseWeight_not_eq_one_of_rankedLaw_colour_realBand_eq_zero
      (model := model) (colour := false) (upper := upper) hbase hlower.le hzero
  obtain ⟨rank, hrank, hrankEq, hatomless⟩ := model.exists_measurable_phaseRank_of_pure_band
    true hrowAvoid hrowScale hcounts hclosed hmass hsupport hhaar hbase (hranks true)
    hlower hwidth hpure
  have hdirac := (ae_condKernel_eq_dirac_and_not_mem_uIoo_of_countsArrayProgressions (model := model)
    true hrowAvoid hrowScale hcounts hclosed hmass hsupport hhaar hbase (hranks true)).1
  have hcompare := model.hasMovingAnchorInequality_of_rankedArrayLimit
    hrowPartition true hrowAvoid hrowScale hclosed hmass hsupport hhaar hordinary hroots
    hlimit hbase hranks hdirac
  have hfirst : model.HasMovingAnchorInequality true phase := by
    refine hcompare (fun index ↦ Function.invFun (enumerations (subsequence index) true)
      (anchor (subsequence index))) hphaseGroup ?_ hfirstPrefix
    simpa only [Function.comp_apply, hfirstEq] using hphase
  have hsecond : model.HasMovingAnchorInequality true (phase + model.shift) := by
    refine hcompare (fun index ↦ Function.invFun (enumerations (subsequence index) true)
      (anchor (subsequence index) + 1)) hphaseAddGroup ?_ hsecondPrefix
    simpa only [Function.comp_apply, hsecondEq] using hphaseAdd
  obtain ⟨htorsion, hbalance⟩ := torsion_and_haar_balance_of_hasRankedArrayLimit hrowPartition
    hrowScale hlimit hmass hsupport hhaar hshift hfrequency hordinary hrates hbase hphaseGroup
  exact model.false_of_pure_band_of_hasMovingAnchorInequality hsupport hhaar htorsion
    hbalance hfirst hsecond hlower hwide hpure rank hrank hrankEq hatomless

theorem exists_pos_eventually_le_annulusProportion_affine_preimage {lower upper : ℝ}
    (hlower : 0 < lower) (hwide : 2 * lower < upper) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ enumeration : Bool → ℕ → ℕ,
      IsEnumerationPartition enumeration →
      (∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour)) →
      ∀ (colour : Bool) (offset modulus : ℕ), 0 < modulus →
        ∀ᶠ scale in Filter.atTop, bound ≤
          annulusProportion ((fun entry : ℕ ↦ offset + modulus * entry) ⁻¹'
            Set.range (enumeration colour)) lower upper scale := by
  classical
  obtain ⟨bound, hboundPos, huniform⟩ := exists_pos_eventually_le_annulusProportion hlower hwide
  refine ⟨bound, hboundPos, ?_⟩
  intro enumeration hpartition havoid colour offset modulus hmodulus
  obtain ⟨restricted, _, hrestricted, hrestrictedAvoid, hrange, _⟩ :=
    hpartition.exists_affine_reindex havoid (offset := offset) hmodulus
  filter_upwards [huniform restricted hrestricted hrestrictedAvoid colour,
    eventually_gt_atTop (0 : ℝ)] with scale hbound hscale
  let preimage := (fun entry : ℕ ↦ offset + modulus * entry) ⁻¹' Set.range (enumeration colour)
  have hproportion : annulusProportion (preimage ∩ Ioi 0) lower upper scale =
      annulusProportion preimage lower upper scale := by
    unfold annulusProportion
    rw [Finset.filter_congr_decidable, Finset.filter_congr_decidable]
    apply congrArg (fun value : ℝ ↦ value / (scale * (upper - lower)))
    apply congrArg (fun count : ℕ ↦ (count : ℝ))
    apply congrArg Finset.card
    apply Finset.filter_congr
      (s := Finset.Icc (Nat.ceil (scale * lower)) (Nat.floor (scale * upper)))
      (p := fun entry ↦ entry ∈ preimage ∩ Ioi 0) (q := fun entry ↦ entry ∈ preimage)
    intro entry hentry
    have hpos : entry ∈ Ioi (0 : ℕ) :=
      lt_of_lt_of_le (Nat.ceil_pos.mpr (mul_pos hscale hlower)) (Finset.mem_Icc.mp hentry).1
    exact and_iff_left hpos
  rw [hrange colour] at hbound
  exact hproportion ▸ hbound

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
