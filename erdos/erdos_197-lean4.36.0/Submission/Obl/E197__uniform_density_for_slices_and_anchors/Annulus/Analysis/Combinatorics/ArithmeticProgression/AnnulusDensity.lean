-- Source in the supplied problem: Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/AnnulusDensity.lean
import Mathlib
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.Enumeration
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.RankLimits
import Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus.Analysis.Combinatorics.ArithmeticProgression.Anchors

namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.Erdos197

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
open _root_.Filter Set
open Filter
open scoped Topology

namespace Erdos197

noncomputable def annulusProportion (colour : Set ℕ) (lower upper scale : ℝ) : ℝ :=
  letI := Classical.propDecidable
  ((Finset.Icc (Nat.ceil (scale * lower)) (Nat.floor (scale * upper))).filter
    (fun entry ↦ entry ∈ colour)).card / (scale * (upper - lower))

noncomputable def adjacentAnchorPrefixSize (enumeration : ℕ → ℕ) (anchor : ℕ) : ℕ :=
  let stop := max (Function.invFun enumeration anchor) (Function.invFun enumeration (anchor + 1))
  stop + (Finset.range (stop + 1)).sup enumeration

private theorem annulusProportion_false_add_true {enumeration : Bool → ℕ → ℕ}
    (hpartition : IsEnumerationPartition enumeration) {lower upper scale : ℝ}
    (hlower : 0 < lower) (hscale : 0 < scale) :
    annulusProportion (range (enumeration false)) lower upper scale +
      annulusProportion (range (enumeration true)) lower upper scale =
      ((Finset.Icc (Nat.ceil (scale * lower)) (Nat.floor (scale * upper))).card : ℝ) /
        (scale * (upper - lower)) := by
  classical
  let interval := Finset.Icc (Nat.ceil (scale * lower)) (Nat.floor (scale * upper))
  have hfilter :
      interval.filter (fun entry ↦ entry ∈ range (enumeration true)) =
        interval.filter (fun entry ↦ entry ∉ range (enumeration false)) := by
    refine Finset.filter_congr fun entry hentry ↦ ?_
    have hceil : 1 ≤ Nat.ceil (scale * lower) := Nat.ceil_pos.mpr (mul_pos hscale hlower)
    have hpos : entry ∈ Ioi (0 : ℕ) :=
      lt_of_lt_of_le hceil (Finset.mem_Icc.mp hentry).1
    rw [← hpartition.2.2] at hpos
    constructor
    · intro htrue hfalse
      exact Set.disjoint_left.mp hpartition.2.1 hfalse htrue
    · intro hnot
      exact hpos.resolve_left hnot
  unfold annulusProportion
  rw [← add_div, ← Nat.cast_add]
  have hcard :
      (interval.filter (fun entry ↦ entry ∈ range (enumeration false))).card +
        (interval.filter (fun entry ↦ entry ∈ range (enumeration true))).card =
        interval.card := by
    rw [hfilter]
    exact Finset.card_filter_add_card_filter_not _
  congr 1
  exact congrArg Nat.cast hcard

private theorem tendsto_annulus_card_div {lower upper : ℝ} (hlower : 0 < lower)
    (hwidth : lower < upper) {scale : ℕ → ℝ} (hscale : ∀ index, 0 < scale index)
    (hdiverge : Tendsto scale atTop atTop) :
    Tendsto (fun index ↦
      ((Finset.Icc (Nat.ceil (scale index * lower))
        (Nat.floor (scale index * upper))).card : ℝ) / (scale index * (upper - lower)))
      atTop (𝓝 1) := by
  have hdiffPos : 0 < upper - lower := sub_pos.mpr hwidth
  have hdenDiv : Tendsto (fun index ↦ scale index * (upper - lower)) atTop atTop :=
    hdiverge.atTop_mul_const hdiffPos
  have herr : Tendsto (fun index ↦ 1 / (scale index * (upper - lower))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdenDiv
  have hlowTend :
      Tendsto (fun index ↦ 1 - 1 / (scale index * (upper - lower))) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub herr
  have hhighTend :
      Tendsto (fun index ↦ 1 + 1 / (scale index * (upper - lower))) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlowTend hhighTend ?_ ?_ <;> intro index
  · have hs : 0 < scale index := hscale index
    have hdenPos : 0 < scale index * (upper - lower) := mul_pos hs hdiffPos
    have hupper : 0 < upper := hlower.trans hwidth
    have hfloor : scale index * upper - 1 < (Nat.floor (scale index * upper) : ℝ) :=
      Nat.sub_one_lt_floor _
    have hceil : (Nat.ceil (scale index * lower) : ℝ) < scale index * lower + 1 :=
      Nat.ceil_lt_add_one (mul_pos hs hlower).le
    have hcard :
        scale index * (upper - lower) - 1 ≤
          ((Finset.Icc (Nat.ceil (scale index * lower))
            (Nat.floor (scale index * upper))).card : ℝ) := by
      rw [Nat.card_Icc]
      by_cases hle : Nat.ceil (scale index * lower) ≤ Nat.floor (scale index * upper) + 1
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        linarith
      · have hzero :
            Nat.floor (scale index * upper) + 1 - Nat.ceil (scale index * lower) = 0 :=
          Nat.sub_eq_zero_of_le (le_of_not_ge hle)
        have hlt : Nat.floor (scale index * upper) + 1 < Nat.ceil (scale index * lower) :=
          lt_of_not_ge hle
        have hcast :
            (Nat.floor (scale index * upper) : ℝ) + 1 < (Nat.ceil (scale index * lower) : ℝ) := by
          exact_mod_cast hlt
        rw [hzero, Nat.cast_zero]
        linarith
    calc
      1 - 1 / (scale index * (upper - lower)) =
          (scale index * (upper - lower) - 1) / (scale index * (upper - lower)) := by
        rw [sub_div, div_self hdenPos.ne']
      _ ≤ ((Finset.Icc (Nat.ceil (scale index * lower))
            (Nat.floor (scale index * upper))).card : ℝ) /
          (scale index * (upper - lower)) :=
        div_le_div_of_nonneg_right hcard hdenPos.le
  · have hs : 0 < scale index := hscale index
    have hdenPos : 0 < scale index * (upper - lower) := mul_pos hs hdiffPos
    have hupper : 0 < upper := hlower.trans hwidth
    have hfloor : (Nat.floor (scale index * upper) : ℝ) ≤ scale index * upper :=
      Nat.floor_le (mul_pos hs hupper).le
    have hceil : scale index * lower ≤ (Nat.ceil (scale index * lower) : ℝ) :=
      Nat.le_ceil _
    have hcard :
        ((Finset.Icc (Nat.ceil (scale index * lower))
          (Nat.floor (scale index * upper))).card : ℝ) ≤
          scale index * (upper - lower) + 1 := by
      rw [Nat.card_Icc]
      by_cases hle : Nat.ceil (scale index * lower) ≤ Nat.floor (scale index * upper) + 1
      · rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        linarith
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
        linarith
    calc
      ((Finset.Icc (Nat.ceil (scale index * lower))
          (Nat.floor (scale index * upper))).card : ℝ) / (scale index * (upper - lower)) ≤
          (scale index * (upper - lower) + 1) / (scale index * (upper - lower)) :=
        div_le_div_of_nonneg_right hcard hdenPos.le
      _ = 1 + 1 / (scale index * (upper - lower)) := by
        rw [add_div, div_self hdenPos.ne']

theorem exists_annulusArray_with_adjacentAnchors_of_not_uniform {lower upper : ℝ}
    (hlower : 0 < lower) (hwidth : lower < upper)
    (hfail : ¬ ∃ bound : ℝ, 0 < bound ∧ ∀ enumeration : Bool → ℕ → ℕ,
      IsEnumerationPartition enumeration →
      (∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour)) →
      ∀ colour, ∀ᶠ scale in atTop, bound ≤
        annulusProportion (range (enumeration colour)) lower upper scale) :
    ∃ (enumerations : ℕ → Bool → ℕ → ℕ) (scale : ℕ → ℝ) (anchor : ℕ → ℕ),
      (∀ index, IsEnumerationPartition (enumerations index)) ∧
      (∀ index colour, ¬ HasMonotoneThreeTermAP (enumerations index colour)) ∧
      (∀ index, 0 < scale index) ∧ Tendsto scale atTop atTop ∧
      (∀ index, anchor index ∈ range (enumerations index true) ∧
        anchor index + 1 ∈ range (enumerations index true)) ∧
      Tendsto (fun index ↦
        (adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) / scale index)
        atTop (𝓝 0) ∧
      Tendsto (fun index ↦ annulusProportion (range (enumerations index false))
        lower upper (scale index)) atTop (𝓝 0) ∧
      Tendsto (fun index ↦ annulusProportion (range (enumerations index true))
        lower upper (scale index)) atTop (𝓝 1) := by
  have hperIndex (index : ℕ) :
      ∃ (enumeration : Bool → ℕ → ℕ) (s : ℝ) (a : ℕ),
        IsEnumerationPartition enumeration ∧
        (∀ colour, ¬ HasMonotoneThreeTermAP (enumeration colour)) ∧
        ((index : ℝ) + 1) * ((adjacentAnchorPrefixSize (enumeration true) a : ℝ) + 1) ≤ s ∧
        a ∈ range (enumeration true) ∧
        a + 1 ∈ range (enumeration true) ∧
        annulusProportion (range (enumeration false)) lower upper s < 1 / ((index : ℝ) + 1) := by
    have htol : (0 : ℝ) < 1 / ((index : ℝ) + 1) := by positivity
    have hnot := not_and.mp (not_exists.mp hfail (1 / ((index : ℝ) + 1))) htol
    rw [not_forall] at hnot
    obtain ⟨enum0, hnot⟩ := hnot
    rw [not_imp] at hnot
    obtain ⟨hpart0, hnot⟩ := hnot
    rw [not_imp] at hnot
    obtain ⟨havoid0, hnot⟩ := hnot
    rw [not_forall] at hnot
    obtain ⟨colour0, hnot⟩ := hnot
    let enum : Bool → ℕ → ℕ :=
      fun colour ↦ if colour0 then enum0 (!colour) else enum0 colour
    have hpart : IsEnumerationPartition enum := by
      cases colour0
      · exact hpart0
      · exact hpart0.swap
    have havoid : ∀ colour, ¬ HasMonotoneThreeTermAP (enum colour) := by
      intro colour
      cases colour0
      · exact havoid0 colour
      · exact havoid0 (!colour)
    have hfalse : enum false = enum0 colour0 := by
      cases colour0 <;> rfl
    have hnotFalse :
        ¬ ∀ᶠ s in atTop,
          1 / ((index : ℝ) + 1) ≤ annulusProportion (range (enum false)) lower upper s := by
      rwa [hfalse]
    have hcover : Set.range (fun entry : ℕ ↦ 1 + 1 * entry) ⊆
        Set.range (enum false) ∪ Set.range (enum true) := by
      rw [hpart.2.2]
      rintro _ ⟨entry, rfl⟩
      simp
    obtain ⟨_, ⟨anchor0, hfirst, hsecond⟩⟩ :=
      exists_adjacent_mem_affine_of_disjoint_of_not_hasMonotoneThreeTermAP
        (hpart.1 false) (hpart.1 true) hpart.2.1
        (havoid false) (havoid true) Nat.zero_lt_one hcover
    have hstep : 1 + 1 * (anchor0 + 1) = 1 + 1 * anchor0 + 1 := by omega
    rw [hstep] at hsecond
    rw [Filter.not_eventually, Filter.frequently_atTop] at hnotFalse
    let cutoff : ℝ :=
      ((index : ℝ) + 1) * ((adjacentAnchorPrefixSize (enum true) (1 + 1 * anchor0) : ℝ) + 1)
    obtain ⟨s, hsge, hslt⟩ := hnotFalse cutoff
    rw [not_le] at hslt
    exact ⟨enum, s, 1 + 1 * anchor0, hpart, havoid, hsge, hfirst, hsecond, hslt⟩
  choose enumerations scale anchor hspec using hperIndex
  have hpart : ∀ index, IsEnumerationPartition (enumerations index) :=
    fun index ↦ (hspec index).1
  have havoid : ∀ index colour, ¬ HasMonotoneThreeTermAP (enumerations index colour) :=
    fun index ↦ (hspec index).2.1
  have hgeCutoff (index : ℕ) :
      ((index : ℝ) + 1) *
        ((adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) + 1) ≤
        scale index :=
    (hspec index).2.2.1
  have hscalePos : ∀ index, 0 < scale index := fun index ↦ by
    have hindexPos : (0 : ℝ) < (index : ℝ) + 1 := by positivity
    have hprefixPos :
        (1 : ℝ) ≤ (adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (adjacentAnchorPrefixSize (enumerations index true) (anchor index))]
    have hprod : 0 < ((index : ℝ) + 1) *
        ((adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) + 1) := by
      positivity
    exact hprod.trans_le (hgeCutoff index)
  have hscaleDiv : Tendsto scale atTop atTop := by
    have hindexTend : Tendsto (fun index : ℕ ↦ (index : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono (fun index ↦ ?_) hindexTend
    have hindexNonneg : (0 : ℝ) ≤ (index : ℝ) + 1 := by positivity
    have hprefixGe :
        (1 : ℝ) ≤ (adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ)
        (adjacentAnchorPrefixSize (enumerations index true) (anchor index))]
    calc
      (index : ℝ) + 1 = ((index : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((index : ℝ) + 1) *
          ((adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hprefixGe hindexNonneg
      _ ≤ scale index := hgeCutoff index
  have hinvTend : Tendsto (fun index : ℕ ↦ 1 / ((index : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hprefixTend :
      Tendsto (fun index ↦
        (adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ) / scale index)
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinvTend
      (fun index ↦ div_nonneg (Nat.cast_nonneg _) (hscalePos index).le) (fun index ↦ ?_)
    let prefixSize : ℝ :=
      (adjacentAnchorPrefixSize (enumerations index true) (anchor index) : ℝ)
    have hindexPos : (0 : ℝ) < (index : ℝ) + 1 := by positivity
    have hprefixPos : 0 < prefixSize + 1 := by positivity
    calc
      prefixSize / scale index ≤ prefixSize / (((index : ℝ) + 1) * (prefixSize + 1)) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hindexPos hprefixPos)
          (hgeCutoff index)
      _ ≤ (prefixSize + 1) / (((index : ℝ) + 1) * (prefixSize + 1)) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hindexPos hprefixPos).le
      _ = 1 / ((index : ℝ) + 1) := by
        field_simp
  have hfalseTend :
      Tendsto (fun index ↦ annulusProportion (range (enumerations index false))
        lower upper (scale index)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinvTend ?_ ?_
    · intro index
      unfold annulusProportion
      have hdenPos : 0 < scale index * (upper - lower) :=
        mul_pos (hscalePos index) (sub_pos.mpr hwidth)
      exact div_nonneg (Nat.cast_nonneg _) hdenPos.le
    · intro index
      exact (hspec index).2.2.2.2.2.le
  have htrueTend :
      Tendsto (fun index ↦ annulusProportion (range (enumerations index true))
        lower upper (scale index)) atTop (𝓝 1) := by
    have hcardTend := tendsto_annulus_card_div hlower hwidth hscalePos hscaleDiv
    have hdiffEq (index : ℕ) :
        annulusProportion (range (enumerations index true)) lower upper (scale index) =
          ((Finset.Icc (Nat.ceil (scale index * lower))
            (Nat.floor (scale index * upper))).card : ℝ) /
              (scale index * (upper - lower)) -
            annulusProportion (range (enumerations index false)) lower upper (scale index) := by
      have hsum := annulusProportion_false_add_true (hpart index) (upper := upper) hlower
        (hscalePos index)
      linarith
    simp_rw [hdiffEq]
    simpa only [sub_zero] using hcardTend.sub hfalseTend
  exact ⟨enumerations, scale, anchor, hpart, havoid, hscalePos, hscaleDiv,
    fun index ↦ ⟨(hspec index).2.2.2.1, (hspec index).2.2.2.2.1⟩,
    hprefixTend, hfalseTend, htrueTend⟩

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
