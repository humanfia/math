import Submission.Obl.DeploymentSmallComplete.FiniteChoice
import Submission.Lib.GraphingTools.Enumeration
import Submission.Lib.DeploymentCore.ClassMass

namespace Submission.Obl.DeploymentSmallComplete

open Set MeasureTheory
open scoped ENNReal BigOperators Classical
open Submission.Lib.GraphingTools
open Submission.Obl.FixedPriceModels

variable {Z C : Type*} [MeasurableSpace Z] {μ : Measure Z}

/-- The finite partition atoms met by a class. -/
def classAtoms (U : Setoid Z) (c : Z → C) (z : Z) : Set C :=
  c '' {w | U.r z w}

omit [MeasurableSpace Z] in
lemma classAtoms_eq (U : Setoid Z) (c : Z → C) {z w : Z} (h : U.r z w) :
    classAtoms U c z = classAtoms U c w := by
  apply congrArg (fun s : Set Z => c '' s)
  ext v
  exact ⟨fun hv => U.trans (U.symm h) hv, fun hv => U.trans h hv⟩

lemma measurable_classAtoms [MeasurableSpace C] [MeasurableEq C]
    (U : Setoid Z) (A : FixedPrice.Graphing μ)
    (hA : ∀ z w, U.r z w ↔ FixedPrice.Graphing.Step A z w)
    {c : Z → C} (hc : Measurable c) : Measurable (classAtoms U c) := by
  apply measurable_set_iff.mpr
  intro a
  have hm : Measurable (fun z => ∃ i, z ∈ (A i).dom ∧ c ((A i).toFun z) = a) :=
    Measurable.exists fun i => (A i).measurableSet_dom.mem.and
      ((hc.comp (Partial.measurable (A i))).eq measurable_const)
  convert hm using 1
  funext z
  apply propext
  constructor
  · rintro ⟨w, hw, hcw⟩
    obtain ⟨i, hi, rfl⟩ := (hA z w).mp hw
    exact ⟨i, hi, hcw⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨(A i).toFun z, (hA _ _).mpr ⟨i, hi, rfl⟩, he⟩

/-- Retain every point in the first atom met by its class. -/
def firstAtomSet [LinearOrder C] (U : Setoid Z) (c : Z → C) (σ : Equiv.Perm C) : Set Z :=
  {z | ∀ a ∈ classAtoms U c z, σ (c z) ≤ σ a}

lemma measurableSet_firstAtomSet [Fintype C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] [LinearOrder C]
    (U : Setoid Z) (A : FixedPrice.Graphing μ)
    (hA : ∀ z w, U.r z w ↔ FixedPrice.Graphing.Step A z w)
    {c : Z → C} (hc : Measurable c) (σ : Equiv.Perm C) :
    MeasurableSet (firstAtomSet U c σ) := by
  have hmem : ∀ a : C, Measurable (fun z => a ∈ classAtoms U c z) := by
    intro a
    have hm : Measurable (fun z => ∃ i, z ∈ (A i).dom ∧ c ((A i).toFun z) = a) :=
      Measurable.exists fun i => (A i).measurableSet_dom.mem.and
        ((hc.comp (Partial.measurable (A i))).eq measurable_const)
    convert hm using 1
    funext z
    apply propext
    constructor
    · rintro ⟨w, hw, hcw⟩
      obtain ⟨i, hi, rfl⟩ := (hA z w).mp hw
      exact ⟨i, hi, hcw⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨(A i).toFun z, (hA _ _).mpr ⟨i, hi, rfl⟩, he⟩
  exact (Measurable.forall fun a => (hmem a).imp
    ((Measurable.of_discrete : Measurable (fun b : C => σ b ≤ σ a)).comp hc)).setOf

lemma firstAtomSet_complete [Fintype C] [LinearOrder C]
    (U : Setoid Z) (c : Z → C) (σ : Equiv.Perm C) :
    ∀ z, ∃ w ∈ firstAtomSet U c σ, U.r z w := by
  classical
  intro z
  let s := (classAtoms U c z).toFinite.toFinset
  have hcz : c z ∈ s := by
    simpa only [s, Set.Finite.mem_toFinset] using (show c z ∈ classAtoms U c z from ⟨z, U.refl z, rfl⟩)
  obtain ⟨a, ha, hfirst⟩ := existsUnique_first s ⟨c z, hcz⟩ σ
  have ham : a ∈ classAtoms U c z := by simpa only [s, Set.Finite.mem_toFinset] using ha.1
  obtain ⟨w, hw, hcw⟩ := ham
  refine ⟨w, ?_, hw⟩
  intro b hb
  rw [← classAtoms_eq U c hw] at hb
  rw [hcw]
  exact ha.2 b (by simpa only [s, Set.Finite.mem_toFinset] using hb)

omit [MeasurableSpace Z] in
lemma probability_mem_firstAtomSet [Fintype C] [LinearOrder C]
    (U : Setoid Z) (c : Z → C) (z : Z) :
    ENNReal.ofReal (probability (fun σ : Equiv.Perm C => z ∈ firstAtomSet U c σ)) =
      (ENat.toENNReal (classAtoms U c z).encard)⁻¹ := by
  classical
  let s := (classAtoms U c z).toFinite.toFinset
  have hcz : c z ∈ s := by
    simpa only [s, Set.Finite.mem_toFinset] using (show c z ∈ classAtoms U c z from ⟨z, U.refl z, rfl⟩)
  have hp : probability (fun σ : Equiv.Perm C => z ∈ firstAtomSet U c σ) = (s.card : ℝ)⁻¹ := by
    rw [← probability_first s hcz]
    apply probability_congr
    intro σ
    simp only [firstAtomSet, mem_ofPred_eq, IsFirst, s, Set.Finite.mem_toFinset]
  rw [hp, ENNReal.ofReal_inv_of_pos (by exact_mod_cast (Finset.card_pos.mpr ⟨_, hcz⟩))]
  congr 1
  simp [s, ← Set.Finite.cast_ncard_eq (Set.toFinite (classAtoms U c z)),
    Set.ncard_eq_toFinset_card']

/-- Convert a finite probability into the corresponding average of nonnegative indicators. -/
lemma ofReal_probability {Ω : Type*} [Fintype Ω] [Nonempty Ω] (p : Ω → Prop) :
    ENNReal.ofReal (probability p) =
      (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ ω, if p ω then (1 : ℝ≥0∞) else 0 := by
  classical
  rw [probability, Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos),
    ENNReal.ofReal_sum_of_nonneg (by intro ω _; split_ifs <;> norm_num)]
  simp only [ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> simp

lemma exists_le_average {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ≥0∞) :
    ∃ ω, f ω ≤ (Fintype.card Ω : ℝ≥0∞)⁻¹ * ∑ ω, f ω := by
  classical
  obtain ⟨ω, _, hω⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  refine ⟨ω, ?_⟩
  have hn : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    f ω = (Fintype.card Ω : ℝ≥0∞)⁻¹ * ((Fintype.card Ω : ℝ≥0∞) * f ω) :=
      (ENNReal.inv_mul_cancel_left hn (by simp)).symm
    _ ≤ _ := by
      gcongr
      simpa [← nsmul_eq_mul] using Finset.card_nsmul_le_sum Finset.univ f (f ω) (fun v hv => hω v hv)

lemma exists_firstAtomSet_measure_le [Fintype C] [MeasurableSpace C]
    [DiscreteMeasurableSpace C] [LinearOrder C]
    (U : Setoid Z) (A : FixedPrice.Graphing μ)
    (hA : ∀ z w, U.r z w ↔ FixedPrice.Graphing.Step A z w)
    {c : Z → C} (hc : Measurable c) :
    ∃ M : Set Z, MeasurableSet M ∧ (∀ z, ∃ w ∈ M, U.r z w) ∧
      μ M ≤ ∫⁻ z, (ENat.toENNReal (classAtoms U c z).encard)⁻¹ ∂μ := by
  classical
  have hmeas (σ : Equiv.Perm C) := measurableSet_firstAtomSet U A hA hc σ
  have havg : (Fintype.card (Equiv.Perm C) : ℝ≥0∞)⁻¹ * ∑ σ, μ (firstAtomSet U c σ) =
      ∫⁻ z, (ENat.toENNReal (classAtoms U c z).encard)⁻¹ ∂μ := by
    simp_rw [← probability_mem_firstAtomSet U c, ofReal_probability]
    rw [lintegral_const_mul]
    · congr 1
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro σ _
        simpa only [Set.indicator, Pi.one_apply] using (lintegral_indicator_one (μ := μ) (hmeas σ)).symm
      · intro σ _
        exact Measurable.ite (hmeas σ) measurable_const measurable_const
    · exact Finset.measurable_sum _ fun σ _ =>
        Measurable.ite (hmeas σ) measurable_const measurable_const
  obtain ⟨σ, hσ⟩ := exists_le_average (fun σ : Equiv.Perm C => μ (firstAtomSet U c σ))
  exact ⟨firstAtomSet U c σ, hmeas σ, firstAtomSet_complete U c σ, havg ▸ hσ⟩

end Submission.Obl.DeploymentSmallComplete
