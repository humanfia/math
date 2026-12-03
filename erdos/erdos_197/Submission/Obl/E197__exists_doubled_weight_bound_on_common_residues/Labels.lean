import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Empirical

/-! Continuity sets for rank windows. Adapted from the supplied Erdos197 RankLabel and
Exponential files, with the shared Label in place of RankLabel. -/

namespace Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

open Submission.Lib.RankedDilation
open MeasureTheory Set Filter Function ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section

theorem expMeasure_eq_withDensity (rate : ℝ) :
    expMeasure rate = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun point ↦ ENNReal.ofReal (rate * Real.exp (-(rate * point)))) := by
  change volume.withDensity (exponentialPDF rate) = _
  have hpdf : exponentialPDF rate = (Ici (0 : ℝ)).indicator
      (fun point ↦ ENNReal.ofReal (rate * Real.exp (-(rate * point)))) := by
    funext point
    rw [exponentialPDF_eq]
    by_cases hpoint : 0 ≤ point
    · rw [ite_eq_left hpoint, indicator_of_mem (mem_Ici.mpr hpoint)]
    · rw [ite_eq_right hpoint, indicator_of_notMem (fun hmem ↦ hpoint (mem_Ici.mp hmem)),
        ENNReal.ofReal_zero]
  rw [hpdf, withDensity_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici]

theorem entryWeight_eq_indicator_rankedPoint
    {enumeration : Bool → ℕ → ℕ} (hpartition : IsEnumerationPartition enumeration)
    {scale : ℝ} (hscale : 0 < scale) (phase : ℕ → Phase) (label : Label) (entry : Bool × ℕ) :
    label.weight enumeration scale (enumeration entry.1 entry.2) =
      label.window.indicator (fun _ : Entry ↦ (1 : ℝ))
        (rankedPoint enumeration scale phase entry) := by
  classical
  have hpos := hpartition.pos entry
  have hint : 0 < (enumeration entry.1 entry.2 : ℤ) := by exact_mod_cast hpos
  have hreal : 0 < (enumeration entry.1 entry.2 : ℝ) / scale :=
    div_pos (by exact_mod_cast hpos) hscale
  have hcolour : enumeration entry.1 entry.2 ∈ range (enumeration label.colour) ↔
      entry.1 = label.colour := by
    constructor
    · rintro ⟨position, hposition⟩
      have heq : enumeration entry.1 entry.2 =
          enumeration (label.colour, position).1 (label.colour, position).2 := hposition.symm
      exact congrArg Prod.fst (hpartition.injective heq)
    · intro heq
      exact ⟨entry.2, by simp [heq]⟩
  rw [Label.weight, indicator_apply]
  simp only [Int.toNat_natCast, hint, true_and, hcolour, rankedPoint, Int.cast_natCast,
    Label.window, mem_ofPred_eq, hreal]
  by_cases heq : entry.1 = label.colour
  · have hinv := Function.leftInverse_invFun (hpartition.1 label.colour) entry.2
    simp [hinv, heq]
  · simp [heq]

theorem entryWeight_mem_Icc (label : Label) (enumeration : Bool → ℕ → ℕ)
    (scale : ℝ) (entry : ℤ) : label.weight enumeration scale entry ∈ Icc 0 1 := by
  delta Label.weight
  split <;> simp

theorem isOpen_window (label : Label) :
    IsOpen (label.window : Set Entry) := by
  rw [show (label.window : Set Entry) =
    ((Ioi 0 ∩ Ioo (label.realLower : ℝ) label.realUpper) ×ˢ (univ : Set Phase))
      ×ˢ ({label.colour} : Set Bool) ×ˢ Ioo (label.rankLower : ℝ) label.rankUpper by
    ext entry
    simp only [Label.window, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_Ioi, mem_univ,
      and_true, mem_singleton_iff, and_assoc]]
  exact ((isOpen_Ioi.inter isOpen_Ioo).prod isOpen_univ).prod
    ((isOpen_discrete _).prod isOpen_Ioo)

theorem measurableSet_window (label : Label) : MeasurableSet label.window :=
  (isOpen_window label).measurableSet

theorem map_fst_restrict_le {model : Model}
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (ProbabilityTheory.expMeasure 1).prod model.haar) (label : Label) :
    Measure.map Prod.fst ((model.law : Measure Entry).restrict label.window) ≤
      (ProbabilityTheory.expMeasure 1).prod model.haar := by
  rw [← hbase]
  exact Measure.map_mono (Measure.restrict_le_self) (by fun_prop)

private theorem ae_real_ne {model : Model} [IsProbabilityMeasure model.haar]
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (ProbabilityTheory.expMeasure 1).prod model.haar) (value : ℝ) :
    ∀ᵐ entry ∂(model.law : Measure Entry), entry.1.1 ≠ value := by
  have hnull : ((ProbabilityTheory.expMeasure 1).prod model.haar)
      ({value} ×ˢ (univ : Set Phase)) = 0 := by
    rw [Measure.prod_prod]
    have hsingle : ProbabilityTheory.expMeasure 1 {value} = 0 := by
      rw [expMeasure_eq_withDensity]
      apply withDensity_absolutelyContinuous
      exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (measure_singleton value)
    rw [hsingle, zero_mul]
  rw [← hbase, Measure.map_apply measurable_fst
    ((measurableSet_singleton _).prod MeasurableSet.univ)] at hnull
  simpa only [ae_iff, not_not, preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
    using hnull

private theorem ae_rank_ne_of_colour {model : Model} {colour : Bool} {mass : ℝ}
    (hmarginal : rankMarginal (model.law : Measure Entry) colour =
      volume.restrict (Icc 0 mass)) (value : ℝ) :
    ∀ᵐ entry ∂(model.law : Measure Entry),
      entry.2.1 = colour → entry.2.2 ≠ value := by
  have hnull : rankMarginal (model.law : Measure Entry)
      colour {value} = 0 :=
    hmarginal ▸ (by simp : (volume.restrict (Icc (0 : ℝ) mass)) {value} = 0)
  have hmeas : Measurable (fun entry : Entry ↦ entry.2.2) := by fun_prop
  rw [rankMarginal, Measure.map_apply hmeas (measurableSet_singleton _),
    Measure.restrict_apply (hmeas (measurableSet_singleton _))] at hnull
  rw [ae_iff]
  convert hnull using 2
  ext entry
  simp [and_comm]

theorem measure_frontier_set_eq_zero_of_marginals {model : Model}
    [IsProbabilityMeasure model.haar]
    (hbase : Measure.map Prod.fst (model.law : Measure Entry) =
      (ProbabilityTheory.expMeasure 1).prod model.haar) (label : Label) {mass : ℝ}
    (hmarginal : rankMarginal (model.law : Measure Entry)
      label.colour = volume.restrict (Icc 0 mass)) :
    (model.law : Measure Entry) (frontier label.window) = 0 := by
  let closed : Set Entry := {entry | 0 ≤ entry.1.1 ∧
    entry.1.1 ∈ Icc (label.realLower : ℝ) label.realUpper ∧ entry.2.1 = label.colour ∧
    entry.2.2 ∈ Icc (label.rankLower : ℝ) label.rankUpper}
  have hclosed : IsClosed closed := by
    rw [show closed =
      ((Ici 0 ∩ Icc (label.realLower : ℝ) label.realUpper) ×ˢ (univ : Set Phase))
        ×ˢ ({label.colour} : Set Bool) ×ˢ Icc (label.rankLower : ℝ) label.rankUpper by
      ext entry
      simp only [closed, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_Ici, mem_univ,
        and_true, mem_singleton_iff, and_assoc]]
    exact ((isClosed_Ici.inter isClosed_Icc).prod isClosed_univ).prod
      (isClosed_singleton.prod isClosed_Icc)
  have hclosure : closure (label.window : Set Entry) ⊆ closed :=
    closure_minimal (fun _ hentry ↦
      ⟨hentry.1.le, Ioo_subset_Icc_self hentry.2.1, hentry.2.2.1,
        Ioo_subset_Icc_self hentry.2.2.2⟩)
      hclosed
  have hae : ∀ᵐ entry ∂(model.law : Measure Entry),
      entry ∉ frontier label.window := by
    filter_upwards [ae_real_ne hbase 0, ae_real_ne hbase label.realLower,
      ae_real_ne hbase label.realUpper, ae_rank_ne_of_colour hmarginal label.rankLower,
      ae_rank_ne_of_colour hmarginal label.rankUpper]
      with entry hzero hlower hupper hrlo hrhi
    intro hfrontier
    obtain ⟨hpos, hreal, hcolour, hrank⟩ := hclosure (frontier_subset_closure hfrontier)
    have hmem : entry ∈ label.window := ⟨lt_of_le_of_ne hpos hzero.symm,
      ⟨lt_of_le_of_ne hreal.1 hlower.symm, lt_of_le_of_ne hreal.2 hupper⟩, hcolour,
      ⟨lt_of_le_of_ne hrank.1 (hrlo hcolour).symm, lt_of_le_of_ne hrank.2 (hrhi hcolour)⟩⟩
    apply hfrontier.2
    rwa [(isOpen_window label).interior_eq]
  rw [ae_iff] at hae
  convert hae using 2
  ext entry
  simp

end
end Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues
