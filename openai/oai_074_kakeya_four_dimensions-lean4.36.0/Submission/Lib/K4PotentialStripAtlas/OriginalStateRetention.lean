/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/OriginalStateRetention.lean.
   Original-law source/state export; earlier provenance retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
/- Adapted from this LOT tree, obligation o204, session x0749, commit
   825511a7, file Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/FineRetention.lean.
   That file was adapted from LOT obligation o116, branch x0389, commit e3859a9b,
   Submission/Obl/k4_isotropic_residual_candidates/FineRetention.lean. -/
import Mathlib

namespace Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def originalStateFailures {Ω Z : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (q : Ω → Z) (U : Set Ω) (α : ENNReal) : Set Z :=
  {e | μ (q ⁻¹' {e}) = 0 ∨ ¬ α * μ (q ⁻¹' {e}) ≤ (μ.restrict U) (q ⁻¹' {e})}

/-- Countably many state-retention cuts have one original reference loss;
there is no state-cardinality factor. -/
theorem original_state_failures_mass_le {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (μ : Measure Ω) (q : Ω → Z) (hq : Measurable q) (U : Set Ω) (α : ENNReal) :
    μ (U ∩ q ⁻¹' originalStateFailures μ q U α) ≤ α * μ univ := by
  classical
  let Bad := originalStateFailures μ q U α
  have hBad : MeasurableSet (q ⁻¹' Bad) := hq ((Set.to_countable Bad).measurableSet)
  have hsum (ξ : Measure Ω) : (∑' e : Bad, ξ (q ⁻¹' {(e : Z)})) = ξ (q ⁻¹' Bad) :=
    tsum_measure_preimage_singleton (Set.to_countable Bad)
      (fun e _ => (measurableSet_singleton e).preimage hq)
  calc
    _ = (μ.restrict U) (q ⁻¹' Bad) := by
      rw [Measure.restrict_apply hBad, inter_comm]
    _ = ∑' e : Bad, (μ.restrict U) (q ⁻¹' {(e : Z)}) := (hsum _).symm
    _ ≤ ∑' e : Bad, α * μ (q ⁻¹' {(e : Z)}) := by
      apply ENNReal.tsum_le_tsum
      intro e
      rcases e.property with hz | hlight
      · have hm : (μ.restrict U) (q ⁻¹' {(e : Z)}) ≤ μ (q ⁻¹' {(e : Z)}) := by
          rw [Measure.restrict_apply ((measurableSet_singleton _).preimage hq)]
          exact measure_mono inter_subset_left
        simpa only [hz, mul_zero] using hm
      · exact (lt_of_not_ge hlight).le
    _ = α * μ (q ⁻¹' Bad) := by rw [ENNReal.tsum_mul_left, hsum]
    _ ≤ _ := mul_le_mul' le_rfl (measure_mono (subset_univ _))

theorem original_state_retained_floor {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Ω) (q : Ω → Z) (hq : Measurable q) (U : Set Ω)
    (α : ENNReal) (e : Z) (he : e ∉ originalStateFailures μ q U α) :
    μ (q ⁻¹' {e}) ≠ 0 ∧ α * μ (q ⁻¹' {e}) ≤ μ (U ∩ q ⁻¹' {e}) := by
  refine ⟨(not_or.mp he).1, ?_⟩
  have hh := not_not.mp (not_or.mp he).2
  rwa [Measure.restrict_apply ((measurableSet_singleton e).preimage hq), inter_comm] at hh

def originalRetainedStateSource {Ω Z : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F U : Set Ω) (q : Ω → Z) (α : ENNReal) : Set Ω :=
  U \ q ⁻¹' originalStateFailures (μ.restrict F) q U α

/-- The state denominator is the parent's original incidence mass in that
same cell. All points of each retained source cell keep the entire original
cell floor, with one loss charged to the full original parent. -/
theorem original_state_source_retention {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (μ : Measure Ω) (F U : Set Ω) (hF : MeasurableSet F) (hU : MeasurableSet U)
    (hUF : U ⊆ F) (q : Ω → Z) (hq : Measurable q) (α : ENNReal) :
    let V := originalRetainedStateSource μ F U q α
    MeasurableSet V ∧ V ⊆ U ∧ μ U ≤ μ V + α * μ F ∧
      ∀ x ∈ V, μ (F ∩ q ⁻¹' {q x}) ≠ 0 ∧
        α * μ (F ∩ q ⁻¹' {q x}) ≤ μ (V ∩ q ⁻¹' {q x}) := by
  classical
  dsimp only
  let Bad := originalStateFailures (μ.restrict F) q U α
  let V := originalRetainedStateSource μ F U q α
  have hBad : MeasurableSet (q ⁻¹' Bad) := hq ((Set.to_countable Bad).measurableSet)
  have hV : MeasurableSet V := hU.diff hBad
  have hloss := original_state_failures_mass_le (μ.restrict F) q hq U α
  have he : (U ∩ q ⁻¹' Bad) ∩ F = U ∩ q ⁻¹' Bad :=
    inter_eq_left.mpr (fun _ h => hUF h.1)
  rw [Measure.restrict_apply (hU.inter hBad), he, Measure.restrict_apply_univ] at hloss
  refine ⟨hV, sdiff_subset, ?_, ?_⟩
  · apply le_trans ?_ (add_le_add le_rfl hloss)
    apply (measure_mono ?_).trans (measure_union_le _ _)
    intro x hx
    by_cases hb : q x ∈ Bad
    · exact Or.inr ⟨hx, hb⟩
    · exact Or.inl ⟨hx, hb⟩
  · intro x hx
    have hnot : q x ∉ Bad := hx.2
    obtain ⟨hnonzero, hfloor⟩ := original_state_retained_floor (μ.restrict F) q hq U α (q x) hnot
    have hcell : MeasurableSet (q ⁻¹' {q x}) := (measurableSet_singleton _).preimage hq
    have he' : (U ∩ q ⁻¹' {q x}) ∩ F = U ∩ q ⁻¹' {q x} :=
      inter_eq_left.mpr (fun _ h => hUF h.1)
    have hsame : V ∩ q ⁻¹' {q x} = U ∩ q ⁻¹' {q x} := by
      ext y
      constructor
      · intro hy
        exact ⟨hy.1.1, hy.2⟩
      · intro hy
        have hyq : q y = q x := hy.2
        exact ⟨⟨hy.1, by simpa only [mem_preimage, hyq] using hnot⟩, hy.2⟩
    rw [Measure.restrict_apply hcell, inter_comm] at hnonzero
    rw [Measure.restrict_apply hcell, inter_comm (q ⁻¹' {q x}) F,
      Measure.restrict_apply (hU.inter hcell), he', ← hsame] at hfloor
    exact ⟨hnonzero, hfloor⟩

end

end Submission.Lib.K4PotentialStripAtlas
