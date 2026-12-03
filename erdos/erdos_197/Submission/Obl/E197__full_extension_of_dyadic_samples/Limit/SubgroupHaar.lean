module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Measure/Haar/Basic.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Set
open scoped Topology

namespace MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem exists_add_left_invariant_probability_of_isClosed {Group : Type*} [AddGroup Group]
    [TopologicalSpace Group] [IsTopologicalAddGroup Group] [CompactSpace Group]
    [MeasurableSpace Group] [BorelSpace Group] (group : AddSubgroup Group)
    (hclosed : IsClosed (group : Set Group)) :
    ∃ haar : Measure Group, haar univ = 1 ∧ (∀ᵐ phase ∂haar, phase ∈ group) ∧
      (∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar) := by
  let : CompactSpace group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let measure : Measure group := Measure.addHaarMeasure ⊤
  let coe : group → Group := Subtype.val
  have hcoe : Measurable coe := continuous_subtype_val.measurable
  refine ⟨Measure.map coe measure, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hcoe MeasurableSet.univ, preimage_univ]
    exact Measure.addHaarMeasure_self (K₀ := ⊤)
  · exact (ae_map_iff hcoe.aemeasurable hclosed.measurableSet).mpr
      (Eventually.of_forall Subtype.property)
  · intro phase hphase
    let point : group := ⟨phase, hphase⟩
    have htranslate : Measurable (fun value : Group ↦ phase + value) := by fun_prop
    rw [Measure.map_map htranslate hcoe]
    change Measure.map (coe ∘ (point + ·)) measure = _
    rw [← Measure.map_map hcoe (by fun_prop), map_add_left_eq_self]

end MeasureTheory.Measure

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
