import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Metrizable.Basic
import Submission.Lib.OrdinaryResidueCells
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/MeasureTheory/Measure/Haar/Unique.lean`. -/

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open Submission.Lib.OrdinaryResidueCells

open _root_.Filter
open Filter Set

namespace MeasureTheory.Measure

open _root_.MeasureTheory _root_.MeasureTheory.Measure

theorem measurePreserving_sub_left_of_ae_mem {Phase : Type*} [AddCommGroup Phase]
    [TopologicalSpace Phase] [IsTopologicalAddGroup Phase] [CompactSpace Phase]
    [TopologicalSpace.PseudoMetrizableSpace Phase] [MeasurableSpace Phase] [BorelSpace Phase]
    (group : AddSubgroup Phase) (hclosed : IsClosed (group : Set Phase))
    (haar : Measure Phase) [IsProbabilityMeasure haar] (hsupport : ∀ᵐ phase ∂haar, phase ∈ group)
    (hadd : ∀ phase ∈ group, Measure.map (fun value ↦ phase + value) haar = haar)
    (phase : Phase) (hphase : phase ∈ group) :
    MeasurePreserving (fun value ↦ phase - value) haar haar := by
  let groupMeasure : Measure group := Measure.comap ((↑) : group → Phase) haar
  have hpres : MeasurePreserving ((↑) : group → Phase) groupMeasure haar :=
    measurePreserving_subtype_coe_comap_of_ae_mem hclosed.measurableSet hsupport
  have hmap := hpres.map_eq
  let : CompactSpace group := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : groupMeasure.IsAddHaarMeasure :=
    isAddHaarMeasure_comap_subgroupCoe group hclosed haar hsupport hadd
  let shift : group := ⟨phase, hphase⟩
  have hshift := Measure.measurePreserving_sub_left groupMeasure shift
  refine ⟨measurable_const_sub phase, ?_⟩
  calc
    Measure.map (fun value ↦ phase - value) haar =
        Measure.map (fun value : group ↦ ((shift - value : group) : Phase)) groupMeasure := by
      rw [← hmap, Measure.map_map (measurable_const_sub phase) hpres.measurable]
      rfl
    _ = haar := (hpres.comp hshift).map_eq

end MeasureTheory.Measure

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
