module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Measure/Haar/Basic.lean.

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.MeasureTheory.Measure.Haar.Basic

public section

open Filter Set
open scoped Topology

open MeasureTheory MeasureTheory.Measure

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

theorem measure_eq_zero_of_ae_forall_notMem_add {Group : Type*} [AddGroup Group]
    [TopologicalSpace Group] [IsTopologicalAddGroup Group] [LocallyCompactSpace Group]
    [MeasurableSpace Group] [BorelSpace Group] {μ : Measure Group} [μ.IsAddHaarMeasure]
    [μ.InnerRegular] {Index : Type*} {filter : Filter Index} [filter.NeBot]
    {shift : Index → Group} (hshift : Tendsto shift filter (𝓝 0)) {region : Set Group}
    (hregion : MeasurableSet region)
    (havoid : ∀ᵐ point ∂μ, point ∈ region → ∀ index, shift index + point ∉ region) :
    μ region = 0 := by
  by_contra hpos
  let bad := {point | ¬(point ∈ region → ∀ index, shift index + point ∉ region)}
  let good := region \ toMeasurable μ bad
  have hnull : μ bad = 0 := ae_iff.mp havoid
  have hgood : MeasurableSet good := hregion.diff (measurableSet_toMeasurable _ _)
  have hgoodPos : 0 < μ good :=
    pos_iff_ne_zero.mpr ((measure_sdiff_null (s := region)
      ((measure_toMeasurable _).trans hnull)).trans_ne hpos)
  obtain ⟨index, second, hsecond, first, hfirst, hdiff⟩ :=
    (hshift.eventually (sub_mem_nhds_zero_of_addHaar_pos μ good hgood hgoodPos)).exists
  have hfirstGood : first ∈ region → ∀ index, shift index + first ∉ region :=
    not_not.mp fun hbad ↦ hfirst.2 (subset_toMeasurable μ bad hbad)
  apply hfirstGood hfirst.1 index
  rw [← hdiff, sub_add_cancel]
  exact hsecond.1

end Submission.Obl.E197__half_arc_at_two_varying_ranks
