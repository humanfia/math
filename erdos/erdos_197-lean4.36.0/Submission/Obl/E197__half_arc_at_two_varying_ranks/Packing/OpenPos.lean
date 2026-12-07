module

-- Adapted from the supplied Submission/Erdos197/Analysis/MeasureTheory/Measure/OpenPos.lean.

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic

public section

open Set

open MeasureTheory MeasureTheory.Measure

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

theorem exists_ae_restrict_eq_const_of_locally_ae_restrict_eq_const
    {Space Value : Type*} [TopologicalSpace Space] [SecondCountableTopology Space]
    [MeasurableSpace Space] {μ : Measure Space} [μ.IsOpenPosMeasure] {region : Set Space}
    (hregion : IsPreconnected region) (hnonempty : region.Nonempty)
    {function : Space → Value}
    (hlocal : ∀ center ∈ region, ∃ neighborhood : Set Space, IsOpen neighborhood ∧
      center ∈ neighborhood ∧ neighborhood ⊆ region ∧
      ∃ value : Value, ∀ᵐ point ∂μ.restrict neighborhood, function point = value) :
    ∃ value : Value, ∀ᵐ point ∂μ.restrict region, function point = value := by
  choose neighborhood hopen hmem hsub value hvalue using fun center : region ↦
    hlocal center center.2
  have hlocally : IsLocallyConstant value := by
    refine (IsLocallyConstant.iff_exists_open _).mpr fun center ↦
      ⟨Subtype.val ⁻¹' neighborhood center, (hopen center).preimage continuous_subtype_val,
        hmem center, ?_⟩
    intro other hother
    let overlap := neighborhood other ∩ neighborhood center
    have hoverlap : 0 < μ overlap :=
      ((hopen other).inter (hopen center)).measure_pos μ ⟨other, hmem other, hother⟩
    have : (ae (μ.restrict overlap)).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hoverlap.ne')
    have hfirst : ∀ᵐ point ∂μ.restrict overlap, function point = value other :=
      ae_mono (Measure.restrict_mono_set _ inter_subset_left) (hvalue other)
    have hsecond : ∀ᵐ point ∂μ.restrict overlap, function point = value center :=
      ae_mono (Measure.restrict_mono_set _ inter_subset_right) (hvalue center)
    obtain ⟨point, hfirstPoint, hsecondPoint⟩ := (hfirst.and hsecond).exists
    exact hfirstPoint.symm.trans hsecondPoint
  have : PreconnectedSpace region := Subtype.preconnectedSpace hregion
  obtain ⟨center, hcenter⟩ := hnonempty
  let common := value ⟨center, hcenter⟩
  refine ⟨common, ?_⟩
  have hcover : ⋃ center, neighborhood center = region := by
    refine Subset.antisymm (iUnion_subset hsub) fun point hpoint ↦ ?_
    exact mem_iUnion.mpr ⟨⟨point, hpoint⟩, hmem ⟨point, hpoint⟩⟩
  obtain ⟨indices, hcount, hindices⟩ :=
    TopologicalSpace.isOpen_iUnion_countable neighborhood hopen
  have := hcount.to_subtype
  have hcounted : ∀ᵐ point ∂μ.restrict (⋃ index : indices, neighborhood index),
      function point = common := (ae_restrict_iUnion_iff _ _).mpr fun index ↦
    (hvalue index).mono fun _ hpoint ↦ hpoint.trans (hlocally.apply_eq_of_preconnectedSpace _ _)
  have heq : (⋃ index : indices, neighborhood index) = region := calc
    _ = ⋃ index ∈ indices, neighborhood index := by ext point; simp
    _ = _ := hindices.trans hcover
  exact heq ▸ hcounted

end Submission.Obl.E197__half_arc_at_two_varying_ranks
