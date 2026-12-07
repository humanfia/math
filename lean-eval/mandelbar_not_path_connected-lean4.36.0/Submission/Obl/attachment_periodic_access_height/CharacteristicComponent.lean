import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.AttractingPostcritical
import Submission.Obl.attachment_periodic_access_height.CharacteristicWake
import Submission.Obl.attachment_periodic_access_height.MarkedComponent
import Submission.Obl.attachment_periodic_access_height.AttractingOpen

/-! The marked attracting component lies entirely in the regularized
characteristic wake. -/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

theorem disjoint_attractingFive_frontier_characteristicSide :
    Disjoint AttractingFive (frontier characteristicSide) := by
  apply Set.disjoint_left.mpr
  intro c hc hf
  have hcM := attractingFive_subset_mandelbar hc
  obtain ⟨p₀, hp₀, _, hatt⟩ := hc
  obtain ⟨p, hl, hp, hneutral⟩ := frontier_characteristicSide_neutral ⟨hf, hcM⟩
  have hrep : 1 < ‖deriv ((Tantibar c)^[10]) p‖ := by
    rcases hl with hl | hl
    · exact periodic_ray_repelling_of_attracting_five hcM hp₀ hatt hl hp
    · exact periodic_ray_repelling_of_attracting_five hcM hp₀ hatt hl hp
  rw [hneutral] at hrep
  exact lt_irrefl _ hrep

theorem component_subset_interior_characteristicSide {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) : H ⊆ interior characteristicSide := by
  have hmarked : cW ∈ H := by rw [hH]; exact mem_connectedComponentIn marked_mem_attractingFive
  have hconnected : IsPreconnected H := by rw [hH]; exact isPreconnected_connectedComponentIn
  have hHside : H ⊆ (frontier characteristicSide)ᶜ := by
    intro c hc hf
    have hcA : c ∈ AttractingFive := by
      rw [hH] at hc
      exact connectedComponentIn_subset _ _ hc
    exact Set.disjoint_left.mp disjoint_attractingFive_frontier_characteristicSide hcA hf
  have hcomponent := hconnected.subset_connectedComponentIn hmarked hHside
  exact hcomponent.trans
    (component_compl_frontier_subset_interior marked_mem_interior_characteristicSide)

theorem component_subset_characteristicWake {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) : H ⊆ characteristicWake :=
  (component_subset_interior_characteristicSide hH).trans (interior_mono subset_closure)

theorem characteristicWake_basic_properties {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) :
    IsOpen characteristicWake ∧ cW ∈ characteristicWake ∧
      (0 : ℂ) ∉ closure characteristicWake ∧ H ⊆ characteristicWake :=
  ⟨isOpen_characteristicWake, marked_mem_characteristicWake,
    zero_not_mem_closure_characteristicWake, component_subset_characteristicWake hH⟩

theorem characteristicWake_frontier_separator {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) :
    IsClosed (frontier characteristicWake) ∧ Disjoint H (frontier characteristicWake) ∧
      (0 : ℂ) ∉ frontier characteristicWake ∧
      (0 : ℂ) ∉ connectedComponentIn (frontier characteristicWake)ᶜ cW := by
  have hHB := component_subset_characteristicWake hH
  refine ⟨isClosed_frontier, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro c hc hf
    exact hf.2 (isOpen_characteristicWake.interior_eq.symm ▸ hHB hc)
  · exact fun h => zero_not_mem_closure_characteristicWake h.1
  · intro h
    have hx : cW ∈ interior characteristicWake :=
      isOpen_characteristicWake.interior_eq.symm ▸ marked_mem_characteristicWake
    exact zero_not_mem_closure_characteristicWake
      (subset_closure (interior_subset (component_compl_frontier_subset_interior hx h)))

end Submission.Obl.attachment_periodic_access_height
