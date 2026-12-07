import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicAnchors
import Submission.Obl.attachment_periodic_access_height.CharacteristicExterior
import Submission.Obl.attachment_periodic_access_height.SeparatorTopology

-- v4.36 port: noncomputable section
noncomputable section


/-! A regular open candidate wake and its proved boundary restrictions. -/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

def characteristicWake : Set ℂ := interior (closure characteristicSide)

lemma isOpen_characteristicWake : IsOpen characteristicWake := isOpen_interior

lemma marked_mem_characteristicWake : cW ∈ characteristicWake :=
  interior_mono subset_closure marked_mem_interior_characteristicSide

lemma zero_not_mem_closure_characteristicWake : (0 : ℂ) ∉ closure characteristicWake := by
  intro h
  exact zero_not_mem_closure_characteristicSide
    (isClosed_closure.closure_interior_subset h)

lemma characteristicWake_regular : interior (closure characteristicWake) = characteristicWake :=
  interior_closure_idem

lemma frontier_characteristicWake_subset : frontier characteristicWake ⊆ frontier characteristicSide :=
  frontier_interior_subset.trans frontier_closure_subset

lemma frontier_characteristicWake_exposed {c : ℂ} (hc : c ∈ frontier characteristicWake) :
    c ∈ closure (closure characteristicWake)ᶜ := by
  rw [closure_compl, characteristicWake_regular]
  exact hc.2 ∘ (isOpen_characteristicWake.interior_eq.symm ▸ id)

theorem frontier_characteristicWake_neutral {c : ℂ}
    (hc : c ∈ frontier characteristicWake ∩ Mandelbar) :
    ∃ p : ℂ, (Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∨
      Tendsto (ray (bchart c) 404) atBot (𝓝 p)) ∧
      (Tantibar c)^[10] p = p ∧ ‖deriv ((Tantibar c)^[10]) p‖ = 1 :=
  frontier_characteristicSide_neutral ⟨frontier_characteristicWake_subset hc.1, hc.2⟩

theorem frontier_characteristicWake_exterior {c : ℂ} (hc : c ∉ Mandelbar)
    (hf : c ∈ frontier characteristicWake) :
    ppar c = rpt (2 * green c 0) ((371 : ℝ) / 1023) ∨
      ppar c = rpt (2 * green c 0) ((404 : ℝ) / 1023) :=
  frontier_characteristicSide_exterior hc (frontier_characteristicWake_subset hf)

lemma component_compl_frontier_subset_interior {X : Type*} [TopologicalSpace X]
    {S : Set X} {x : X} (hx : x ∈ interior S) :
    connectedComponentIn (frontier S)ᶜ x ⊆ interior S := by
  have hxC : x ∈ (frontier S)ᶜ := fun h => h.2 hx
  apply IsPreconnected.subset_left_of_subset_union (u := interior S) (v := interior Sᶜ)
    isOpen_interior isOpen_interior
    (Set.disjoint_left.mpr fun _ ha hb => interior_subset hb (interior_subset ha))
    ?_ ⟨x, mem_connectedComponentIn hxC, hx⟩ isPreconnected_connectedComponentIn
  rw [← compl_frontier_eq_union_interior]
  exact connectedComponentIn_subset _ _

theorem characteristic_frontier_separates :
    (0 : ℂ) ∉ connectedComponentIn (frontier characteristicSide)ᶜ cW := by
  intro h
  exact zero_not_mem_closure_characteristicSide (subset_closure
    (interior_subset (component_compl_frontier_subset_interior
      marked_mem_interior_characteristicSide h)))

end Submission.Obl.attachment_periodic_access_height
