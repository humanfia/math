import Submission.Lib.PhaseFactorKernel

namespace Submission.Obl.E197__balanced_arcs_of_stable_factor

open Submission.Lib.RankedDilation Submission.Lib.PhaseFlows Submission.Lib.PhaseFibreGeometry
open Submission.Lib.PhaseFactorKernel
open Set Function

abbrev Freq := ℕ →₀ ℤ
abbrev Angle := AddCircle (1 : ℝ)

/-- An invisible character has a real flow in its kernel which projects densely
onto the whole retained ordinary fibre group. -/
theorem character_or_flow {d m : Model} {e : Bool → ℕ → ℕ} (hd : d.Full e) (hm : m.Full e)
    {i : ℕ → ℕ} (hf : IsFactor d m i) (γ : Freq) :
    (∃ η : Freq, ∀ p ∈ d.group, characterValue γ p = characterValue η (project i p)) ∨
    ∃ u : ℝ →+ Phase, Continuous u ∧ (∀ t, u t ∈ ordinaryKernel d) ∧
      (∀ t, characterValue γ (u t) = 0) ∧
      (ordinaryKernel m : Set Phase) ⊆ closure (range (project i ∘ u)) := by
  by_cases h : ∀ p ∈ factorKernel d i, characterValue γ p = 0
  · exact Or.inl (character_descends hd.1 hm.1 hf h)
  push Not at h
  let G := ordinaryKernel d ⊓ (evalChar γ).ker
  have hG : IsClosed (G : Set Phase) := (isClosed_ordinaryKernel hd.1).inter
    (isClosed_singleton.preimage (continuous_evalChar γ))
  obtain ⟨u,hu,hdense⟩ := exists_dense_component_flow G hG
  have hgroup (t : ℝ) : u t ∈ G := connectedComponentIn_subset _ _
    (hdense ▸ subset_closure (mem_range_self t))
  refine Or.inr ⟨u,hu,fun t ↦ (hgroup t).1,fun t ↦ (hgroup t).2,?_⟩
  intro p hp
  have hp' := hp.1
  change p ∈ (m.group : Set Phase) at hp'
  rw [← hf.1] at hp'
  obtain ⟨z,hz,rfl⟩ := hp'
  have hz' : z ∈ ordinaryKernel d := ⟨hz,(funext (hf.2.2 z hz)).trans hp.2⟩
  obtain ⟨b,hb,hzb⟩ := factorKernel_transitive hd.1 hm hf γ h hz'
  have hπ : Continuous (coordinateMap i) := continuous_pi fun j ↦ continuous_apply (i j)
  have hzb' : z-b ∈ closure (range u) := hdense.symm ▸ hzb
  have hc := mem_closure_image hπ.continuousAt hzb'
  rw [← range_comp, map_sub, show coordinateMap i b = 0 from hb.2, sub_zero] at hc
  exact hc

end Submission.Obl.E197__balanced_arcs_of_stable_factor
