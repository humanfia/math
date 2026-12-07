import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.CircleSeparation

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_boundary_conjugacy_germs

/-- Filling all other complementary components preserves connectedness of a closed continuum. -/
lemma preconnected_complement_component {T : Set ℂ} (hT : IsClosed T)
    (hTc : IsConnected T) (a : ℂ) : IsPreconnected (connectedComponentIn Tᶜ a)ᶜ := by
  obtain ⟨v, hv⟩ := hTc.nonempty
  have hTD : T ⊆ (connectedComponentIn Tᶜ a)ᶜ := by
    intro x hx hxD
    exact connectedComponentIn_subset _ _ hxD hx
  apply isPreconnected_of_forall v
  intro w hw
  by_cases hwT : w ∈ T
  · exact ⟨T, hTD, hv, hwT, hTc.isPreconnected⟩
  let C := connectedComponentIn Tᶜ w
  have hwC : w ∈ C := mem_connectedComponentIn hwT
  have hCU : C ≠ univ := by
    intro heq
    have hvC : v ∈ C := heq.symm ▸ mem_univ v
    exact connectedComponentIn_subset _ _ hvC hv
  obtain ⟨b, hb⟩ := nonempty_frontier_iff.mpr ⟨⟨w, hwC⟩, hCU⟩
  have hbT : b ∈ T := by
    simpa only [compl_compl] using frontier_component_subset hT.isOpen_compl w hb
  have hclsub : closure C ⊆ (connectedComponentIn Tᶜ a)ᶜ := by
    intro x hx hxD
    have hxC : x ∈ C := closure_component_inter_subset hT.isOpen_compl w
      ⟨hx, connectedComponentIn_subset _ _ hxD⟩
    have heq : C = connectedComponentIn Tᶜ a :=
      (connectedComponentIn_eq hxC).trans (connectedComponentIn_eq hxD).symm
    exact hw (heq ▸ hwC)
  refine ⟨T ∪ closure C, union_subset hTD hclsub, Or.inl hv,
    Or.inr (subset_closure hwC), ?_⟩
  exact hTc.isPreconnected.union' ⟨b, hbT, hb.1⟩
    isPreconnected_connectedComponentIn.closure

end Submission.Obl.repelling_equator_orbit_meets_basin
