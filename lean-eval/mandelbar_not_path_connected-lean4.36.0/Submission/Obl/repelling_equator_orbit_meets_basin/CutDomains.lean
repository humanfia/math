import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.PlaneDomains
import Submission.Obl.repelling_equator_orbit_meets_basin.ComplementComponents

open Complex Set Filter Topology Function Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

open parabolic_boundary_conjugacy_germs

/-- A connected cut from the critical set to infinity yields a simply connected
inverse domain around any connected Julia subset avoiding the attachment points. -/
lemma inverse_domain_of_closed_cut {T P J S C : Set ℂ}
    (hT : IsClosed T) (hTc : IsConnected T) (hTb : Bornology.IsBounded Tᶜ)
    (hPT : P ⊆ T) (hTJ : T ∩ J ⊆ S)
    (hC : IsConnected C) (hCJ : C ⊆ J) (hCS : Disjoint C S) :
    ∃ D : Set ℂ, IsOpen D ∧ IsSimplyConnected D ∧ Bornology.IsBounded D ∧
      Disjoint D P ∧ C ⊆ D ∧ frontier D ∩ J ⊆ S := by
  obtain ⟨a, ha⟩ := hC.nonempty
  have hCT : C ⊆ Tᶜ := by
    intro w hw hwT
    exact disjoint_left.mp hCS hw (hTJ ⟨hwT, hCJ hw⟩)
  let D := connectedComponentIn Tᶜ a
  have hCD : C ⊆ D := hC.isPreconnected.subset_connectedComponentIn ha hCT
  have hDopen : IsOpen D := hT.isOpen_compl.connectedComponentIn
  have hDconn : IsConnected D := ⟨⟨a, hCD ha⟩, isPreconnected_connectedComponentIn⟩
  have hDsub : D ⊆ Tᶜ := connectedComponentIn_subset _ _
  have hDb : Bornology.IsBounded D := hTb.subset hDsub
  refine ⟨D, hDopen, simplyConnected_of_preconnected_complement hDopen hDconn hDb
    (preconnected_complement_component hT hTc a), hDb, ?_, hCD, ?_⟩
  · exact disjoint_left.mpr (fun w hw hwP => hDsub hw (hPT hwP))
  · intro w hw
    exact hTJ ⟨by simpa only [compl_compl] using
      frontier_component_subset hT.isOpen_compl a hw.1, hw.2⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
