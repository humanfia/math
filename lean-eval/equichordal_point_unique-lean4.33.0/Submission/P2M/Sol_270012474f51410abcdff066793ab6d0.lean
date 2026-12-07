import Submission.P2M.Context_93336f008f48454a9f10a22b75cc4258
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Maps.Basic
                                      
                                  

open Set Topology

theorem _root_.P2M_Sol_270012474f51410abcdff066793ab6d0.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (q : X → Y) (hq : IsClosedMap q) (S : Set X)
    (hclosed : IsClosed S) (hdiscrete : IsDiscrete S) :
    IsClosed (q '' S) ∧ IsDiscrete (q '' S) := by
  refine ⟨hq S hclosed, isDiscrete_iff_forall_mem_exists_isClosed.mpr ?_⟩
  intro A hA
  have hpre : IsClosed (S ∩ q ⁻¹' A) :=
    isClosed_of_subset_discrete_closed inter_subset_left hdiscrete hclosed
  have himage : q '' (S ∩ q ⁻¹' A) = A := by
    rw [image_inter_preimage]
    exact inter_eq_right.mpr hA
  refine ⟨A, ?_, inter_eq_left.mpr hA⟩
  rw [← himage]
  exact hq _ hpre

