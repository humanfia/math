import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_boundary_conjugacy_germs.JordanApproach

/-!
# Attachment from a Jordan frontier

The accepted connected approach-region theorem supplies a preconnected subset
which absorbs the intersection with a small ball. Its connected component in
the larger open intersection is open and connected, giving the exact form
required by the parabolic attachment obligation.
-/

open Set Metric Topology

namespace Submission.Obl.parabolic_characteristic_component_attachment

/-- A bounded open connected domain with Jordan frontier has open connected
local overlaps absorbing every sufficiently small intersection with the domain. -/
theorem jordan_frontier_attachment {U : Set ℂ}
    (ho : IsOpen U) (hc : IsConnected U) (hb : Bornology.IsBounded U)
    (hJ : Nonempty (Homeomorph (frontier U) Circle)) :
    ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r → ∃ δ : ℝ, 0 < δ ∧ ∃ V : Set ℂ,
      IsOpen V ∧ IsConnected V ∧ V ⊆ U ∩ ball z r ∧ U ∩ ball z δ ⊆ V := by
  obtain ⟨e⟩ := hJ
  have hparam : ∃ γ : Circle → ℂ,
      Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U := by
    refine ⟨fun s => (e.symm s : ℂ), continuous_subtype_val.comp e.symm.continuous,
      Subtype.val_injective.comp e.symm.injective, ?_⟩
    ext w
    constructor
    · rintro ⟨s, rfl⟩
      exact (e.symm s).property
    · intro hw
      refine ⟨e ⟨w, hw⟩, ?_⟩
      simp only [e.symm_apply_apply]
  intro z hz r hr
  obtain ⟨δ, hδ, C, hCsub, hCc, habsorb⟩ :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.jordan_approach
      ho hc hb hparam hz hr
  obtain ⟨a, haδ, haU⟩ := mem_closure_iff_nhds.mp hz.1 _ (ball_mem_nhds z hδ)
  have haC : a ∈ C := habsorb ⟨haU, haδ⟩
  have haO : a ∈ U ∩ ball z r := hCsub haC
  refine ⟨δ, hδ, connectedComponentIn (U ∩ ball z r) a,
    (ho.inter isOpen_ball).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr haO, connectedComponentIn_subset _ _, ?_⟩
  exact habsorb.trans (hCc.subset_connectedComponentIn haC hCsub)

end Submission.Obl.parabolic_characteristic_component_attachment
