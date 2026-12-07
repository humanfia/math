import Submission.P2M.Context_592ee411a3b74c25baf23d6d24b62419
import Submission.Definitions.Def_Geometry_Equichordal_CurveRamification
import Mathlib.Topology.Covering.Basic
                                                             
                                      

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_d17092704d1a4b5e8502ef70c03b00a8.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (f : X → Y) (hf : Continuous f) (hopen : IsOpenMap f) (hclosed : IsClosedMap f)
    (hfinite : ∀ y, (f ⁻¹' {y}).Finite) :
    IsClosed (ramificationLocus f) ∧ IsClosed (branchLocus f) ∧
      IsCoveringMapOn f (branchLocus f)ᶜ := by
  have hR : IsClosed (ramificationLocus f) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hi⟩ := not_not.mp hx
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
    apply mem_of_superset (hV.mem_nhds hxV)
    intro y hy hbad
    exact hbad ⟨V, hV.mem_nhds hy, hi.mono hVU⟩
  refine ⟨hR, hclosed _ hR, ?_⟩
  apply hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => hfinite y)
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro x hx
  have hreg : x ∉ ramificationLocus f := fun h => hx ⟨x, h, rfl⟩
  obtain ⟨U, hU, hi⟩ := not_not.mp hreg
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, hV.mem_nhds hxV, ?_⟩
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  exact ⟨hf.comp continuous_subtype_val, (hi.mono hVU).injective,
    hopen.comp hV.isOpenMap_subtype_val⟩

