import Submission.P2M.Context_f764c44b2b864ee4af39fc969c152cc1
import Mathlib.Topology.LocalAtTarget
                                     

open Set TopologicalSpace Topology

theorem _root_.P2M_Sol_d990450385844ab2b92839d9de6b0f5e.solution {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (U : I → Opens Y) (hU : IsOpenCover U) :
    IsProperMap f ↔ ∀ i, IsProperMap ((U i).1.restrictPreimage f) := by
  refine ⟨fun h i => h.restrictPreimage _, fun h => ?_⟩
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hf, hU.isClosedMap_iff_restrictPreimage.mpr (fun i => (h i).isClosedMap), ?_⟩
  intro y
  obtain ⟨i, hy⟩ := hU.exists_mem y
  have hK := (h i).isCompact_preimage (K := {⟨y, hy⟩}) isCompact_singleton
  have he : (Subtype.val : (f ⁻¹' (U i).1) → X) ''
      (((U i).1.restrictPreimage f) ⁻¹' {⟨y, hy⟩}) = f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact congrArg Subtype.val hz
    · intro hx
      exact ⟨⟨x, show f x ∈ U i from hx ▸ hy⟩, Subtype.ext hx, rfl⟩
  rw [← he]
  exact hK.image continuous_subtype_val

