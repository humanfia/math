import Mathlib

namespace Submission.Obl.hs304_test_map_compactifications

open Set Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z]

/-- Closing a graph over an open embedding adds no points above the open source. -/
theorem eq_of_mem_closure_range_pair {a : X → Y} (ha : IsOpenEmbedding a)
    {f : X → Z} (hf : Continuous f) {x : X} {z : Z}
    (h : (a x, z) ∈ closure (range (fun t => (a t, f t)))) : f x = z := by
  let e : X × Z → Y × Z := Prod.map a id
  have he : IsOpenEmbedding e := ha.prodMap .id
  have hr : e ⁻¹' range (fun t => (a t, f t)) = Function.graph f := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨t, ht⟩
      have ht1 : t = u := ha.injective (congrArg Prod.fst ht)
      have ht2 : f t = v := congrArg Prod.snd ht
      apply Function.mem_graph.mpr
      simpa only [ht1] using ht2
    · intro hp
      exact ⟨u, Prod.ext rfl (Function.mem_graph.mp hp)⟩
  have h' : (x, z) ∈ e ⁻¹' closure (range (fun t => (a t, f t))) := h
  rw [he.isOpenMap.preimage_closure_eq_closure_preimage he.continuous, hr,
    hf.isClosed_graph.closure_eq] at h'
  exact Function.mem_graph.mp h'

end Submission.Obl.hs304_test_map_compactifications
