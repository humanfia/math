import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.FieldPullback

/-! Compact support remains in a fixed chart under a short deformation of the identity. -/

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace ChartFlow

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]

/-- Preimages of a compact set remain in any prescribed open neighborhood for small time. -/
lemma shortTime_preimage_subset {T : ℝ} (hT : 0 < T) (F : ℝ → M → M)
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (h0 : ∀ x, F 0 x = x) {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : ℝ, 0 < S ∧ S ≤ T ∧ ∀ t ∈ Icc 0 S, F t ⁻¹' K ⊆ U := by
  let F' : ℝ → M → M := fun t x => F (projIcc 0 T hT.le t) x
  have hF' : Continuous (Function.uncurry F') := by
    have ha : Continuous (fun p : ℝ × M => ((projIcc 0 T hT.le p.1 : ℝ), p.2)) :=
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
    exact hF.comp_continuous ha (fun p => ⟨(projIcc 0 T hT.le p.1).property, mem_univ _⟩)
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ Uᶜ, F' t x ∉ K := by
    apply hU.isClosed_compl.isCompact.eventually_forall_of_forall_eventually
    intro x hx
    apply hF'.continuousAt (hK.isClosed.isOpen_compl.mem_nhds ?_)
    change F (projIcc 0 T hT.le 0) x ∉ K
    rw [projIcc_of_mem hT.le (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩), h0]
    exact fun h => hx (hKU h)
  obtain ⟨S, hS, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hevent)
  refine ⟨min S T, lt_min hS hT, min_le_right _ _, ?_⟩
  intro t ht x hx
  by_contra hxU
  have havoid := hsub (show t ∈ Icc 0 S from ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) x hxU
  apply havoid
  change F (projIcc 0 T hT.le t) x ∈ K
  rw [projIcc_of_mem hT.le ⟨ht.1, ht.2.trans (min_le_right _ _)⟩]
  exact hx

/-- The moved supports fit into a single compact subset of the same chart. -/
lemma shortTime_preimage_compact_support {T : ℝ} (hT : 0 < T) (F : ℝ → M → M)
    (hF : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ))
    (h0 : ∀ x, F 0 x = x) {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (S : ℝ) (L : Set M), 0 < S ∧ S ≤ T ∧ IsCompact L ∧ L ⊆ U ∧
      ∀ t ∈ Icc 0 S, F t ⁻¹' K ⊆ L := by
  obtain ⟨V, hV, hKV, hVU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨S, hS, hST, hpre⟩ := shortTime_preimage_subset hT F hF h0 hK hV hKV
  exact ⟨S, closure V, hS, hST, isClosed_closure.isCompact, hVU,
    fun t ht => (hpre t ht).trans subset_closure⟩

end ChartFlow
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
