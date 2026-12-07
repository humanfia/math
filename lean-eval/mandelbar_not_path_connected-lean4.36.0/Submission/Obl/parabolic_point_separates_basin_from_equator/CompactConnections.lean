import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function Metric

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- Compact connected neighborhoods suffice to join two points in a component of
an open subset of a locally compact, locally connected Hausdorff space. -/
lemma exists_compact_connected_between
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] {S : Set X} (hS : IsOpen S) {a b : X}
    (ha : a ∈ S) (hb : b ∈ connectedComponentIn S a) :
    ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ D ⊆ S ∧ a ∈ D ∧ b ∈ D := by
  have hn : ∀ x ∈ S, ∃ D : Set X, IsCompact D ∧ IsConnected D ∧
      D ⊆ S ∧ D ∈ 𝓝 x := by
    intro x hx
    obtain ⟨K, hK, hxK, hKS⟩ := exists_compact_subset hS hx
    obtain ⟨V, hVK, hVo, hxV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp ‹LocallyConnectedSpace X›
        x (interior K) (isOpen_interior.mem_nhds hxK)
    have hcl : closure V ⊆ K := closure_minimal (hVK.trans interior_subset) hK.isClosed
    exact ⟨closure V, hK.of_isClosed_subset isClosed_closure hcl, hVc.closure,
      hcl.trans hKS, mem_of_superset (hVo.mem_nhds hxV) subset_closure⟩
  let W : Set X := {x | ∃ D : Set X, IsCompact D ∧ IsConnected D ∧
    D ⊆ S ∧ a ∈ D ∧ x ∈ D}
  have hWS : W ⊆ S := by
    rintro x ⟨D, _, _, hDS, _, hxD⟩
    exact hDS hxD
  have hW : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨D, hDc, hDn, hDS, haD, hxD⟩
    obtain ⟨E, hEc, hEn, hES, hEx⟩ := hn x (hDS hxD)
    apply mem_of_superset hEx
    intro y hy
    exact ⟨D ∪ E, hDc.union hEc, IsConnected.union ⟨x, hxD, mem_of_mem_nhds hEx⟩ hDn hEn,
      union_subset hDS hES, Or.inl haD, Or.inr hy⟩
  have hSW : IsOpen (S \ W) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxS, hxW⟩
    obtain ⟨E, hEc, hEn, hES, hEx⟩ := hn x hxS
    apply mem_of_superset hEx
    intro y hy
    refine ⟨hES hy, ?_⟩
    rintro ⟨D, hDc, hDn, hDS, haD, hyD⟩
    exact hxW ⟨D ∪ E, hDc.union hEc, IsConnected.union ⟨y, hyD, hy⟩ hDn hEn,
      union_subset hDS hES, Or.inl haD, Or.inr (mem_of_mem_nhds hEx)⟩
  have haW : a ∈ W :=
    ⟨{a}, isCompact_singleton, isConnected_singleton, singleton_subset_iff.mpr ha, rfl, rfl⟩
  apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hW hSW
    (Set.disjoint_left.mpr fun _ hw hsw => hsw.2 hw) ?_
    ⟨a, mem_connectedComponentIn ha, haW⟩ hb
  intro x hx
  by_cases hxW : x ∈ W
  · exact Or.inl hxW
  · exact Or.inr ⟨connectedComponentIn_subset S a hx, hxW⟩

/-- A connected component of a punctured compact locally connected set is
connected by compact continua avoiding the puncture. -/
lemma exists_compact_bypass {K : Set ℂ} (hK : IsCompact K)
    (hLC : LocallyConnectedSpace K) {a b z : ℂ}
    (ha : a ∈ K \ {z}) (hb : b ∈ connectedComponentIn (K \ {z}) a) :
    ∃ D : Set ℂ, IsCompact D ∧ IsConnected D ∧ D ⊆ K \ {z} ∧ a ∈ D ∧ b ∈ D := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : LocallyConnectedSpace K := hLC
  let S : Set K := {w | (w : ℂ) ≠ z}
  let A : Set K := (Subtype.val : K → ℂ) ⁻¹' connectedComponentIn (K \ {z}) a
  have hcompK : connectedComponentIn (K \ {z}) a ⊆ K :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  have hAimage : Subtype.val '' A = connectedComponentIn (K \ {z}) a := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hcompK]
  have hAc : IsPreconnected A := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hAimage]
    exact isPreconnected_connectedComponentIn
  have hAS : A ⊆ S := fun w hw => (connectedComponentIn_subset _ _ hw).2
  let aK : K := ⟨a, ha.1⟩
  let bK : K := ⟨b, hcompK hb⟩
  have haA : aK ∈ A := mem_connectedComponentIn ha
  have hbA : bK ∈ A := hb
  have hS : IsOpen S :=
    (isOpen_ne : IsOpen {w : ℂ | w ≠ z}).preimage continuous_subtype_val
  obtain ⟨D, hDc, hDn, hDS, haD, hbD⟩ := exists_compact_connected_between hS
    (show aK ∈ S from ha.2) (hAc.subset_connectedComponentIn haA hAS hbA)
  refine ⟨Subtype.val '' D, hDc.image continuous_subtype_val,
    hDn.image _ continuous_subtype_val.continuousOn, ?_,
    mem_image_of_mem _ haD, mem_image_of_mem _ hbD⟩
  rintro w ⟨v, hv, rfl⟩
  exact ⟨v.property, hDS hv⟩

/-- It suffices to rule out compact connected bypasses through the punctured
set, even when the desired separation quantifies over arbitrary continua. -/
lemma component_exclusion_iff_compact {K : Set ℂ} (hK : IsCompact K)
    (hLC : LocallyConnectedSpace K) {a b z : ℂ} (ha : a ∈ K \ {z}) :
    b ∉ connectedComponentIn (K \ {z}) a ↔
      ∀ D : Set ℂ, IsCompact D → IsPreconnected D → D ⊆ K \ {z} →
        a ∈ D → b ∉ D := by
  constructor
  · intro h D _ hD hDK haD hbD
    exact h (hD.subset_connectedComponentIn haD hDK hbD)
  · intro h hb
    obtain ⟨D, hDc, hDn, hDK, haD, hbD⟩ := exists_compact_bypass hK hLC ha hb
    exact h D hDc hDn.isPreconnected hDK haD hbD

end Submission.Obl.parabolic_point_separates_basin_from_equator
