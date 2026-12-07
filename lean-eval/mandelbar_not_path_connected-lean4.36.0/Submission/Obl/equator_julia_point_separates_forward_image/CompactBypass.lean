import Submission.Port.RealIrreducible
import Mathlib

namespace Submission.Obl.equator_julia_point_separates_forward_image

open Set Filter Topology

/-- Locally compact, locally connected Hausdorff spaces have compact connected
neighborhoods. -/
lemma exists_compact_connected_nhds {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X] (x : X) :
    ∃ D : Set X, D ∈ 𝓝 x ∧ IsCompact D ∧ IsConnected D := by
  obtain ⟨L, hLc, hLx⟩ := exists_compact_mem_nhds x
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVL⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp hLx
  exact ⟨closure V, mem_of_superset (hVo.mem_nhds hxV) subset_closure,
    hLc.of_isClosed_subset isClosed_closure (closure_minimal hVL hLc.isClosed), hVc.closure⟩

/-- A connected subset can be replaced, between any two of its points, by a
compact connected subset of the ambient locally compact, locally connected space.
The replacement need not remain inside the original connected subset. -/
lemma exists_compact_connected_between {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [LocallyConnectedSpace X]
    {C : Set X} (hC : IsPreconnected C) {p q : X} (hp : p ∈ C) (hq : q ∈ C) :
    ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ p ∈ D ∧ q ∈ D := by
  let S : Set X := {y | ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ p ∈ D ∧ y ∈ D}
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨D, hDc, hDconn, hpD, hyD⟩ := hy
    obtain ⟨L, hLy, hLc, hLconn⟩ := exists_compact_connected_nhds y
    apply mem_of_superset hLy
    intro v hv
    exact ⟨D ∪ L, hDc.union hLc, hDconn.union ⟨y, hyD, mem_of_mem_nhds hLy⟩ hLconn,
      Or.inl hpD, Or.inr hv⟩
  have hSco : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨L, hLy, hLc, hLconn⟩ := exists_compact_connected_nhds y
    apply mem_of_superset hLy
    intro v hv hvS
    obtain ⟨D, hDc, hDconn, hpD, hvD⟩ := hvS
    exact hy ⟨D ∪ L, hDc.union hLc, hDconn.union ⟨v, hvD, hv⟩ hLconn,
      Or.inl hpD, Or.inr (mem_of_mem_nhds hLy)⟩
  have hpS : p ∈ S := ⟨{p}, isCompact_singleton, isConnected_singleton, rfl, rfl⟩
  have hCS : C ⊆ S := hC.subset_left_of_subset_union hSo hSco disjoint_compl_right
    (by simp) ⟨p, hp, hpS⟩
  exact hCS hq

/-- A connected bypass in a locally connected compact set can be replaced by a
compact connected bypass. This is the precise use of local connectivity in the
cut-point argument. -/
lemma exists_compact_bypass {K C : Set ℂ} (hK : IsCompact K)
    [LocallyConnectedSpace K] {w p q : ℂ} (hCK : C ⊆ K) (hC : IsPreconnected C)
    (hwC : w ∉ C) (hp : p ∈ C) (hq : q ∈ C) :
    ∃ D : Set ℂ, IsCompact D ∧ IsConnected D ∧ D ⊆ K ∧ w ∉ D ∧ p ∈ D ∧ q ∈ D := by
  let O : Set K := {v : K | (v : ℂ) ≠ w}
  have hOo : IsOpen O := isOpen_ne.preimage continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : LocallyConnectedSpace O := hOo.locallyConnectedSpace
  have : LocallyCompactSpace O := hOo.locallyCompactSpace
  let incl : O → ℂ := fun v => v.1.1
  have hi : Continuous incl := continuous_subtype_val.comp continuous_subtype_val
  let p' : O := ⟨⟨p, hCK hp⟩, fun he => hwC (he ▸ hp)⟩
  let q' : O := ⟨⟨q, hCK hq⟩, fun he => hwC (he ▸ hq)⟩
  have hsub : C ⊆ range incl := by
    intro v hv
    exact ⟨⟨⟨v, hCK hv⟩, fun he => hwC (he ▸ hv)⟩, rfl⟩
  have hCe : IsPreconnected (incl ⁻¹' C) := by
    apply ((Topology.IsInducing.subtypeVal.comp
      Topology.IsInducing.subtypeVal).isPreconnected_image).mp
    change IsPreconnected (incl '' (incl ⁻¹' C))
    rw [image_preimage_eq_of_subset hsub]
    exact hC
  obtain ⟨D, hDc, hDconn, hpD, hqD⟩ :=
    exists_compact_connected_between hCe (show p' ∈ incl ⁻¹' C from hp)
      (show q' ∈ incl ⁻¹' C from hq)
  refine ⟨incl '' D, hDc.image hi, hDconn.image _ hi.continuousOn,
    ?_, ?_, ⟨p', hpD, rfl⟩, ⟨q', hqD, rfl⟩⟩
  · rintro v ⟨u, hu, rfl⟩
    exact u.1.property
  · rintro ⟨u, hu, heu⟩
    exact u.property heu

end Submission.Obl.equator_julia_point_separates_forward_image
