import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Metric

namespace Submission.Obl.repelling_equator_orbit_meets_basin

/-- Connected compact neighborhoods can be chosen within any open set. -/
lemma compact_connected_nhds {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ L : Set X, IsCompact L ∧ IsConnected L ∧ L ∈ 𝓝 x ∧ L ⊆ U := by
  obtain ⟨C, hC, hxC, hCU⟩ := exists_compact_subset hU hx
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVC⟩ :=
    (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp (isOpen_interior.mem_nhds hxC)
  have hcl : closure V ⊆ C := closure_minimal (hVC.trans interior_subset) hC.isClosed
  exact ⟨closure V, hC.of_isClosed_subset isClosed_closure hcl, hVc.closure,
    mem_of_superset (hVo.mem_nhds hxV) subset_closure, hcl.trans hCU⟩

/-- Open connected components of a locally connected, locally compact metric
space are connected by compact continua. -/
lemma compact_connected_between_in_component {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U)
    {a b : X} (ha : a ∈ U) (hb : b ∈ connectedComponentIn U a) :
    ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ D ⊆ U ∧ a ∈ D ∧ b ∈ D := by
  let S : Set X := {w | ∃ D : Set X, IsCompact D ∧ IsConnected D ∧ D ⊆ U ∧ a ∈ D ∧ w ∈ D}
  have haS : a ∈ S := ⟨{a}, isCompact_singleton, isConnected_singleton,
    singleton_subset_iff.mpr ha, mem_singleton a, mem_singleton a⟩
  have hS : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨D, hD, hDc, hDU, haD, hxD⟩
    obtain ⟨L, hL, hLc, hLx, hLU⟩ := compact_connected_nhds hU (hDU hxD)
    apply mem_of_superset hLx
    intro y hy
    exact ⟨D ∪ L, hD.union hL,
      hDc.union ⟨x, hxD, mem_of_mem_nhds hLx⟩ hLc,
      union_subset hDU hLU, Or.inl haD, Or.inr hy⟩
  have hclosed : closure S ∩ U ⊆ S := by
    rintro x ⟨hxS, hxU⟩
    obtain ⟨L, hL, hLc, hLx, hLU⟩ := compact_connected_nhds hU hxU
    obtain ⟨r, hr, hrL⟩ := Metric.mem_nhds_iff.mp hLx
    obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hxS r hr
    obtain ⟨D, hD, hDc, hDU, haD, hyD⟩ := hyS
    have hyL : y ∈ L := hrL (by simpa only [mem_ball, dist_comm] using hxy)
    exact ⟨D ∪ L, hD.union hL, hDc.union ⟨y, hyD, hyL⟩ hLc,
      union_subset hDU hLU, Or.inl haD, Or.inr (mem_of_mem_nhds hLx)⟩
  exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hS
    ⟨a, mem_connectedComponentIn ha, haS⟩
    (fun x hx => hclosed ⟨hx.1, connectedComponentIn_subset _ _ hx.2⟩) hb

/-- A connected set avoiding a point inside a compact locally connected space
can be replaced, between two specified points, by a compact connected set. -/
lemma compact_bypass_of_preconnected {X : Type*} [MetricSpace X] {K C : Set X}
    (hK : IsCompact K) (hlc : LocallyConnectedSpace K)
    (hC : IsPreconnected C) (hCK : C ⊆ K) {a b z : X}
    (ha : a ∈ C) (hb : b ∈ C) (hz : z ∉ C) :
    ∃ D : Set X, IsCompact D ∧ IsPreconnected D ∧ D ⊆ K ∧ z ∉ D ∧ a ∈ D ∧ b ∈ D := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : LocallyConnectedSpace K := hlc
  let U : Set K := {w | (w : X) ≠ z}
  have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
  let A : Set K := (Subtype.val : K → X) ⁻¹' C
  have hA : IsPreconnected A := by
    rw [← Topology.IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    change IsPreconnected (Subtype.val '' ((Subtype.val : K → X) ⁻¹' C))
    rw [image_preimage_eq_of_subset (by
      intro x hx
      exact ⟨⟨x, hCK hx⟩, rfl⟩)]
    exact hC
  have hAU : A ⊆ U := by
    intro x hx hxe
    exact hz (hxe ▸ hx)
  have hab := hA.subset_connectedComponentIn
    (show (⟨a, hCK ha⟩ : K) ∈ A from ha) hAU
    (show (⟨b, hCK hb⟩ : K) ∈ A from hb)
  obtain ⟨D, hD, hDc, hDU, haD, hbD⟩ := compact_connected_between_in_component hU
    (hAU ha) hab
  refine ⟨Subtype.val '' D, hD.image continuous_subtype_val,
    hDc.isPreconnected.image _ continuous_subtype_val.continuousOn, ?_, ?_,
    ⟨⟨a, hCK ha⟩, haD, rfl⟩, ⟨⟨b, hCK hb⟩, hbD, rfl⟩⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro ⟨x, hx, hxz⟩
    exact hDU hx hxz

end Submission.Obl.repelling_equator_orbit_meets_basin
