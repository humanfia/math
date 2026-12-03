import Mathlib

namespace Submission.Obl.hs304_locally_finite_cover_rational_homology

open Set Topology
noncomputable section

/-- A Hausdorff CW space has the quotient topology from its characteristic disks. -/
def cwDiskMap (X : Type*) [TopologicalSpace X] [Topology.CWComplex (univ : Set X)] :
    (Σ ni : Σ n : ℕ, Topology.RelCWComplex.cell (univ : Set X) n,
      Metric.closedBall (0 : Fin ni.1 → ℝ) 1) → X :=
  fun z => Topology.RelCWComplex.map z.1.1 z.1.2 z.2

lemma cwDiskMap_continuous (X : Type*) [TopologicalSpace X]
    [Topology.CWComplex (univ : Set X)] : Continuous (cwDiskMap X) := by
  apply continuous_sigma
  intro ni
  exact (Topology.RelCWComplex.continuousOn ni.1 ni.2).domRestrict

lemma cwDiskMap_quotient (X : Type*) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] : IsQuotientMap (cwDiskMap X) := by
  refine isQuotientMap_iff_isClosed.mpr ⟨?_, fun A => ⟨?_, ?_⟩⟩
  · intro x
    have hx : x ∈ ⋃ n : ℕ, ⋃ j : Topology.RelCWComplex.cell (univ : Set X) n,
        Topology.RelCWComplex.closedCell (C := (univ : Set X)) n j := by
      rw [Topology.CWComplex.union (C := (univ : Set X))]
      trivial
    rcases mem_iUnion.mp hx with ⟨n, hx⟩
    rcases mem_iUnion.mp hx with ⟨j, y, hy, rfl⟩
    exact ⟨⟨⟨n, j⟩, ⟨y, hy⟩⟩, rfl⟩
  · intro hA
    exact hA.preimage (cwDiskMap_continuous X)
  · intro hA
    apply (Topology.CWComplex.closed (univ : Set X) A (subset_univ _)).mpr
    intro n j
    let f : Metric.closedBall (0 : Fin n → ℝ) 1 → X :=
      fun z => Topology.RelCWComplex.map n j z
    have hf : Continuous f := (Topology.RelCWComplex.continuousOn n j).domRestrict
    have hclosed : IsClosed (f ⁻¹' A) :=
      (isClosed_sigma_iff.mp hA) ⟨n, j⟩
    have heq : A ∩ Topology.RelCWComplex.closedCell n j = f '' (f ⁻¹' A) := by
      ext x
      constructor
      · rintro ⟨hAx, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, hAx, rfl⟩
      · rintro ⟨⟨y, hy⟩, hAy, rfl⟩
        exact ⟨hAy, y, hy, rfl⟩
    rw [heq]
    exact hf.isClosedMap _ hclosed

lemma cw_locallyPathConnected (X : Type*) [TopologicalSpace X] [T2Space X]
    [Topology.CWComplex (univ : Set X)] : LocallyPathConnectedSpace X := by
  letI (n : ℕ) : LocallyPathConnectedSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  exact (cwDiskMap_quotient X).locallyPathConnectedSpace

/-- Local path connectedness pulls back through a local homeomorphism. -/
lemma localHomeomorph_locallyPathConnected {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyPathConnectedSpace Y] {f : X → Y}
    (hf : IsLocalHomeomorph f) : LocallyPathConnectedSpace X := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U hU hx
  obtain ⟨e, hxe, he⟩ := hf x
  letI : LocallyPathConnectedSpace e.target := e.open_target.locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace e.source :=
    e.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let x' : e.source := ⟨x, hxe⟩
  have hopen : IsOpen ((Subtype.val : e.source → X) ⁻¹' U) :=
    hU.preimage continuous_subtype_val
  have hpc := hopen.pathComponentIn x'
  have hxpc : x' ∈ pathComponentIn ((Subtype.val : e.source → X) ⁻¹' U) x' :=
    mem_pathComponentIn_self hx
  have hn : (Subtype.val : e.source → X) ''
      pathComponentIn ((Subtype.val : e.source → X) ⁻¹' U) x' ∈ nhds x :=
    (e.open_source.isOpenEmbedding_subtypeVal.isOpenMap _ hpc).mem_nhds ⟨x', hxpc, rfl⟩
  apply Filter.mem_of_superset hn
  rintro y ⟨z, hz, rfl⟩
  exact (hz.map continuous_subtype_val.continuousOn).mono (image_preimage_subset _ _)

end
end Submission.Obl.hs304_locally_finite_cover_rational_homology
