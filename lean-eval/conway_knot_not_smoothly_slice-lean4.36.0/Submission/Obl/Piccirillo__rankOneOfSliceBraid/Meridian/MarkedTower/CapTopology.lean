-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CapTopology.lean.
-- Adapted from o150/x0392 at 715ed45, CapTopology.lean.
import Submission.Lib.LiftedPolyhedra

open Set Function Topology
open scoped unitInterval
open Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- The inward half of the bicollar approaches every frontier point through
the interior of the collared neighborhood. -/
theorem collared_regular {X : Type*} [TopologicalSpace X] [T2Space X] {S U : Set X}
    (N : CollaredNeighborhood S U) : closure (interior N.carrier) = N.carrier := by
  let c : Ioo (0 : ℝ) 1 := ⟨1/2,by constructor <;> norm_num⟩
  let f : frontier N.carrier × Ioo (0 : ℝ) 1 → X := fun z => (N.collar z).val
  have cf : Continuous f := continuous_subtype_val.comp N.collar.continuous
  have op : IsOpenMap f := N.collarOpen.isOpenMap_subtype_val.comp N.collar.isOpenMap
  let above : Set (frontier N.carrier × Ioo (0 : ℝ) 1) := Prod.snd ⁻¹' Ioi c
  have sub : f '' above ⊆ N.carrier := by
    rintro _ ⟨⟨z,t⟩,ht,rfl⟩
    exact (N.collarSide z t).mpr (show c ≤ t from le_of_lt ht)
  have inner := interior_maximal sub (op _ (isOpen_Ioi.preimage continuous_snd))
  refine Subset.antisymm (closure_minimal interior_subset N.compact.isClosed) ?_
  intro x hx
  by_cases hi : x ∈ interior N.carrier
  · exact subset_closure hi
  · let z : frontier N.carrier := ⟨x,⟨subset_closure hx,hi⟩⟩
    let path (t : Ioo (0 : ℝ) 1) := f (z,t)
    have move : MapsTo path (Ioi c) (interior N.carrier) :=
      fun t ht => inner ⟨(z,t),ht,rfl⟩
    have edge : c ∈ closure (Ioi c) := by rw [closure_Ioi]; exact (le_refl c)
    have hit := move.closure (cf.comp (continuous_const.prodMk continuous_id)) edge
    have at_c : path c = x := N.collarAt z
    rw [← at_c]
    exact hit

private theorem path_connected_of_equiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace X] : PathConnectedSpace Y := by
  have ⟨H⟩ := e.right_inv
  refine ⟨⟨e (Classical.arbitrary X)⟩,fun a b => ?_⟩
  let path := (PathConnectedSpace.somePath (e.symm a) (e.symm b)).map e.continuous
  exact ⟨((H.evalAt a).symm.trans path).trans (H.evalAt b)⟩

theorem collared_carrier_path_connected {X : Type*} [TopologicalSpace X]
    {S U : Set X} (N : CollaredNeighborhood S U) (s : IsPathConnected S) :
    PathConnectedSpace N.carrier := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp s
  obtain ⟨e,_⟩ := Submission.Lib.LiftedPolyhedra.homotopy_equiv_of_strong_retraction (N.contains.trans interior_subset)
    N.deform N.continuous_deform N.at_zero N.at_one N.fixed
  exact path_connected_of_equiv e

theorem collared_interior_path_connected {X : Type*} [TopologicalSpace X] [T2Space X]
    {S U : Set X} (N : CollaredNeighborhood S U) (s : IsPathConnected S) :
    IsPathConnected (interior N.carrier) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp s
  obtain ⟨e,_⟩ := N.interiorEquiv
  exact isPathConnected_iff_pathConnectedSpace.mpr (path_connected_of_equiv e)

/-- Cap a relative collar in a closed patch A by an adjacent compact disk D.
The only frontier of their union is the relative frontier of the collar. -/
theorem capped_neighborhood_topology {X : Type*} [TopologicalSpace X] [T2Space X]
    {A D : Set X} (aC : IsClosed A) (dC : IsCompact D) {U : Set A}
    (N : CollaredNeighborhood (Subtype.val ⁻¹' D : Set A) U)
    (inside : D ∪ Subtype.val '' N.carrier ⊆ interior (D ∪ A)) :
    let W := D ∪ Subtype.val '' N.carrier
    IsCompact W ∧ interior W = D ∪ Subtype.val '' interior N.carrier ∧
      closure (interior W) = W ∧ frontier W = Subtype.val '' frontier N.carrier := by
  let W := D ∪ Subtype.val '' N.carrier
  have wc : IsCompact W := dC.union (N.compact.image continuous_subtype_val)
  have pre : Subtype.val ⁻¹' W = N.carrier := by
    ext a
    change a.val ∈ D ∨ a.val ∈ Subtype.val '' N.carrier ↔ _
    simp only [Subtype.val_injective.mem_set_image]
    exact or_iff_right_of_imp (fun h => interior_subset (N.contains h))
  have compl : Wᶜ = (D ∪ A)ᶜ ∪ Subtype.val '' N.carrierᶜ := by
    ext x
    constructor
    · intro hx
      by_cases ha : x ∈ A
      · exact Or.inr ⟨⟨x,ha⟩,fun h => hx (Or.inr ⟨⟨x,ha⟩,h,rfl⟩),rfl⟩
      · exact Or.inl (fun h => h.elim (fun hd => hx (Or.inl hd)) ha)
    · rintro (out|⟨a,ha,rfl⟩) hx
      · exact out (hx.elim Or.inl (by rintro ⟨a,_,rfl⟩; exact Or.inr a.property))
      · exact ha (pre ▸ (show a ∈ Subtype.val ⁻¹' W from hx))
  have inner : interior W = D ∪ Subtype.val '' interior N.carrier := by
    apply Subset.antisymm
    · intro x hx
      rcases interior_subset hx with h|⟨a,_,rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,pre ▸ (preimage_interior_subset_interior_preimage continuous_subtype_val hx),rfl⟩
    · intro x hx
      have hw : x ∈ W := hx.elim Or.inl (fun h => Or.inr (image_mono interior_subset h))
      rw [interior_eq_compl_closure_compl,compl,closure_union,closure_compl,
        aC.isClosedMap_subtype_val.closure_image_eq_of_continuous continuous_subtype_val,
        closure_compl]
      rintro (outside | ⟨a,ha,rfl⟩)
      · exact outside (inside hw)
      · rcases hx with d|im
        · exact ha (N.contains d)
        · exact ha (Subtype.val_injective.mem_set_image.mp im)
  have reg : closure (interior W) = W := by
    rw [inner,closure_union,dC.isClosed.closure_eq,
      aC.isClosedMap_subtype_val.closure_image_eq_of_continuous continuous_subtype_val,
      collared_regular]
  refine ⟨wc,inner,reg,?_⟩
  rw [wc.isClosed.frontier_eq,inner,N.compact.isClosed.frontier_eq]
  ext x
  constructor
  · rintro ⟨hd|⟨a,ha,rfl⟩,hn⟩
    · exact (hn (Or.inl hd)).elim
    · exact ⟨a,⟨ha,fun h => hn (Or.inr ⟨a,h,rfl⟩)⟩,rfl⟩
  · rintro ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨Or.inr ⟨a,ha,rfl⟩,fun h => h.elim (fun d => hb (N.contains d))
      (fun im => hb (Subtype.val_injective.mem_set_image.mp im))⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
