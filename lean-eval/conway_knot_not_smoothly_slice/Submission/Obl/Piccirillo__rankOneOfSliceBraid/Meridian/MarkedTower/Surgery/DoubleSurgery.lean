-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/DoubleSurgery.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/DoubleSurgery.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/DoubleSurgery.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.NestedCollisions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.SwapCaps

/-! The surviving double locus for surgery supported along a pair of collars. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology

noncomputable section

variable {X Y : Type*} [TopologicalSpace X]

def exteriorDoubles (f : X → Y) (Q : Set X) : Set (orderedDoubles f) :=
  {p | p.val.1 ∈ Q ∧ p.val.2 ∈ Q}

/-- The same parametrized exterior of two disks contains all surviving
collisions. Its compact boundary separates them from the surgery collars. -/
def exteriorDoubleHomeomorph {P Q : Set X} (h : P ≃ₜ Q) (f g : X → Y)
    (outside : ∀ p : orderedDoubles g, p.val.1 ∈ P ∧ p.val.2 ∈ P)
    (same : ∀ p : P, g p.val = f (h p).val) : orderedDoubles g ≃ₜ exteriorDoubles f Q := by
  let sx (p : orderedDoubles g) : P := ⟨p.val.1,(outside p).1⟩
  let sy (p : orderedDoubles g) : P := ⟨p.val.2,(outside p).2⟩
  let tx (p : exteriorDoubles f Q) : Q := ⟨p.val.val.1,p.property.1⟩
  let ty (p : exteriorDoubles f Q) : Q := ⟨p.val.val.2,p.property.2⟩
  let forward (p : orderedDoubles g) : exteriorDoubles f Q :=
    ⟨⟨((h (sx p)).val,(h (sy p)).val),
      fun eq => p.property.1 (congrArg Subtype.val (h.injective (Subtype.ext eq))),
      (same (sx p)).symm.trans (p.property.2.trans (same (sy p)))⟩,(h (sx p)).property,(h (sy p)).property⟩
  have back (x : Q) : g (h.symm x).val = f x.val := by simpa using same (h.symm x)
  let reverse (p : exteriorDoubles f Q) : orderedDoubles g :=
    ⟨((h.symm (tx p)).val,(h.symm (ty p)).val),
      fun eq => p.val.property.1 (congrArg Subtype.val (h.symm.injective (Subtype.ext eq))),
      (back (tx p)).trans (p.val.property.2.trans (back (ty p)).symm)⟩
  refine {
    toFun := forward
    invFun := reverse
    left_inv := fun p => Subtype.ext (Prod.ext (congrArg Subtype.val (h.symm_apply_apply (sx p)))
      (congrArg Subtype.val (h.symm_apply_apply (sy p))))
    right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val (h.apply_symm_apply (tx p)))
      (congrArg Subtype.val (h.apply_symm_apply (ty p)))))
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · have cx : Continuous sx := (continuous_fst.comp continuous_subtype_val).subtype_mk _
    have cy : Continuous sy := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have ch := continuous_subtype_val.comp h.continuous
    exact (((ch.comp cx).prodMk (ch.comp cy)).subtype_mk _).subtype_mk _
  · have cv : Continuous (fun p : exteriorDoubles f Q => p.val.val) := continuous_subtype_val.comp continuous_subtype_val
    have cx : Continuous tx := (continuous_fst.comp cv).subtype_mk _
    have cy : Continuous ty := (continuous_snd.comp cv).subtype_mk _
    have ch := continuous_subtype_val.comp h.symm.continuous
    exact ((ch.comp cx).prodMk (ch.comp cy)).subtype_mk _

/-- A cleared neighborhood removes every double circle that it contained and
preserves all the others. The complexity stays finite and drops strictly. -/
theorem localized_surgery_decreases {P Q : Set X} (h : P ≃ₜ Q) (f g : X → Y)
    [Finite (ConnectedComponents (orderedDoubles f))]
    (outside : ∀ p : orderedDoubles g, p.val.1 ∈ P ∧ p.val.2 ∈ P)
    (same : ∀ p : P, g p.val = f (h p).val) (cQ : IsClosed Q)
    (clear : ∀ p ∈ exteriorDoubles f Q, p.val.1 ∈ interior Q ∧ p.val.2 ∈ interior Q)
    (removed : ∃ p : orderedDoubles f, p.val.1 ∉ Q) :
    Finite (ConnectedComponents (orderedDoubles g)) ∧
      Nat.card (ConnectedComponents (orderedDoubles g)) < Nat.card (ConnectedComponents (orderedDoubles f)) := by
  have c1 : Continuous (fun p : orderedDoubles f => p.val.1) := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous (fun p : orderedDoubles f => p.val.2) := continuous_snd.comp continuous_subtype_val
  have openEq : exteriorDoubles f Q = {p | p.val.1 ∈ interior Q} ∩ {p | p.val.2 ∈ interior Q} := by
    ext p
    exact ⟨clear p,fun hp => ⟨interior_subset hp.1,interior_subset hp.2⟩⟩
  apply components_of_clopen_homeomorph (exteriorDoubleHomeomorph h f g outside same)
  · exact ⟨(cQ.preimage c1).inter (cQ.preimage c2),
      openEq ▸ (isOpen_interior.preimage c1).inter (isOpen_interior.preimage c2)⟩
  · obtain ⟨p,hp⟩ := removed
    exact fun eq => hp (show p ∈ exteriorDoubles f Q from eq ▸ mem_univ _).1

/-- The cap switch is a homeomorphism on any invariant part of the domain
separated from the two switching seams. -/
def exteriorCapSwap {A B Q : Set X} (e : A ≃ₜ B) (disjoint : Disjoint A B)
    (cA : IsClosed A) (cB : IsClosed B) (invariant : MapsTo (swapCaps e) Q Q)
    (off : ∀ x ∈ Q, x ∉ frontier A ∧ x ∉ frontier B) : Q ≃ₜ Q := by
  let h := MapsTo.restrict (swapCaps e) Q Q invariant
  have cs : ContinuousOn (swapCaps e) Q := fun x hx =>
    (continuousAt_swap_away e cA cB (off x hx).1 (off x hx).2).continuousWithinAt
  have ch : Continuous h := (continuousOn_iff_continuous_domRestrict.mp cs).subtype_mk _
  exact {
    toFun := h
    invFun := h
    left_inv := fun x => Subtype.ext (swap_involutive e disjoint x.val)
    right_inv := fun x => Subtype.ext (swap_involutive e disjoint x.val)
    continuous_toFun := ch
    continuous_invFun := ch }

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
