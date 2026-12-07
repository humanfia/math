-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/CapAttachments.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/CapAttachments.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/CapAttachments.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.AttachmentTree
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts

/-! Closed planar regions and marked cap attachments for simultaneous surgery. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology
open Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas)

noncomputable section

/-- The pieces meeting each hole of a source region after its filling has
been exchanged. The socket of a child is a closed disk in its new parent. -/
structure CapAttachments (I E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  parent : I → Option I
  cap : Option I → Set E
  socket : I → Set E
  closed_cap : ∀ i, IsClosed (cap i)
  closed_socket : ∀ i, IsClosed (socket i)
  inside : ∀ i, socket i ⊆ interior (cap (parent i))
  siblings : ∀ i j, parent i = parent j → i ≠ j → Disjoint (socket i) (socket j)
  marking : ∀ i, socket i ≃ₜ cap (some i)
  affine : ∀ i, ChartFormulas (marking i)
  outer_rim : ∀ (i) (x : socket i), x.val ∈ frontier (socket i) → (marking i x).val ∈ frontier (cap (some i))

namespace CapAttachments

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : CapAttachments I E)

abbrev Child (v : Option I) := {i : I // A.parent i = v}

/-- Keep the entire outer rim and the rims of all the holes. -/
def region (v : Option I) : Set E :=
  {x | x ∈ A.cap v ∧ ∀ i, A.parent i = v → x ∉ interior (A.socket i)}

theorem region_closed (v : Option I) : IsClosed (A.region v) := by
  have eq : A.region v = A.cap v ∩ ⋂ i : A.Child v, (interior (A.socket i.val))ᶜ := by
    ext x
    simp [region,Child]
  rw [eq]
  exact (A.closed_cap v).inter (isClosed_iInter fun _ => isOpen_interior.isClosed_compl)

theorem outer_region (v : Option I) : frontier (A.cap v) ⊆ A.region v := by
  intro x hx
  refine ⟨(A.closed_cap v).frontier_subset hx,fun i eq inner => hx.2 ?_⟩
  exact eq ▸ A.inside i (interior_subset inner)

theorem socket_region (i : I) {x : E} (hx : x ∈ frontier (A.socket i)) : x ∈ A.region (A.parent i) := by
  have hmem := (A.closed_socket i).frontier_subset hx
  refine ⟨interior_subset (A.inside i hmem),fun j eq hj => ?_⟩
  by_cases same : i = j
  · exact hx.2 (same ▸ hj)
  · exact disjoint_left.mp (A.siblings i j eq.symm same) hmem (interior_subset hj)

def intoCap {v : Option I} (x : A.region v) : A.cap v := ⟨x.val,x.property.1⟩

def attach (i : I) (x : A.cap (some i)) : A.cap (A.parent i) :=
  ⟨((A.marking i).symm x).val,interior_subset (A.inside i ((A.marking i).symm x).property)⟩

def position (v : Option I) (x : A.cap v) : E :=
  AttachmentTree.position A.parent (fun v (z : A.cap v) => z.val) A.attach v x

theorem position_root (x : A.cap none) : A.position none x = x.val :=
  AttachmentTree.position_root A.parent (fun v (z : A.cap v) => z.val) A.attach x

theorem position_attached (i : I) (h : AttachmentTree.Reached A.parent (A.parent i)) (x : A.socket i) :
    A.position (some i) (A.marking i x) = A.position (A.parent i) ⟨x.val,interior_subset (A.inside i x.property)⟩ := by
  rw [position,AttachmentTree.position_child _ _ _ _ h]
  apply congrArg
  exact Subtype.ext (congrArg (fun y : A.socket i => y.val) ((A.marking i).symm_apply_apply x))

def part (v : Option I) : Option (A.Child v) → Set (A.cap v)
  | none => Subtype.val ⁻¹' A.region v
  | some i => Subtype.val ⁻¹' A.socket i.val

theorem part_closed (v : Option I) (j : Option (A.Child v)) : IsClosed (A.part v j) := by
  cases j with
  | none => exact (A.region_closed v).preimage continuous_subtype_val
  | some i => exact (A.closed_socket i.val).preimage continuous_subtype_val

theorem part_covers (v : Option I) (x : A.cap v) : ∃ j, x ∈ A.part v j := by
  by_cases h : ∀ i, A.parent i = v → x.val ∉ interior (A.socket i)
  · exact ⟨none,x.property,h⟩
  · push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact ⟨some ⟨i,hi⟩,show x.val ∈ A.socket i from interior_subset hx⟩

end CapAttachments

/-- Paste compatible maps on a finite closed cover. Every value retains
the prescribed parametrization on every covering piece containing it. -/
theorem paste_finite_closed {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Finite J]
    (S : J → Set X) (closed : ∀ i, IsClosed (S i)) (cover : ∀ x, ∃ i, x ∈ S i)
    (f : ∀ i, S i → Y) (cf : ∀ i, Continuous (f i))
    (agree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j), f i ⟨x,hi⟩ = f j ⟨x,hj⟩) :
    ∃ g : X → Y, Continuous g ∧ ∀ (i) (x : S i), g x.val = f i x := by
  classical
  choose pick hp using cover
  let g (x : X) := f (pick x) ⟨x,hp x⟩
  have value (i : J) (x : S i) : g x.val = f i x := agree _ _ x.val _ _
  have cont (i : J) : ContinuousOn g (S i) :=
    continuousOn_iff_continuous_domRestrict.mpr ((cf i).congr (fun x => (value i x).symm))
  exact ⟨g,(locallyFinite_of_finite S).continuous (iUnion_eq_univ_iff.mpr (fun x => ⟨pick x,hp x⟩)) closed cont,value⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
