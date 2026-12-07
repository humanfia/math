-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/SeamTree.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CrosscutCount

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set SimpleGraph

variable {P E : Type*}

/-- Adjacency of pieces when a seam joins its two sides. -/
def seamPairGraph (side : E → Bool → P) : SimpleGraph P :=
  fromEdgeSet (range fun e => s(side e false, side e true))

theorem seamIncidence_adj_iff (side : E → Bool → P) {u v : P ⊕ E} :
    (seamIncidenceGraph side).Adj u v ↔ ∃ e b,
      (Sum.inl (side e b) = u ∧ Sum.inr e = v) ∨ (Sum.inl (side e b) = v ∧ Sum.inr e = u) := by
  constructor
  · intro h
    obtain ⟨⟨e,b⟩,eq⟩ := h.1
    exact ⟨e,b,Sym2.eq_iff.mp eq⟩
  · rintro ⟨e,b,h⟩
    refine ⟨⟨(e,b),Sym2.eq_iff.mpr h⟩,?_⟩
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

private theorem seamPairGraph_edgeSet (side : E → Bool → P)
    (distinct : ∀ e, side e false ≠ side e true) :
    (seamPairGraph side).edgeSet = range (fun e => s(side e false,side e true)) := by
  apply (edgeSet_fromEdgeSet _).trans
  apply sdiff_eq_left.mpr
  apply Set.disjoint_left.mpr
  rintro _ ⟨e,rfl⟩ hd
  exact distinct e (Sym2.mk_isDiag_iff.mp hd)

/-- Suppressing the degree-two seam vertices of a finite incidence tree gives
a tree on the pieces. Every unordered pair of adjacent pieces has a unique seam. -/
theorem seamPairGraph_of_tree [Finite P] [Finite E] (side : E → Bool → P)
    (distinct : ∀ e, side e false ≠ side e true) (tree : (seamIncidenceGraph side).IsTree) :
    (seamPairGraph side).IsTree ∧ Function.Injective (fun e => s(side e false,side e true)) := by
  let π : P ⊕ E → P := Sum.elim id (fun e => side e false)
  have sides (e : E) (b : Bool) : (seamPairGraph side).Reachable (side e b) (side e false) := by
    cases b with
    | false => exact .rfl
    | true =>
      exact (show (seamPairGraph side).Adj (side e false) (side e true) from
        ⟨⟨e,rfl⟩,distinct e⟩).symm.reachable
  have step {u v : P ⊕ E} (h : (seamIncidenceGraph side).Adj u v) :
      (seamPairGraph side).Reachable (π u) (π v) := by
    obtain ⟨e,b,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (seamIncidence_adj_iff side).mp h
    · exact sides e b
    · exact (sides e b).symm
  have paths {u v : P ⊕ E} (walk : (seamIncidenceGraph side).Walk u v) :
      (seamPairGraph side).Reachable (π u) (π v) := by
    induction walk with
    | nil => exact .rfl
    | cons h _ ih => exact (step h).trans ih
  have conn : (seamPairGraph side).Connected := {
    preconnected := fun p q => (tree.connected (Sum.inl p) (Sum.inl q)).elim paths
    nonempty := tree.connected.nonempty.map π }
  have count := tree.ncard_edgeSet_add_one
  rw [seamIncidenceGraph_edges side distinct,Nat.card_sum] at count
  have lo := conn.card_vert_le_card_edgeSet_add_one
  let pair := fun e => s(side e false,side e true)
  have eq : (seamPairGraph side).edgeSet = pair '' (univ : Set E) := by
    rw [Set.image_univ,seamPairGraph_edgeSet side distinct]
  have hi := Set.ncard_image_le (f := pair) (s := (univ : Set E))
  rw [← eq,Set.ncard_univ] at hi
  change Nat.card P ≤ (seamPairGraph side).edgeSet.ncard + 1 at lo
  have num : (seamPairGraph side).edgeSet.ncard = Nat.card E := by omega
  refine ⟨isTree_iff_connected_and_card.mpr ⟨conn,?_⟩,?_⟩
  · change (seamPairGraph side).edgeSet.ncard + 1 = Nat.card P
    omega
  · apply Set.injOn_univ.mp
    refine Set.injOn_of_ncard_image_eq ?_ Set.finite_univ
    rw [← eq,Set.ncard_univ,num]

/-- The pieces and seams kept by one connected component of the incidence graph. -/
abbrev SeamPieces {side : E → Bool → P} (c : (seamIncidenceGraph side).ConnectedComponent) :=
  {p : P // Sum.inl p ∈ c.supp}

abbrev ComponentSeams {side : E → Bool → P} (c : (seamIncidenceGraph side).ConnectedComponent) :=
  {e : E // Sum.inr e ∈ c.supp}

def componentSeamSide {side : E → Bool → P} (c : (seamIncidenceGraph side).ConnectedComponent)
    (e : ComponentSeams c) (b : Bool) : SeamPieces c :=
  ⟨side e.1 b,c.mem_supp_of_adj_mem_supp e.2 ((seamIncidence_adj_iff side).mpr
    ⟨e.1,b,Or.inr ⟨rfl,rfl⟩⟩)⟩

private def incidenceComponentEquiv {side : E → Bool → P}
    (c : (seamIncidenceGraph side).ConnectedComponent) : SeamPieces c ⊕ ComponentSeams c ≃ c where
  toFun := Sum.elim (fun p => ⟨.inl p.val,p.property⟩) (fun e => ⟨.inr e.val,e.property⟩)
  invFun := fun z => match z with
    | ⟨.inl p,hp⟩ => .inl ⟨p,hp⟩
    | ⟨.inr e,he⟩ => .inr ⟨e,he⟩
  left_inv := by rintro (⟨p,hp⟩ | ⟨e,he⟩) <;> rfl
  right_inv := by rintro ⟨p | e,h⟩ <;> rfl

private def incidenceComponentIso {side : E → Bool → P}
    (c : (seamIncidenceGraph side).ConnectedComponent) :
    seamIncidenceGraph (componentSeamSide c) ≃g c.toSimpleGraph where
  toEquiv := incidenceComponentEquiv c
  map_rel_iff' := by
    intro u v
    have mixed (p : SeamPieces c) (e : ComponentSeams c) :
        (seamIncidenceGraph side).Adj (.inl p.val) (.inr e.val) ↔
          (seamIncidenceGraph (componentSeamSide c)).Adj (.inl p) (.inr e) := by
      simp only [seamIncidence_adj_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
        Sum.inr_ne_inl, false_and, or_false]
      constructor
      · rintro ⟨i,b,h,rfl⟩
        exact ⟨e,b,Subtype.ext h,rfl⟩
      · rintro ⟨i,b,h,rfl⟩
        exact ⟨i.val,b,congrArg Subtype.val h,rfl⟩
    cases u with
    | inl p =>
      cases v with
      | inl q => simp [incidenceComponentEquiv,ConnectedComponent.toSimpleGraph,seamIncidence_adj_iff]
      | inr e => exact mixed p e
    | inr e =>
      cases v with
      | inl p => exact (adj_comm ..).trans ((mixed p e).trans (adj_comm ..))
      | inr f => simp [incidenceComponentEquiv,ConnectedComponent.toSimpleGraph,seamIncidence_adj_iff]

/-- A tree component of the subdivided seam graph yields a tree directly
on its polygonal pieces, with at most one seam between each pair. -/
theorem seamPairGraph_of_tree_component [Finite P] [Finite E] {side : E → Bool → P}
    (distinct : ∀ e, side e false ≠ side e true) (c : (seamIncidenceGraph side).ConnectedComponent)
    (tree : c.toSimpleGraph.IsTree) :
    (seamPairGraph (componentSeamSide c)).IsTree ∧
      Function.Injective (fun e => s(componentSeamSide c e false,componentSeamSide c e true)) :=
  seamPairGraph_of_tree _ (fun e eq => distinct e.val (congrArg Subtype.val eq))
    ((incidenceComponentIso c).isTree_iff.mpr tree)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
