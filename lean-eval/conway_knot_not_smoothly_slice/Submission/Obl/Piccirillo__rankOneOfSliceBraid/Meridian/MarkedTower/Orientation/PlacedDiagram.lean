-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/PlacedDiagram.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/PlacedDiagram.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/PlacedDiagram.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.OrientedDiagram
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourcePaths
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SheetExchange

/-! Every endpoint of the ordered source diagram of an immersed planar disk
has the two physical turns used in the orientation argument. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory
open PlanarCoordinates

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

abbrev RegularCrossings (K : SimplicialComplex ℝ R3) (f : R3 → Y) (F : R3 → R3) :=
  ∀ e : CrossingPair K f, Disjoint e.s e.t ∧ ∀ u : Finset R3, u ⊆ e.s ∪ e.t → u.card ≤ 4 →
    AffineIndependent ℝ (fun v : u => F v)

namespace CrossingDiagram
variable (M : CrossingDiagram K f)

theorem Traverses.swap {e : CrossingPair K f} {x y : R3 × R3} (h : M.Traverses e x y) :
    M.Traverses e.swap x.swap y.swap := by
  have hx := M.swap_endpoint (h.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1))
  have hy := M.swap_endpoint (h.elim (fun p => Or.inr p.2) (fun p => Or.inl p.2))
  have ne : x.swap ≠ y.swap := by
    intro e'
    have eq : x = y := congrArg (@Prod.swap R3 R3) e'
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact M.ne₁ e (congrArg Prod.fst eq)
    · exact M.ne₁ e (congrArg Prod.fst eq.symm)
  rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂
  · exact (ne (h₁.trans h₂.symm)).elim
  · exact Or.inl ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁,h₂⟩
  · exact (ne (h₁.trans h₂.symm)).elim

variable (c : PlanarCoordinates K) [Fintype K.vertices] (q : Y → R3)

theorem placed_in_pair (H : ImmersedFaces K (q ∘ f)) {e : CrossingPair K f} {z : R3 × R3}
    (hit : z ∈ orderedFacePoints f e.s e.t) :
    q (f z.1) ∈ pairHull c.planeMesh (fun i : K.vertices => q (f i)) (facePair c e) := by
  change q (f z.1) ∈ faceHull c.planeMesh (fun i : K.vertices => (q ∘ f) i) (labels K e.s) ∩
    faceHull c.planeMesh (fun i : K.vertices => (q ∘ f) i) (labels K e.t)
  rw [planar_hull c (q ∘ f) (face_vertices e.hs),planar_hull c (q ∘ f) (face_vertices e.ht)]
  exact ⟨(H.subface_iff e.hs (Finset.Subset.refl _) hit.1).mpr hit.1, (congrArg q hit.2.2.2) ▸
    (H.subface_iff e.ht (Finset.Subset.refl _) hit.2.1).mpr hit.2.1⟩

def placed (H : ImmersedFaces K (q ∘ f)) (gen : RegularCrossings K f (q ∘ f)) :
    MeshDiagram c.planeMesh (fun i : K.vertices => q (f i)) M.nodes (CrossingPair K f) where
  place v := q (f v.val.1)
  faces := facePair c
  a := M.firstNode
  b := M.lastNode
  different := M.distinct_nodes
  transverse e := planar_transverse c (q ∘ f) e.hs e.ht e.sc e.tc (gen e).1 (gen e).2
  first_mem e := placed_in_pair c q H (M.points e ▸ left_mem_segment ..)
  last_mem e := placed_in_pair c q H (M.points e ▸ right_mem_segment ..)

theorem two_at_node (H : ImmersedFaces K (q ∘ f)) (gen : RegularCrossings K f (q ∘ f))
    (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space))
    (v : M.nodes) : (M.placed c q H gen).TwoAt v := by
  let D := M.placed c q H gen
  obtain ⟨e,hv⟩ : ∃ e, v.val = M.a e ∨ v.val = M.b e := by
    rcases v.2 with ⟨e,h⟩|⟨e,h⟩
    · exact ⟨e,Or.inl h.symm⟩
    · exact ⟨e,Or.inr h.symm⟩
  obtain ⟨xs,ys,ne,eq⟩ := M.valid_node v
  obtain ⟨l,r,lr,inc⟩ := M.two_cells_at_endpoint c fin reg e hv
    (clean _ xs _ ys ne eq) (clean _ ys _ xs ne.symm eq.symm)
  have atEnd (k : CrossingPair K f) : D.AtEnd k v ↔ k = l ∨ k = r := by
    change (v = M.firstNode k ∨ v = M.lastNode k) ↔ _
    exact (Subtype.ext_iff.or Subtype.ext_iff).trans (inc k)
  have hl := (atEnd l).mpr (Or.inl rfl)
  have hr := (atEnd r).mpr (Or.inr rfl)
  have walk (k : CrossingPair K f) (atVertex : D.AtEnd k v) : M.Traverses k v.val (D.other k v).val := by
    have ac := D.across_iff.mpr (And.intro atVertex (rfl : D.other k v = _))
    exact ac.elim (fun h => Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
      (fun h => Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
  have wl := walk l hl
  have wr := walk r hr
  have tag := ((inc l).mpr (Or.inl rfl)).elim (fun h => h ▸ M.first l) (fun h => h ▸ M.last l)
  rcases faces_at_crossing_end l.hs l.ht (M.dis l) l.sc l.tc (wl.start M) tag with ⟨edge,full⟩|⟨full,edge⟩
  · exact ⟨l,r,lr,hl,hr,fun k => (atEnd k).mp,Or.inl (M.first_turn c H lr wl wr edge full)⟩
  · have neSwap : l.swap ≠ r.swap := fun h =>
      lr (l.swap_swap.symm.trans ((congrArg CrossingPair.swap h).trans r.swap_swap))
    have turn := M.first_turn c H neSwap (wl.swap M) (wr.swap M) edge full
    have same (x : M.nodes) : q (f x.val.2) = D.place x := congrArg q (M.valid_node x).2.2.2.symm
    change FirstSheetTurn _ _ (D.faces l).swap (D.faces r).swap (q (f v.val.2))
      (q (f (D.other l v).val.2)) (q (f (D.other r v).val.2)) at turn
    rw [same,same,same] at turn
    exact ⟨l,r,lr,hl,hr,fun k => (atEnd k).mp,Or.inr turn⟩

end CrossingDiagram
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
