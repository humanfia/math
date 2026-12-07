-- Adapted from: here:o059
import Submission.Lib.IntegralPolygonMoves.Lattice

/-! Integer certificates for unmarked rational polygon movies. A turn changes
the cyclic starting vertex. A growth inserts a vertex on the first edge, and
a contraction removes the second vertex. -/

namespace Submission.Lib.IntegralPolygonMoves

open Submission.Lib.KirbyBands

abbrev Polygon := List Vertex

def realize (s : ℚ) (p : Polygon) : Loop := p.map (Vertex.point s)

private def complement (a b : Vertex) (xs : Polygon) : List GridEdge :=
  (b :: xs).zip (xs ++ [a])

/-- Check the height ordering and the untouched directed edges of a triangle. -/
def earTest (a b c : Vertex) (xs : Polygon) : Bool :=
  let T : Triangle := ⟨a,b,c⟩
  !xs.isEmpty && T.ordered && (complement a b xs).all fun e => decide (e.1 ≠ e.2) && T.clears e

private theorem mapped_zip (s : ℚ) (xs ys : Polygon) :
    (xs.zip ys).map (GridEdge.points s) = (realize s xs).zip (realize s ys) := by
  induction xs generalizing ys with
  | nil => simp [realize]
  | cons a xs ih => cases ys with
    | nil => simp [realize]
    | cons b ys => simp [realize,GridEdge.points,ih]

private theorem head_edges (a b : Point) (xs : Loop) :
    edges (a :: b :: xs) = (a,b) :: (b :: xs).zip (xs ++ [a]) :=
  List.zipWith_rotate_one Prod.mk a b xs

theorem ear_sound {s : ℚ} (hs : 0 < s) {a b c : Vertex} {xs : Polygon}
    (h : earTest a b c xs = true) :
    IsotopyStep (realize s (a::b::xs)) (realize s (a::c::b::xs)) ∅ ∧
    (Simple (realize s (a::b::xs)) ↔ Simple (realize s (a::c::b::xs))) := by
  let T : Triangle := ⟨a,b,c⟩
  let R := (complement a b xs).map (GridEdge.points s)
  have hs' : !xs.isEmpty && T.ordered && (complement a b xs).all
      (fun e => decide (e.1 ≠ e.2) && T.clears e) = true := h
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq] at hs'
  obtain ⟨⟨hne,ho⟩,hc⟩ := hs'
  have hR : R = (b.point s :: realize s xs).zip (realize s xs ++ [a.point s]) := by
    dsimp only [R,complement]
    rw [mapped_zip]
    simp [realize]
  have ep : edges (realize s (a::b::xs)) = (a.point s,b.point s)::R := by
    rw [hR]; exact head_edges _ _ _
  have eq : edges (realize s (a::c::b::xs)) = (a.point s,c.point s)::(c.point s,b.point s)::R := by
    rw [hR]
    change edges (a.point s :: c.point s :: b.point s :: realize s xs) = _
    rw [head_edges]
    rfl
  have reg (e : Edge) (he : e ∈ R) : e.1 ≠ e.2 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact fun h => (hc f hf).1 (Vertex.point_injective hs h)
  have ⟨h₁,h₂⟩ := T.ascending hs ho
  have hab : a.point s ≠ b.point s := fun h => (h₁.trans h₂).ne (congrArg T.direction.linear h)
  have hac : a.point s ≠ c.point s := fun h => h₁.ne (congrArg T.direction.linear h)
  have hcb : c.point s ≠ b.point s := fun h => h₂.ne (congrArg T.direction.linear h)
  have hn : 1 ≤ xs.length := by cases xs <;> simp_all
  refine triangle_move (List.Perm.of_eq ep) (List.Perm.of_eq eq) (by simp [realize]; omega)
    (by simp [realize]) ?_ ?_ T.direction.linear h₁ h₂ ?_
  · intro e he
    rw [ep,List.mem_cons] at he
    rcases he with rfl | he
    · exact hab
    · exact reg e he
  · intro e he
    rw [eq,List.mem_cons,List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact hac
    · exact hcb
    · exact reg e he
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact T.contacts hs (hc f hf).2

inductive Edit
  | turn (count : ℕ)
  | grow (vertex : Vertex)
  | shrink
  deriving Inhabited

namespace Edit

def apply : Edit → Polygon → Polygon
  | .turn k, p => p.rotate k
  | .grow c, a::b::xs => a::c::b::xs
  | .shrink, a::_::b::xs => a::b::xs
  | _, p => p

def test : Edit → Polygon → Bool
  | .turn _, _ => true
  | .grow c, a::b::xs => earTest a b c xs
  | .shrink, a::c::b::xs => earTest a b c xs
  | _, _ => false

theorem sound {s : ℚ} (hs : 0 < s) {p : Polygon} {e : Edit} (he : e.test p = true)
    (hp : Simple (realize s p)) :
    IsotopyStep (realize s p) (realize s (e.apply p)) ∅ ∧ Simple (realize s (e.apply p)) := by
  cases e with
  | turn k => simpa [apply,realize] using rotate_step (realize s p) k hp
  | grow c =>
    rcases p with _ | ⟨a,_ | ⟨b,xs⟩⟩ <;> try contradiction
    have ⟨h,h'⟩ := ear_sound hs he
    exact ⟨h,h'.mp hp⟩
  | shrink =>
    rcases p with _ | ⟨a,_ | ⟨c,_ | ⟨b,xs⟩⟩⟩ <;> try contradiction
    have ⟨h,h'⟩ := ear_sound hs he
    exact ⟨h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),h'.mpr hp⟩

end Edit

def endpoint (p : Polygon) (es : List Edit) : Polygon := es.foldl (fun q e => e.apply q) p

def check (p : Polygon) : List Edit → Bool
  | [] => true
  | e::es => e.test p && check (e.apply p) es

abbrev Path := Relation.ReflTransGen (fun p q : Loop => IsotopyStep p q ∅ ∧ Simple q)

theorem valid {s : ℚ} (hs : 0 < s) {p : Polygon} {es : List Edit}
    (hp : Simple (realize s p)) (h : check p es = true) :
    Path (realize s p) (realize s (endpoint p es)) := by
  induction es generalizing p with
  | nil => exact .refl
  | cons e es ih =>
    obtain ⟨he,ht⟩ := Bool.and_eq_true_iff.mp h
    have step := Edit.sound hs he hp
    exact .head step (ih step.2 ht)

end Submission.Lib.IntegralPolygonMoves
