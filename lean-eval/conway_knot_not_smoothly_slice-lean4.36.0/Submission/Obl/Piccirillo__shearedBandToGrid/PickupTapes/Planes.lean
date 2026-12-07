-- Adapted from LOT o059/x0206, 6167d03, Submission/Obl/Piccirillo__conwayCompanionPictures/PickupTapes/Planes.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.Indexed

namespace Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes

open Set Submission.Lib.KirbyBands Submission.Lib.IntegralPolygonMoves

def rest (a b : Vertex) (xs : Polygon) : List GridEdge := (b::xs).zip (xs ++ [a])

private theorem zip_points (s : ℚ) (p q : Polygon) :
    (p.zip q).map (GridEdge.points s) = (realize s p).zip (realize s q) := by
  induction p generalizing q with
  | nil => simp [realize]
  | cons a p ih =>
    cases q <;> simp [realize, GridEdge.points, ih]

theorem ear_geometry {s : ℚ} (hs : 0 < s) {a b c : Vertex} {xs : Polygon}
    (hne : xs.isEmpty = false) (order : (Lib.IntegralPolygonMoves.Triangle.mk a b c).ordered = true)
    (outside : ∀ f ∈ rest a b xs, f.1 ≠ f.2 ∧
      EndContacts (a.point s) (b.point s) (c.point s) (f.points s)) :
    IsotopyStep (realize s (a::b::xs)) (realize s (a::c::b::xs)) ∅ ∧
      (Simple (realize s (a::b::xs)) ↔ Simple (realize s (a::c::b::xs))) := by
  let tri : Lib.IntegralPolygonMoves.Triangle := ⟨a,b,c⟩
  let comp := (rest a b xs).map (GridEdge.points s)
  have hw : comp = (b.point s :: realize s xs).zip (realize s xs ++ [a.point s]) := by
    change (((b::xs).zip (xs ++ [a])).map _) = _
    rw [zip_points]; simp [realize]
  have first (u v : Point) (l : Loop) : edges (u::v::l) = (u,v)::(v::l).zip (l ++ [u]) :=
    List.zipWith_rotate_one Prod.mk u v l
  have ep : edges (realize s (a::b::xs)) = (a.point s,b.point s)::comp := by
    rw [hw]; exact first _ _ _
  have eq : edges (realize s (a::c::b::xs)) =
      (a.point s,c.point s)::(c.point s,b.point s)::comp := by
    rw [hw]; change edges (a.point s :: c.point s :: b.point s :: realize s xs) = _
    rw [first]; rfl
  obtain ⟨h₁,h₂⟩ := tri.ascending hs order
  have reg (e : Edge) (he : e ∈ comp) : e.1 ≠ e.2 := by
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact fun h => (outside f hf).1 (Vertex.point_injective hs h)
  have hn : 1 ≤ xs.length := by cases xs <;> simp_all
  refine triangle_move (List.Perm.of_eq ep) (List.Perm.of_eq eq) (by simp [realize]; omega)
    (by simp [realize]) ?_ ?_ tri.direction.linear h₁ h₂ ?_
  · simp only [ep,List.mem_cons,forall_eq_or_imp]
    exact ⟨fun h => (h₁.trans h₂).ne (congrArg tri.direction.linear h),reg⟩
  · simp only [eq,List.mem_cons,forall_eq_or_imp]
    exact ⟨fun h => h₁.ne (congrArg tri.direction.linear h),fun h => h₂.ne (congrArg tri.direction.linear h),reg⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact (outside f hf).2

end Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes
