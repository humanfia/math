-- Adapted from LOT o059/x0206, 6167d03, Submission/Obl/Piccirillo__conwayCompanionPictures/PickupTapes/Packed.lean.
import Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes.Planes

namespace Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes

open Submission.Lib.IntegralPolygonMoves Submission.Lib.KirbyBands

namespace Packed

private abbrev Tri := Lib.IntegralPolygonMoves.Triangle

private def lower (t : Tri) : Vertex :=
  ⟨min t.a.x (min t.b.x t.c.x), min t.a.y (min t.b.y t.c.y), min t.a.z (min t.b.z t.c.z)⟩

private def upper (t : Tri) : Vertex :=
  ⟨max t.a.x (max t.b.x t.c.x), max t.a.y (max t.b.y t.c.y), max t.a.z (max t.b.z t.c.z)⟩

private def strictBox (lo hi : Vertex) (e : GridEdge) : Bool :=
  decide ((hi.x < e.1.x ∧ hi.x < e.2.x) ∨ (e.1.x < lo.x ∧ e.2.x < lo.x) ∨
    (hi.y < e.1.y ∧ hi.y < e.2.y) ∨ (e.1.y < lo.y ∧ e.2.y < lo.y) ∨
    (hi.z < e.1.z ∧ hi.z < e.2.z) ∨ (e.1.z < lo.z ∧ e.2.z < lo.z))

private theorem box_contacts {s : ℚ} (hs : 0 < s) {t : Tri} {e : GridEdge}
    (h : strictBox (lower t) (upper t) e = true) :
    EndContacts (t.a.point s) (t.b.point s) (t.c.point s) (e.points s) := by
  have H : ((upper t).x < e.1.x ∧ (upper t).x < e.2.x) ∨
      (e.1.x < (lower t).x ∧ e.2.x < (lower t).x) ∨
      ((upper t).y < e.1.y ∧ (upper t).y < e.2.y) ∨
      (e.1.y < (lower t).y ∧ e.2.y < (lower t).y) ∨
      ((upper t).z < e.1.z ∧ (upper t).z < e.2.z) ∨
      (e.1.z < (lower t).z ∧ e.2.z < (lower t).z) := of_decide_eq_true h
  clear h
  dsimp only [upper,lower] at H
  rcases H with h | h | h | h | h | h
  · apply beyond_contacts (n := ⟨1,0,0⟩) hs
    simp [beyond,Vertex.dot]
    omega
  · apply beyond_contacts (n := ⟨-1,0,0⟩) hs
    simp [beyond,Vertex.dot]
    omega
  · apply beyond_contacts (n := ⟨0,1,0⟩) hs
    simp [beyond,Vertex.dot]
    omega
  · apply beyond_contacts (n := ⟨0,-1,0⟩) hs
    simp [beyond,Vertex.dot]
    omega
  · apply beyond_contacts (n := ⟨0,0,1⟩) hs
    simp [beyond,Vertex.dot]
    omega
  · apply beyond_contacts (n := ⟨0,0,-1⟩) hs
    simp [beyond,Vertex.dot]
    omega

private def normal (extra : List Vertex) (t : Tri) (e : GridEdge) (i : ℕ) : Vertex :=
  let u := t.b.sub t.a
  let v := t.c.sub t.a
  let w := t.c.sub t.b
  let n := u.cross v
  let f := e.2.sub e.1
  match i with
  | 0 => ⟨1,0,0⟩
  | 1 => ⟨0,1,0⟩
  | 2 => ⟨0,0,1⟩
  | 3 => n
  | 4 => u.cross f
  | 5 => v.cross f
  | 6 => w.cross f
  | 7 => n.cross u
  | 8 => n.cross v
  | 9 => n.cross w
  | 10 => n.cross f
  | 11 => u
  | 12 => v
  | 13 => w
  | 14 => f
  | j + 15 => extra[j]?.getD ⟨0,0,0⟩

private def witnessed (extra : List Vertex) (t : Tri) (e : GridEdge) (bits : ℕ) : Bool :=
  let n := normal extra t e ((bits % 64) / 2)
  beyond (if bits % 2 = 0 then n else n.neg) t.a t.b t.c e

private def strictAxis (lo hi : Vertex) (e : GridEdge) (k : ℕ) : Bool :=
  match k with
  | 0 => decide (hi.x < e.1.x ∧ hi.x < e.2.x)
  | 1 => decide (e.1.x < lo.x ∧ e.2.x < lo.x)
  | 2 => decide (hi.y < e.1.y ∧ hi.y < e.2.y)
  | 3 => decide (e.1.y < lo.y ∧ e.2.y < lo.y)
  | 4 => decide (hi.z < e.1.z ∧ hi.z < e.2.z)
  | _ => decide (e.1.z < lo.z ∧ e.2.z < lo.z)

private theorem axis_box {lo hi : Vertex} {e : GridEdge} {k : ℕ}
    (h : strictAxis lo hi e k = true) : strictBox lo hi e = true := by
  apply decide_eq_true
  unfold strictAxis at h
  split at h <;> have hh := of_decide_eq_true h <;> tauto

private def edgeChecks (extra : List Vertex) (t : Tri) (lo hi : Vertex) :
    ℕ → List GridEdge → Bool
  | _, [] => true
  | bits, e :: es =>
    let k := bits % 64
    decide (e.1 ≠ e.2) &&
      (if k < 6 then strictAxis lo hi e k
       else witnessed extra t e (k - 6)) && edgeChecks extra t lo hi (bits / 64) es

private theorem edges_sound {s : ℚ} (hs : 0 < s) {t : Tri} {extra : List Vertex}
    {edges : List GridEdge} {bits : ℕ}
    (h : edgeChecks extra t (lower t) (upper t) bits edges = true) :
    ∀ e ∈ edges, e.1 ≠ e.2 ∧ EndContacts (t.a.point s) (t.b.point s) (t.c.point s) (e.points s) := by
  induction edges generalizing bits with
  | nil => simp
  | cons e es ih =>
    simp only [edgeChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨regular,h⟩, ht⟩ := h
    simp only [List.mem_cons,forall_eq_or_imp]
    refine ⟨⟨regular,?_⟩,ih ht⟩
    split at h
    · exact box_contacts hs (axis_box h)
    · exact beyond_contacts hs h

private def ear (extra : List Vertex) (bits : ℕ) (a b c : Vertex) (xs : Polygon) : Bool :=
  let t : Tri := ⟨a,b,c⟩
  !xs.isEmpty && t.ordered && edgeChecks extra t (lower t) (upper t) bits (rest a b xs)

private theorem ear_sound {s : ℚ} (hs : 0 < s) {extra : List Vertex} {bits : ℕ}
    {a b c : Vertex} {xs : Polygon} (h : ear extra bits a b c xs = true) :
    IsotopyStep (realize s (a::b::xs)) (realize s (a::c::b::xs)) ∅ ∧
      (Simple (realize s (a::b::xs)) ↔ Simple (realize s (a::c::b::xs))) := by
  simp only [ear,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact ear_geometry hs h.1.1 h.1.2 (edges_sound hs h.2)

private def test (extra : List Vertex) (bits : ℕ) : Edit → Polygon → Bool
  | .turn _, _ => true
  | .grow c, a::b::xs => ear extra bits a b c xs
  | .shrink, a::c::b::xs => ear extra bits a b c xs
  | _, _ => false

private theorem step {s : ℚ} (hs : 0 < s) {extra : List Vertex} {bits : ℕ} {p : Polygon}
    {e : Edit} (hc : test extra bits e p = true) (hp : Simple (realize s p)) :
    IsotopyStep (realize s p) (realize s (e.apply p)) ∅ ∧ Simple (realize s (e.apply p)) := by
  cases e with
  | turn k => simpa [Edit.apply,realize] using rotate_step (realize s p) k hp
  | grow c =>
    rcases p with _ | ⟨a, _ | ⟨b,xs⟩⟩ <;> try contradiction
    have h := ear_sound (a := a) (b := b) (c := c) hs hc
    exact ⟨h.1,h.2.mp hp⟩
  | shrink =>
    rcases p with _ | ⟨a, _ | ⟨c, _ | ⟨b,xs⟩⟩⟩ <;> try contradiction
    obtain ⟨h,simple⟩ := ear_sound (a := a) (b := b) (c := c) hs hc
    exact ⟨h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm),simple.mpr hp⟩

/-- For each non-turn edit, each group of six bits records one separating direction for the
next complementary edge. The first six directions test strict coordinate bounds. -/
def check (extra : List Vertex) (p : Polygon) (rows : List ℕ) : List Edit → Bool
  | [] => true
  | e :: es => test extra (rows.headD 0) e p &&
      check extra (e.apply p) (match e with | .turn _ => rows | _ => rows.tail) es

private theorem path {s : ℚ} (hs : 0 < s) {extra : List Vertex} {p : Polygon}
    {es : List Edit} {rows : List ℕ} (h : check extra p rows es = true) (hp : Simple (realize s p)) :
    Lib.IntegralPolygonMoves.Path (realize s p) (realize s (endpoint p es)) := by
  induction es generalizing p rows with
  | nil => exact .refl
  | cons e es ih =>
    obtain ⟨he,ht⟩ := Bool.and_eq_true_iff.mp h
    have st := step hs he hp
    exact .head st (ih ht st.2)

theorem block {s : ℚ} (hs : 0 < s) {extra : List Vertex} {rows : List ℕ} {table : ℕ → Vertex}
    {p q : List ℕ} {t : List (ℕ × ℕ)}
    (checks : check extra (p.map table) rows (t.map (decode table)) = true)
    (ends : t.foldl (fun xs e => moveIndices e xs) p = q) (hp : Simple (realize s (p.map table))) :
    Lib.IntegralPolygonMoves.Path (realize s (p.map table)) (realize s (q.map table)) := by
  have h := path hs checks hp
  rwa [map_end,ends] at h

end Packed
end Submission.Obl.Piccirillo__shearedBandToGrid.PickupTapes
