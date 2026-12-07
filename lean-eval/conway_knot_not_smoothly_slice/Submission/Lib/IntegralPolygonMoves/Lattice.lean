import Submission.Lib.IntegralPolygonMoves.Geometry

/-! All separation tests take place on an integer lattice. The interpretation
allows any positive rational spacing, shared by the vertices of one movie. -/

namespace Submission.Lib.IntegralPolygonMoves

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyEarChecks

structure Vertex where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Inhabited

namespace Vertex

def vector (v : Vertex) : Point := ![(v.x : ℚ), (v.y : ℚ), (v.z : ℚ)]
def point (s : ℚ) (v : Vertex) : Point := s • v.vector

def dot (n v : Vertex) : ℤ := n.x*v.x + n.y*v.y + n.z*v.z

def add (a b : Vertex) : Vertex := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def sub (a b : Vertex) : Vertex := ⟨a.x-b.x,a.y-b.y,a.z-b.z⟩
def neg (a : Vertex) : Vertex := ⟨-a.x,-a.y,-a.z⟩
def mul (k : ℤ) (a : Vertex) : Vertex := ⟨k*a.x,k*a.y,k*a.z⟩
def cross (u v : Vertex) : Vertex :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩

def linear (n : Vertex) : Point →ₗ[ℚ] ℚ where
  toFun := project n.vector
  map_add' := (project_linear n.vector).map_add
  map_smul' := (project_linear n.vector).map_smul

theorem linear_point (n v : Vertex) (s : ℚ) : n.linear (point s v) = s * (n.dot v : ℚ) := by
  change project n.vector (s • v.vector) = _
  rw [(project_linear n.vector).map_smul]
  simp [project,vector,dot]

theorem point_injective {s : ℚ} (hs : 0 < s) : Function.Injective (point s) := by
  intro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  have e (i : Fin 3) := congrFun h i
  have h0 := e 0
  have h1 := e 1
  have h2 := e 2
  simp [point,vector,hs.ne'] at h0 h1 h2
  simp_all

end Vertex

abbrev GridEdge := Vertex × Vertex

def GridEdge.points (s : ℚ) (e : GridEdge) : Edge := (e.1.point s,e.2.point s)

/-- The projection of the edge lies above the triangle. Equality is allowed
at the start of the edge only for b, and at its end only for a. -/
def beyond (n a b c : Vertex) (e : GridEdge) : Bool :=
  let k := max (n.dot a) (max (n.dot b) (n.dot c))
  let p := n.dot e.1
  let q := n.dot e.2
  decide (k ≤ p ∧ k ≤ q ∧ (k < p ∨ e.1 = b) ∧ (k < q ∨ e.2 = a) ∧ (k < p ∨ k < q))

theorem beyond_contacts {n a b c : Vertex} {e : GridEdge} {s : ℚ} (hs : 0 < s)
    (h : beyond n a b c e = true) : EndContacts (a.point s) (b.point s) (c.point s) (e.points s) := by
  let k := max (n.dot a) (max (n.dot b) (n.dot c))
  obtain ⟨h₀,h₁,hp,hq,hpos⟩ : k ≤ n.dot e.1 ∧ k ≤ n.dot e.2 ∧ (k < n.dot e.1 ∨ e.1 = b) ∧
      (k < n.dot e.2 ∨ e.2 = a) ∧ (k < n.dot e.1 ∨ k < n.dot e.2) := of_decide_eq_true h
  have major {v : Vertex} (hv : n.dot v ≤ k) : n.linear (v.point s) ≤ s * (k : ℚ) := by
    rw [Vertex.linear_point]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv) hs.le
  have bound : convexHull ℚ ({a.point s,b.point s,c.point s} : Set Point) ⊆
      {x | n.linear x ≤ s * (k : ℚ)} := by
    apply convexHull_min _ (convex_halfSpace_le n.linear.isLinear (s * (k : ℚ)))
    intro x hx
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> apply major <;> simp [k]
  intro t ht hd
  have ht' : (1-t) * (n.dot e.1 : ℚ) + t * (n.dot e.2 : ℚ) ≤ (k : ℚ) := by
    apply (mul_le_mul_iff_right₀ hs).mp
    have hb := bound hd
    change n.linear ((1-t) • (e.1.point s) + t • (e.2.point s)) ≤ _ at hb
    rw [map_add,map_smul,map_smul,Vertex.linear_point,Vertex.linear_point] at hb
    simpa only [smul_eq_mul,mul_add,mul_left_comm] using hb
  have h₀' : (k : ℚ) ≤ n.dot e.1 := by exact_mod_cast h₀
  have h₁' : (k : ℚ) ≤ n.dot e.2 := by exact_mod_cast h₁
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    simp only [sub_zero,one_mul,zero_mul,add_zero] at ht'
    exact Or.inl ⟨rfl,congrArg (Vertex.point s) (hp.resolve_left (by exact_mod_cast ht'.not_gt))⟩
  rcases ht.2.lt_or_eq with h1 | h1
  · exfalso
    rcases hpos with hp | hq
    · have H : (k : ℚ) < n.dot e.1 := by exact_mod_cast hp
      nlinarith only [ht',mul_pos (sub_pos.mpr h1) (sub_pos.mpr H),mul_nonneg h0.le (sub_nonneg.mpr h₁')]
    · have H : (k : ℚ) < n.dot e.2 := by exact_mod_cast hq
      nlinarith only [ht',mul_pos h0 (sub_pos.mpr H),mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr h₀')]
  · subst t
    simp only [sub_self,zero_mul,one_mul,zero_add] at ht'
    exact Or.inr ⟨rfl,congrArg (Vertex.point s) (hq.resolve_left (by exact_mod_cast ht'.not_gt))⟩

private def separates (n a b c : Vertex) (e : GridEdge) : Bool :=
  beyond n a b c e || beyond n.neg a b c e

structure Triangle where
  a : Vertex
  b : Vertex
  c : Vertex

namespace Triangle

def clears (T : Triangle) (e : GridEdge) : Bool :=
  let good := fun n => separates n T.a T.b T.c e
  good ⟨1,0,0⟩ || good ⟨0,1,0⟩ || good ⟨0,0,1⟩ ||
  let u := T.b.sub T.a
  let v := T.c.sub T.a
  let w := T.c.sub T.b
  let n := u.cross v
  good n ||
  let f := e.2.sub e.1
  [u.cross f,v.cross f,w.cross f,n.cross u,n.cross v,n.cross w,n.cross f,u,v,w,f].any good

theorem contacts {T : Triangle} {e : GridEdge} {s : ℚ} (hs : 0 < s)
    (h : T.clears e = true) : EndContacts (T.a.point s) (T.b.point s) (T.c.point s) (e.points s) := by
  have sound (n : Vertex) (hn : separates n T.a T.b T.c e = true) :
      EndContacts (T.a.point s) (T.b.point s) (T.c.point s) (e.points s) := by
    simp only [separates,Bool.or_eq_true] at hn
    rcases hn with hn | hn <;> exact beyond_contacts hs hn
  simp only [clears,Bool.or_eq_true,List.any_eq_true] at h
  rcases h with ((h | h) | h) | h | ⟨n,_,h⟩ <;> exact sound _ h

/-- A projection that orders the endpoints and the moving vertex. For a
noncollinear triangle the second expression equalizes the two increments. -/
def direction (T : Triangle) : Vertex :=
  let u := T.c.sub T.a
  let v := T.b.sub T.c
  let g := T.b.sub T.a
  if g.dot T.a < g.dot T.c ∧ g.dot T.c < g.dot T.b then g
  else (v.mul (u.dot u - u.dot v)).add (u.mul (v.dot v - u.dot v))

def ordered (T : Triangle) : Bool :=
  let n := T.direction
  decide (n.dot T.a < n.dot T.c ∧ n.dot T.c < n.dot T.b)

theorem ascending {T : Triangle} {s : ℚ} (hs : 0 < s) (ho : T.ordered = true) :
    T.direction.linear (T.a.point s) < T.direction.linear (T.c.point s) ∧
    T.direction.linear (T.c.point s) < T.direction.linear (T.b.point s) := by
  obtain ⟨u,v⟩ : T.direction.dot T.a < T.direction.dot T.c ∧ T.direction.dot T.c < T.direction.dot T.b :=
    of_decide_eq_true ho
  simp only [Vertex.linear_point]
  exact ⟨mul_lt_mul_of_pos_left (by exact_mod_cast u) hs,mul_lt_mul_of_pos_left (by exact_mod_cast v) hs⟩

end Triangle
end Submission.Lib.IntegralPolygonMoves
