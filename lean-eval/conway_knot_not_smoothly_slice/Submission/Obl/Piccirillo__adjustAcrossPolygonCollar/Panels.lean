import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Subdivision
import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Arcs

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands

abbrev Movie (O : Set Point) := Relation.ReflTransGen (fun p q => IsotopyStep p q O ∧ Simple q)

/-- Starting lists from which a given geometric loop has a reachable simple presentation. -/
def reach (O X : Set Point) : Set Loop := {p | ∃ q, Movie O p q ∧ Simple q ∧ locus q = X}

theorem reach_step {O : Set Point} {p q : Loop} (hp : Simple p) (hq : Simple q)
    (hs : IsotopyStep p q O) : reach O (locus p) = reach O (locus q) := by
  have forward {p q : Loop} (hp : Simple p) (hq : Simple q) (h : IsotopyStep p q O) :
      reach O (locus p) ⊆ reach O (locus q) := by
    rintro u ⟨v,hv,_,he⟩
    exact ⟨q,(hv.tail ⟨Or.inl he,hp⟩).tail ⟨h,hq⟩,hq,rfl⟩
  exact Set.Subset.antisymm (forward hp hq hs) (forward hq hp
    (hs.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)))

def FreeCorners (a b c : Plane) : Prop :=
  ∀ u v w : ℚ, ∃ L : Plane →ᵃ[ℚ] ℚ, L a = u ∧ L b = v ∧ L c = w

variable {a b c m : Plane}

theorem FreeCorners.swap (h : FreeCorners a b c) : FreeCorners b a c := by
  intro u v w
  obtain ⟨L,h₁,h₂,h₃⟩ := h v u w
  exact ⟨L,h₂,h₁,h₃⟩

theorem FreeCorners.rot (h : FreeCorners a b c) : FreeCorners b c a := by
  intro u v w
  obtain ⟨L,h₁,h₂,h₃⟩ := h w u v
  exact ⟨L,h₂,h₃,h₁⟩

theorem FreeCorners.ne (h : FreeCorners a b c) : a ≠ b := by
  obtain ⟨L,h₁,h₂,_⟩ := h 0 1 0
  rintro rfl; linarith

theorem FreeCorners.outside (h : FreeCorners a b c) : c ∉ side a b := by
  obtain ⟨L,ha,hb,hc⟩ := h 0 0 1
  rw [side,segment_eq_image_lineMap]
  rintro ⟨u,_,e⟩
  have eq := congrArg L e
  simp [apply_lineMap,ha,hb,hc] at eq

theorem FreeCorners.corner (h : FreeCorners a b c) {x : Plane} (hx : x ∈ side a c)
    (hy : x ∈ side c b) : x = c := by
  obtain ⟨L,ha,hb,hc⟩ := h 1 0 0
  rw [side,segment_eq_image_lineMap] at hx hy
  obtain ⟨u,_,rfl⟩ := hx
  obtain ⟨v,_,eq⟩ := hy
  have e := congrArg L eq
  simp only [apply_lineMap,ha,hb,hc,lineMap_apply_ring,mul_zero,mul_one,add_zero] at e
  rw [show u = 1 by linarith,lineMap_apply_one]

theorem FreeCorners.cut (h : FreeCorners a b c) (hm : m ∈ openSegment ℚ a b) : FreeCorners a m c := by
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t,ht,rfl⟩ := hm
  intro u v w
  obtain ⟨L,ha,hb,hc⟩ := h u ((v-(1-t)*u)/t) w
  refine ⟨L,ha,?_,hc⟩
  rw [apply_lineMap,ha,hb,lineMap_apply_ring]
  field_simp [ht.1.ne']
  ring

structure Panel (O : Set Point) where
  domain : Set Plane
  convex : Convex ℚ domain
  f : Plane → Point
  pieces : PiecewiseOn f domain
  inj : InjOn f domain
  clear : Disjoint (f '' domain) O

namespace Panel
variable {O : Set Point} (P : Panel O)

def edge (a b : Plane) : Set Point := P.f '' side a b

theorem edge_comm (a b : Plane) : P.edge b a = P.edge a b := by simp only [edge,side,segment_symm ℚ b a]

theorem edge_split (h : a ≠ b) (hm : m ∈ openSegment ℚ a b) :
    P.edge a m ∪ P.edge m b = P.edge a b := by
  rw [edge,edge,← image_union,(segment_cut h hm).2.2.1,edge]

theorem edge_mem {x : Plane} (hx : x ∈ P.domain) (ha : a ∈ P.domain) (hb : b ∈ P.domain) :
    P.f x ∈ P.edge a b ↔ x ∈ side a b := by
  refine ⟨?_,fun h => mem_image_of_mem _ h⟩
  rintro ⟨y,hy,eq⟩
  exact P.inj (P.convex.segment_subset ha hb hy) hx eq ▸ hy

theorem arc (ha : a ∈ P.domain) (hb : b ∈ P.domain) (hne : a ≠ b) :
    Arc (P.f a) (P.f b) (P.edge a b) := by
  apply P.pieces.segment_induction P.convex
    (fun a b => a ∈ P.domain → b ∈ P.domain → a ≠ b → Arc (P.f a) (P.f b) (P.edge a b))
    _ _ a ha b hb ha hb hne
  · intro a b sub A eq _ _ h
    have ha := left_mem_segment ℚ a b
    have hb := right_mem_segment ℚ a b
    have ne := fun e => h (P.inj (sub ha) (sub hb) e)
    rw [edge,image_congr eq,image_segment,← eq ha,← eq hb]
    exact Arc.edge ne
  · intro a b m hm left right ha hb h
    obtain ⟨l,r,_,meet⟩ := segment_cut h hm
    rw [← P.edge_split h hm]
    have hm' := P.convex.segment_subset ha hb (openSegment_subset_segment ℚ _ _ hm)
    apply (left ha hm' l).join (right hm' hb r)
    rintro x ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
    have e := P.inj (P.convex.segment_subset hm' hb hz) (P.convex.segment_subset ha hm' hy) eq
    exact congrArg P.f (meet y hy (e ▸ hz))

def Attached (R : Set Point) (a b c : Plane) :=
  ∀ x ∈ tri a b c, P.f x ∈ R → x = a ∨ x = b

def Sweeps (a b c : Plane) :=
  ∀ R : Set Point, Arc (P.f b) (P.f a) R → P.Attached R a b c →
    reach O (R ∪ P.edge a b) = reach O (R ∪ P.edge a c ∪ P.edge c b)

theorem Sweeps.swap {P : Panel O} (h : P.Sweeps a b c) : P.Sweeps b a c := by
  intro R hR att
  have H := h R hR.symm (fun x hx hr => (att x
    (by simpa only [tri,insert_comm b a] using hx) hr).symm)
  rw [P.edge_comm a b,P.edge_comm c b,P.edge_comm a c]
  simpa only [union_assoc,union_left_comm,union_comm] using H

theorem sweep_affine (ha : a ∈ P.domain) (hb : b ∈ P.domain) (hc : c ∈ P.domain)
    (hi : FreeCorners a b c) (A : Plane →ᵃ[ℚ] Point) (he : EqOn P.f A (tri a b c)) :
    P.Sweeps a b c := by
  let D := tri a b c
  obtain ⟨va,vb,vc⟩ := vertices_mem a b c
  have sub : D ⊆ P.domain := tri_subset P.convex ha hb hc
  have cs : Convex ℚ D := convex_convexHull ..
  have es {x y : Plane} (hx : x ∈ D) (hy : y ∈ D) :
      P.edge x y = segment ℚ (P.f x) (P.f y) := by
    rw [edge,image_congr (he.mono (cs.segment_subset hx hy)),image_segment,← he hx,← he hy]
  have dmap : P.f '' D = convexHull ℚ ({P.f a, P.f b, P.f c} : Set Point) := by
    rw [image_congr he,A.image_convexHull]
    simp only [image_insert_eq,image_singleton,he va,he vb,he vc]
  have hind : AffineIndependent ℚ ![P.f a,P.f b,P.f c] := by
    apply affineIndependent_iff_not_collinear_set.mpr
    intro hcol
    rcases hcol.wbtw_or_wbtw_or_wbtw with h|h|h
    · have hmem := mem_segment_iff_wbtw.mpr h
      rw [← es va vc,P.edge_mem hb ha hc] at hmem
      exact hi.swap.rot.outside hmem
    · have hmem := mem_segment_iff_wbtw.mpr h
      rw [← es vb va,P.edge_mem hc hb ha] at hmem
      exact hi.swap.outside hmem
    · have hmem := mem_segment_iff_wbtw.mpr h
      rw [← es vc vb,P.edge_mem ha hc hb] at hmem
      exact hi.rot.swap.outside hmem
  intro R hR att
  have attach {x y : Plane} (hx : x ∈ D) (hy : y ∈ D) {z : Point} (hz : z ∈ P.edge x y)
      (hr : z ∈ R) : z = P.f a ∨ z = P.f b := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (att w (cs.segment_subset hx hy hw) hr).imp (congrArg P.f) (congrArg P.f)
  have corner : ∀ z ∈ P.edge a c, z ∈ P.edge c b → z = P.f c := by
    rintro z ⟨x,hx,rfl⟩ hm
    have hxD := cs.segment_subset va vc hx
    exact congrArg P.f (hi.corner hx ((P.edge_mem (sub hxD) hc hb).mp hm))
  have arc₁ := P.arc ha hb hi.ne
  have arc₂ := (P.arc ha hc hi.rot.rot.ne.symm).join (P.arc hc hb hi.rot.ne.symm) corner
  obtain ⟨p,hp,lp⟩ := hR.close arc₁ (fun _ hr hs => (attach va vb hs hr).symm)
  obtain ⟨q,hq,lq⟩ := hR.close arc₂ (fun _ hr hs => hs.elim
    (fun h => (attach va vc h hr).symm) (fun h => (attach vc vb h hr).symm))
  rw [← union_assoc] at lq
  rw [← lp,← lq]
  apply reach_step hp hq
  right; left
  obtain ⟨es',_,rest⟩ := hR.1
  refine ⟨P.f a,P.f b,P.f c,es',hind,dmap ▸ P.clear.mono_left (image_mono sub),?_,?_,?_⟩
  · rintro z ⟨hz,hd⟩
    rw [← dmap] at hd
    obtain ⟨x,hx,rfl⟩ := hd
    exact (att x hx (rest.trace ▸ hz)).imp (congrArg P.f) (congrArg P.f)
  · rwa [rest.trace,← es va vb]
  · rwa [rest.trace,← es va vc,← es vc vb]

end Panel
end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
