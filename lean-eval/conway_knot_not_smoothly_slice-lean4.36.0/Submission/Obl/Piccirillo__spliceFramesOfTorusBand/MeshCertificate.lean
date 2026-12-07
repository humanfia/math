-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/MeshCertificate.lean (mesh motion from o148/x0353 at 5a09484).
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Table
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Coherence
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate

open Set Static Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__adjustAcrossPolygonCollar (reach)

/-- Homogeneous coordinates for a point of the overlay in one original ear
triangle. The nonnegative weights are stored before normalization. -/
def bary (a b c : Vertex) (u v w : ℕ) : Vertex :=
  let da := a.predDen + 1
  let db := b.predDen + 1
  let dc := c.predDen + 1
  let i : ℤ := (u*db*dc : ℕ)
  let j : ℤ := (v*da*dc : ℕ)
  let k : ℤ := (w*da*db : ℕ)
  ⟨⟨i*a.x+j*b.x+k*c.x,i*a.y+j*b.y+k*c.y,0⟩,(u+v+w)*da*db*dc-1⟩

def xy (p : ℕ → Vertex) (i : ℕ) : Plane := ((p i).point 0,(p i).point 1)

private def positive (a b c : Vertex) : Bool :=
  let u := dif b a
  let v := dif c a
  decide (u.y*v.x < u.x*v.y)

private theorem area_positive {a b c : Vertex} (h : positive a b c = true) :
    0 < area (a.point 0,a.point 1) (b.point 0,b.point 1) (c.point 0,c.point 1) := by
  have H : (dif b a).y*(dif c a).x < (dif b a).x*(dif c a).y := of_decide_eq_true h
  have H' : (((dif b a).y:ℚ)*((dif c a).x:ℚ)) < ((dif b a).x:ℚ)*((dif c a).y:ℚ) := by
    exact_mod_cast H
  change 0 < ((b.x:ℚ)/b.den - (a.x:ℚ)/a.den)*((c.y:ℚ)/c.den-(a.y:ℚ)/a.den) -
    ((b.y:ℚ)/b.den-(a.y:ℚ)/a.den)*((c.x:ℚ)/c.den-(a.x:ℚ)/a.den)
  have da : (0:ℚ) < a.den := by exact_mod_cast a.den_pos
  have db : (0:ℚ) < b.den := by exact_mod_cast b.den_pos
  have dc : (0:ℚ) < c.den := by exact_mod_cast c.den_pos
  dsimp only [dif] at H'
  push_cast at H'
  field_simp
  nlinarith only [H']

def window : Window := ⟨-3,3,-3,3⟩

private def inner (v : Vertex) : Bool :=
  decide (-3*v.den < v.x ∧ v.x < 3*v.den ∧ -3*v.den < v.y ∧ v.y < 3*v.den)

private theorem inner_mem {v : Vertex} (h : inner v = true) :
    (v.point 0,v.point 1) ∈ window.inside := by
  have ⟨l,r,b,t⟩ : -3*v.den < v.x ∧ v.x < 3*v.den ∧ -3*v.den < v.y ∧ v.y < 3*v.den :=
    of_decide_eq_true h
  have pos : (0:ℚ) < v.den := by exact_mod_cast v.den_pos
  change (-3 < (v.x:ℚ)/v.den ∧ (v.x:ℚ)/v.den < 3) ∧ (-3 < (v.y:ℚ)/v.den ∧ (v.y:ℚ)/v.den < 3)
  simp only [lt_div_iff₀ pos,div_lt_iff₀ pos]
  exact_mod_cast And.intro (And.intro l r) (And.intro b t)

def test (p q : ℕ → Vertex) (f : Face) : Bool :=
  positive (p f.a) (p f.b) (p f.c) && positive (q f.a) (q f.b) (q f.c) &&
    (f.ids.all (fun i => decide (p i = q i)) || f.ids.all (fun i => inner (p i) && inner (q i)))

abbrev Rim := List (ℕ × ℕ)

abbrev CancelsInternal (es rim : Rim) := (es ++ rim.map Prod.swap).Perm (es.map Prod.swap ++ rim)


/-- A subtable keeps its exposed directed edges, so the cancellation check can
be performed in small pieces. -/
structure Patch (p q : ℕ → Vertex) where
  faces : List Face
  rim : Rim
  boundary : BalancedBoundary faces rim
  valid : ∀ f ∈ faces, test p q f = true

theorem Patch.areas {p q} (P : Patch p q) {f} (hf : f ∈ P.faces) :
    0 < area (xy p f.a) (xy p f.b) (xy p f.c) ∧
    0 < area (xy q f.a) (xy q f.b) (xy q f.c) := by
  have good := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp (P.valid f hf)).1))
  exact ⟨area_positive good.1,area_positive good.2⟩

def leaf {p q} (fs : List Face) (rim : Rim)
    (b : CancelsInternal (fs.flatMap Face.edges) rim) (v : fs.all (test p q) = true) :
    Patch p q := ⟨fs,rim,b,List.all_eq_true.mp v⟩

def join {p q} (A B : Patch p q) (rim : Rim) (h : CancelsInternal (A.rim++B.rim) rim) :
    Patch p q where
  faces := A.faces ++ B.faces
  rim := rim
  boundary := by
    apply List.perm_iff_count.mpr
    intro i
    have a := List.perm_iff_count.mp A.boundary i
    have b := List.perm_iff_count.mp B.boundary i
    have c := List.perm_iff_count.mp h i
    simp only [List.flatMap_append,List.map_append,List.count_append] at *
    omega
  valid := fun f hf => (List.mem_append.mp hf).elim (A.valid f) (B.valid f)

def lifted (p : ℕ → Vertex) (v : ℕ × ℤ) : Point := ![(xy p v.1).1,(xy p v.1).2,(v.2:ℚ)]

/-- Give a mesh vertex the integer height indicated by a knot encounter. -/
def withHeight (p : ℕ → Vertex) (v : ℕ × ℤ) : Vertex :=
  let a := p v.1
  ⟨⟨a.x, a.y, v.2 * a.den⟩, a.predDen⟩

theorem lifted_list_eq {p : ℕ → Vertex} {c : List (ℕ × ℤ)} {vs : List Vertex}
    (h : c.map (withHeight p) = vs) : c.map (lifted p) = vs.map Vertex.point := by
  subst vs
  rw [List.map_map]
  apply List.map_congr_left
  intro v _
  funext j
  fin_cases j
  · rfl
  · rfl
  · change (v.2 : ℚ) = ((v.2 * (p v.1).den : ℤ) : ℚ) / (p v.1).den
    rw [Int.cast_mul, mul_div_cancel_right₀]
    exact_mod_cast (p v.1).den_pos.ne'

private theorem map_segment {fs : List Face} {p q : ℕ → Vertex} (reg : RegularFaces (xy p) fs)
    (coh : Coherent fs (xy p) (xy q)) {f : Face} (hf : f ∈ fs) {a b : ℕ × ℤ}
    (ha : a.1 ∈ f.ids) (hb : b.1 ∈ f.ids) :
    liftChart (chartMap fs (xy p) (xy q)) '' segment ℚ (lifted p a) (lifted p b) =
      segment ℚ (lifted q a) (lifted q b) := by
  rw [segment_eq_image_lineMap,segment_eq_image_lineMap,image_image]
  apply image_congr
  intro t ht
  have hproj : projectXY (AffineMap.lineMap (lifted p a) (lifted p b) t) =
      AffineMap.lineMap (xy p a.1) (xy p b.1) t := projectXY.toAffineMap.apply_lineMap ..
  have hm := (convex_convexHull ℚ (f.corners (xy p))).segment_subset
    (f.mem_region _ ha) (f.mem_region _ hb) (lineMap_mem_segment ℚ _ _ ht)
  have evalC := chartMap_on coh hf hm
  rw [AffineMap.apply_lineMap,Face.chart_at reg (xy q) hf ha,Face.chart_at reg (xy q) hf hb] at evalC
  rw [lift_apply,hproj,evalC]
  ext i
  fin_cases i <;> rfl

private theorem map_locus {fs : List Face} {p q : ℕ → Vertex} (reg : RegularFaces (xy p) fs)
    (coh : Coherent fs (xy p) (xy q)) (k : List (ℕ × ℤ))
    (matched : ∀ e ∈ k.zip (k.rotate 1), ∃ f ∈ fs, e.1.1 ∈ f.ids ∧ e.2.1 ∈ f.ids) :
    liftChart (chartMap fs (xy p) (xy q)) '' locus (k.map (lifted p)) = locus (k.map (lifted q)) := by
  have es (s : ℕ → Vertex) : edges (k.map (lifted s)) =
      (k.zip (k.rotate 1)).map (Prod.map (lifted s) (lifted s)) := by
    delta edges
    simp only [← List.map_rotate,List.zip_map]
  have L (s : ℕ → Vertex) : locus (k.map (lifted s)) =
      ⋃ e ∈ k.zip (k.rotate 1), segment ℚ (lifted s e.1) (lifted s e.2) := by
    ext x
    simp [locus,es,carrier]
  rw [L,L,image_iUnion]
  apply iUnion_congr
  intro e
  rw [image_iUnion]
  apply iUnion_congr
  intro he
  obtain ⟨f,hf,ha,hb⟩ := matched _ he
  exact map_segment reg coh hf ha hb

/-- Witness for the mesh face containing each consecutive pair of knot vertices. -/
def edgeTests (fs : List Face) : List ((ℕ × ℤ) × (ℕ × ℤ)) → List ℕ → Bool
  | [], [] => true
  | (u,v)::es, n::ns =>
    (fs[n]?).any (fun f => f.ids.contains u.1 && f.ids.contains v.1) && edgeTests fs es ns
  | _, _ => false

theorem edgeTests_sound {fs : List Face} {es ns} (h : edgeTests fs es ns = true) :
    ∀ e ∈ es, ∃ f ∈ fs, e.1.1 ∈ f.ids ∧ e.2.1 ∈ f.ids := by
  induction es generalizing ns with
  | nil => simp
  | cons e es ih =>
    obtain _|⟨n,ns⟩ := ns
    · contradiction
    obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · cases hg : fs[n]? with
      | none => simp [hg] at h
      | some f =>
        exact ⟨f,List.mem_of_getElem? hg,by simpa [hg] using h⟩
    · exact ih ht u hu

def squareCorners (p : ℕ → Vertex) (a b c d : ℕ) : Prop :=
  xy p a = (-3,-3) ∧ xy p b = (3,-3) ∧ xy p c = (3,3) ∧ xy p d = (-3,3)

theorem square_bound {p a b c d} (h : squareCorners p a b c d) (z : Plane) :
    Degree.score (xy p) z (squareRim a b c d) ≤ 1 := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  simp only [Degree.score,squareRim,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,ha,hb,hc,hd,Degree.edge,Degree.hit]
  split_ifs <;> grind

set_option maxHeartbeats 600000 in
theorem path {p q : ℕ → Vertex} (P : Patch p q) {a b c d}
    (rim : P.rim = squareRim a b c d) (pbox : squareCorners p a b c d)
    (qbox : squareCorners q a b c d) (k : List (ℕ × ℤ)) (ns : List ℕ)
    (checks : edgeTests P.faces (k.zip (k.rotate 1)) ns = true)
    (hp : Simple (k.map (lifted p))) (hq : Simple (k.map (lifted q))) :
    Relation.ReflTransGen (fun u w => IsotopyStep u w ∅ ∧ Simple w)
      (k.map (lifted p)) (k.map (lifted q)) := by
  have facts (f) (hf : f ∈ P.faces) := P.valid f hf
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,decide_eq_true_eq] at facts
  have pp (f) (hf : f ∈ P.faces) : 0 < area (xy p f.a) (xy p f.b) (xy p f.c) := area_positive (facts f hf).1.1
  have pq (f) (hf : f ∈ P.faces) : 0 < area (xy q f.a) (xy q f.b) (xy q f.c) := area_positive (facts f hf).1.2
  have rp : RegularFaces (xy p) P.faces := fun f hf => (pp f hf).ne'
  have rq : RegularFaces (xy q) P.faces := fun f hf => (pq f hf).ne'
  have border : FixedBorder window P.faces (xy p) (xy q) ∧ FixedBorder window P.faces (xy q) (xy p) := by
    constructor <;> intro f hf
    · exact (facts f hf).2.imp (fun h i hi => congrArg (fun v : Vertex => (v.point 0,v.point 1)) (h _ hi))
        (fun h i hi => inner_mem (h i hi).1)
    · exact (facts f hf).2.imp (fun h i hi => congrArg (fun v : Vertex => (v.point 0,v.point 1)) (h _ hi).symm)
        (fun h i hi => inner_mem (h i hi).2)
  have bd : BalancedBoundary P.faces (squareRim a b c d) := rim ▸ P.boundary
  have fixed (e) (he : e ∈ squareRim a b c d) : xy p e.1 = xy q e.1 ∧ xy p e.2 = xy q e.2 := by
    obtain ⟨pa,pb,pc,pd⟩ := pbox
    obtain ⟨qa,qb,qc,qd⟩ := qbox
    simp only [squareRim,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp only [pa,pb,pc,pd,qa,qb,qc,qd,and_self]
  have cp := Degree.coherent bd pp fixed (square_bound pbox)
  have cq := Degree.coherent bd pq (fun e he => ⟨(fixed e he).1.symm,(fixed e he).2.symm⟩) (square_bound qbox)
  obtain ⟨pa,pb,pc,pd⟩ := pbox
  have cover : ∀ x ∈ window.inside, ∃ f ∈ P.faces, x ∈ f.region (xy p) := fun x hx =>
    covered_rectangle bd pa pb pc pd ⟨hx.1.1.le,hx.1.2⟩ ⟨hx.2.1.le,hx.2.2⟩
  have H := meshReach rp rq cp cq border.1 border.2 cover hp
  rw [map_locus rp cp k (edgeTests_sound checks)] at H
  have start : k.map (lifted p) ∈ reach ∅ (locus (k.map (lifted p))) := ⟨_,.refl,hp,rfl⟩
  obtain ⟨s,m,_,eq⟩ := H ▸ start
  exact m.tail ⟨Or.inl eq,hq⟩

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate
