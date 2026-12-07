-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/IntegerMovie.lean.
-- Adapted from o132/x0289, commit 878a6ad.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerGeometry

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Set AffineMap Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures

abbrev Ordinary := Relation.ReflTransGen (fun p q => IsotopyStep p q ∅ ∧ Simple q)

/-- A section records both directions so a shortening can be used at either end. -/
def Section (p q : Loop) : Prop :=
  (Simple p → Ordinary p q ∧ Simple q) ∧ (Simple q → Ordinary q p ∧ Simple p)

theorem Section.id (p : Loop) : Section p p := ⟨fun h => ⟨.refl,h⟩,fun h => ⟨.refl,h⟩⟩

theorem Section.comp {p q r : Loop} (f : Section p q) (g : Section q r) : Section p r := by
  constructor
  · intro h
    obtain ⟨pq,hq⟩ := f.1 h
    obtain ⟨qr,hr⟩ := g.1 hq
    exact ⟨pq.trans qr,hr⟩
  · intro h
    obtain ⟨rq,hq⟩ := g.2 h
    obtain ⟨qp,hp⟩ := f.2 hq
    exact ⟨rq.trans qp,hp⟩

private theorem section_of_perm {p q : Loop} (hlen : p.length = q.length)
    (h : (edges p).Perm (edges q)) : Section p q := by
  have one {p q : Loop} (hl : p.length = q.length) (h : (edges p).Perm (edges q)) :
      Simple p → Ordinary p q ∧ Simple q := by
    intro hp
    obtain ⟨len,reg,pairs⟩ := simple_edges.mp hp
    have hq := (simple_edges (p := q)).mpr ⟨hl ▸ len,fun e he => reg e (h.mem_iff.mpr he),
      h.pairwise pairs (fun hd => hd.symm)⟩
    exact ⟨.single ⟨Or.inl (carrier_perm h),hq⟩,hq⟩
  exact ⟨one hlen h,one hlen.symm h.symm⟩

theorem edges_zip (p : Loop) : edges p = p.zip (p.rotate 1) := rfl

theorem section_rotate (p : Loop) (i : ℕ) : Section p (p.rotate i) := by
  apply section_of_perm (by simp)
  have h := List.zipWith_rotate_distrib Prod.mk p (p.rotate 1) i (by simp)
  simp only [List.rotate_rotate,Nat.add_comm 1 i] at h
  simpa [edges_zip,List.zip_eq_zipWith,List.rotate_rotate,←h] using ((edges p).rotate_perm i).symm

private theorem step_symm {p q : Loop} (h : IsotopyStep p q ∅) : IsotopyStep q p ∅ :=
  h.elim (fun eq => Or.inl eq.symm) (fun exp => Or.inr exp.symm)

theorem ear_section {short long : Loop} {a c b : Point} {rest : List Edge}
    (len : 3 ≤ short.length) (len' : 3 ≤ long.length)
    (es : (edges short).Perm ((a,b)::rest)) (el : (edges long).Perm ((a,c)::(c,b)::rest))
    (L : Height) (hac : L a < L c) (hcb : L c < L b)
    (clear : ∀ e ∈ rest, ∀ t ∈ Icc (0:ℚ) 1,
      lineMap e.1 e.2 t ∈ convexHull ℚ ({a,b,c} : Set Point) →
      (t = 0 ∧ e.1 = b) ∨ (t = 1 ∧ e.2 = a)) :
    Section short long := by
  have forward := fun hp => insert_triangle hp len' es el L hac hcb clear (disjoint_empty _)
  refine ⟨fun hp => ⟨.single ⟨(forward hp).1,(forward hp).2.1⟩,(forward hp).2.1⟩,?_⟩
  intro hl
  obtain ⟨_,reg,pairs⟩ := simple_edges.mp hl
  have hab := hac.trans hcb
  have hs : Simple short := by
    apply simple_edges.mpr
    refine ⟨len,fun e he => ?_,es.symm.pairwise (List.pairwise_cons.mpr ⟨?_,?_⟩)
      (fun h => h.symm)⟩
    · rcases List.mem_cons.mp (es.mem_iff.mp he) with he | he
      · cases he
        exact ne_of_apply_ne L hab.ne
      · exact reg e (el.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
    · intro e he
      apply Set.disjoint_left.mpr
      rintro x hx ⟨t,ht,hx'⟩
      have sub : segment ℚ a b ⊆ convexHull ℚ ({a,b,c} : Set Point) :=
        (convex_convexHull ..).segment_subset (subset_convexHull ℚ _ (by simp))
          (subset_convexHull ℚ _ (by simp))
      have ha : half (a,b) ⊆ segment ℚ a b := by
        rw [segment_eq_image_lineMap]
        exact image_mono Ico_subset_Icc_self
      rcases clear e he t ⟨ht.1,ht.2.le⟩ (hx'.symm ▸ sub (ha hx)) with ⟨rfl,eq⟩ | ⟨eq,_⟩
      · simp only [lineMap_apply_zero] at hx'
        exact (height_half hab hx).2.ne (congrArg L (hx'.symm.trans eq))
      · exact ht.2.ne eq
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (el.pairwise pairs
        (fun h => h.symm))).2).2
  exact ⟨.single ⟨step_symm (forward hs).1,hs⟩,hs⟩

def earTest (a c b : Vertex) (tail : List Vertex) : Bool :=
  let axis := middleAxis a c b
  !tail.isEmpty && decide (delta axis a c < 0 ∧ delta axis c b < 0) &&
    ((b::tail).zip (tail++[a])).all (fun e => faceClear a c b e.1 e.2)

theorem earTest_sound {a c b tail} (h : earTest a c b tail = true) :
    Section ((a::b::tail).map Vertex.point) ((a::c::b::tail).map Vertex.point) := by
  simp only [earTest,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,List.all_eq_true] at h
  let rest := (b::tail).zip (tail++[a])
  let castEdge := Prod.map Vertex.point Vertex.point
  have hrest : rest.map castEdge =
      (b.point::tail.map Vertex.point).zip (tail.map Vertex.point++[a.point]) := by
    have mapped (l r : List Vertex) : (l.zip r).map castEdge =
        (l.map Vertex.point).zip (r.map Vertex.point) := by
      induction l generalizing r with
      | nil => simp
      | cons x xs ih => cases r <;> simp [castEdge,ih,Prod.map]
    simp [rest,mapped]
  apply ear_section (a := a.point) (b := b.point) (c := c.point) (rest := rest.map castEdge) (L := (middleAxis a c b).height)
  · cases tail <;> simp_all
  · simp
  · rw [hrest]
    simp [edges_zip,List.rotate_cons_succ]
  · rw [hrest]
    simp [edges_zip,List.rotate_cons_succ]
  · change (((middleAxis a c b).form a.point : ℚ) : ℝ) < _
    exact (Rat.cast_lt (K := ℝ)).mpr ((neg_delta ..).mp h.1.2.1)
  · change (((middleAxis a c b).form c.point : ℚ) : ℝ) < _
    exact (Rat.cast_lt (K := ℝ)).mpr ((neg_delta ..).mp h.1.2.2)
  · intro e he t ht hm
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact faceClear_sound (h.2 f hf) ht hm

inductive Change
  | rotate (n : ℕ)
  | insert (p : Vertex)
  | erase
  deriving Inhabited

def Change.apply : Change → List Vertex → List Vertex
  | .rotate n, p => p.rotate n
  | .insert c, a::p => a::c::p
  | .erase, a::_::p => a::p
  | _, p => p

def Change.test : Change → List Vertex → Bool
  | .rotate _, _ => true
  | .insert c, a::b::tail => earTest a c b tail
  | .erase, a::c::b::tail => earTest a c b tail
  | _, _ => false

theorem Change.sound {e : Change} {p : List Vertex} (h : e.test p = true) :
    Section (p.map Vertex.point) ((e.apply p).map Vertex.point) := by
  cases e with
  | rotate i => simpa [Change.apply,List.map_rotate] using section_rotate (p.map Vertex.point) i
  | insert c =>
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := p <;> simp_all only [test,Bool.false_eq_true]
    exact earTest_sound h
  | erase =>
    obtain _ | ⟨a,_ | ⟨c,_ | ⟨b,tail⟩⟩⟩ := p <;> simp_all only [test,Bool.false_eq_true]
    exact ⟨(earTest_sound h).2,(earTest_sound h).1⟩

def run (p : List Vertex) : List Change → List Vertex
  | [] => p
  | e::es => run (e.apply p) es

def checked (p : List Vertex) : List Change → Bool
  | [] => true
  | e::es => e.test p && checked (e.apply p) es

theorem checked_section {p : List Vertex} {es : List Change} (h : checked p es = true) :
    Section (p.map Vertex.point) ((run p es).map Vertex.point) := by
  induction es generalizing p with
  | nil => exact Section.id _
  | cons e es ih =>
    simp only [checked,Bool.and_eq_true] at h
    exact (Change.sound h.1).comp (ih h.2)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
