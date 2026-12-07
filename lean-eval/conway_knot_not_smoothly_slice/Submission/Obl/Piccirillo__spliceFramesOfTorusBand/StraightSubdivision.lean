-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at 46ac5bf,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/StraightSubdivision.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerMovie

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.StraightSubdivision

open Set AffineMap Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures

private theorem realInterval {u v : ℚ} (lt : u < v) :
    lineMap u v '' Ico (0 : ℚ) 1 = Ico u v := by
  ext w
  constructor
  · rintro ⟨s,hs,rfl⟩
    rw [lineMap_apply_ring]
    exact ⟨by nlinarith only [mul_nonneg hs.1 (sub_nonneg.mpr lt.le)],
      by nlinarith only [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr lt)]⟩
  · intro hw
    refine ⟨(w-u)/(v-u), ⟨div_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr lt.le),
      (div_lt_one (sub_pos.mpr lt)).mpr (by linarith [hw.2])⟩, ?_⟩
    rw [lineMap_apply_ring]
    field_simp
    ring

private theorem mappedHalf (a b : Point) {u v : ℚ} (lt : u < v) :
    half (lineMap a b u,lineMap a b v) = lineMap a b '' Ico u v := by
  rw [← realInterval lt,image_image]
  apply image_congr
  intro t _
  exact ((lineMap a b).apply_lineMap u v t).symm

/-- Splitting a directed segment in its strict interior partitions its half-open
edge. Consequently the two cyclic lists are simple simultaneously. -/
private theorem insert_straight {a b : Point} {t : ℚ} (ab : a ≠ b) (ht : t ∈ Ioo 0 1)
    (tail : List Point) (hn : tail ≠ []) :
    Section (a::b::tail) (a::lineMap a b t::b::tail) := by
  let c := lineMap a b t
  let rest := (b::tail).zip (tail++[a])
  have short : edges (a::b::tail) = (a,b)::rest := by simp [edges_zip,rest,List.rotate_cons_succ]
  have long : edges (a::c::b::tail) = (a,c)::(c,b)::rest := by simp [edges_zip,rest,List.rotate_cons_succ]
  have inj := lineMap_injective ℚ ab
  have ac : a ≠ c := by simpa [c] using (inj.ne ht.1.ne)
  have cb : c ≠ b := by simpa [c] using (inj.ne ht.2.ne)
  have left : half (a,c) = lineMap a b '' Ico 0 t := by simpa [c] using mappedHalf a b ht.1
  have right : half (c,b) = lineMap a b '' Ico t 1 := by simpa [c] using mappedHalf a b ht.2
  have sep : Disjoint (half (a,c)) (half (c,b)) := by
    rw [left,right,Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact hu.2.not_ge ((inj eq) ▸ hv.1)
  have split : half (a,b) = half (a,c) ∪ half (c,b) := by
    rw [left,right,← image_union, Ico_union_Ico_eq_Ico ht.1.le ht.2.le]
    rfl
  have splitClosed : segment ℚ a b = segment ℚ a c ∪ segment ℚ c b := by
    have I : segment ℚ 0 (1:ℚ) = segment ℚ 0 t ∪ segment ℚ t 1 := by
      rw [segment_eq_Icc (by norm_num : (0:ℚ) ≤ 1), segment_eq_Icc ht.1.le,
        segment_eq_Icc ht.2.le,Icc_union_Icc_eq_Icc ht.1.le ht.2.le]
    have E := congrArg (fun s : Set ℚ => lineMap a b '' s) I
    simpa only [image_union,image_segment,lineMap_apply_zero,lineMap_apply_one,c] using E
  have hloc : locus (a::b::tail) = locus (a::c::b::tail) := by
    rw [locus,locus,short,long,carrier_cons,carrier_cons,carrier_cons,splitClosed,union_assoc]
  have simple : Simple (a::b::tail) ↔ Simple (a::c::b::tail) := by
    rw [simple_edges,simple_edges,short,long]
    simp only [List.length_cons,List.pairwise_cons,List.mem_cons,forall_eq_or_imp,
      true_and,sep,split,Set.disjoint_union_left]
    have hlen : 0 < tail.length := List.length_pos_iff.mpr hn
    aesop (add safe (by omega))
  exact ⟨fun h => ⟨.single ⟨Or.inl hloc,simple.mp h⟩,simple.mp h⟩,
    fun h => ⟨.single ⟨Or.inl hloc.symm,simple.mpr h⟩,simple.mpr h⟩⟩

private def interior (a c b : Vertex) : Bool :=
  (List.finRange 3).any fun i =>
    let t := (c.point i-a.point i)/(b.point i-a.point i)
    decide (a.point i ≠ b.point i ∧ t ∈ Ioo (0:ℚ) 1 ∧
      (1-t) • a.point + t • b.point = c.point)

private theorem interior_sound {a c b : Vertex} (h : interior a c b = true) :
    a.point ≠ b.point ∧ ∃ t ∈ Ioo (0:ℚ) 1, lineMap a.point b.point t = c.point := by
  obtain ⟨i,_,h⟩ := List.any_eq_true.mp h
  obtain ⟨ne,ht,eq⟩ := of_decide_eq_true h
  exact ⟨fun p => ne (congrFun p i),_,ht,by simpa only [lineMap_apply_module] using eq⟩

private def one : Change → List Vertex → Bool
  | .rotate _, _ => true
  | .insert c, a::b::tail => !tail.isEmpty && interior a c b
  | _, _ => false

private theorem one_sound {e : Change} {p : List Vertex} (h : one e p = true) :
    Section (p.map Vertex.point) ((e.apply p).map Vertex.point) := by
  cases e with
  | rotate n => simpa [Change.apply,List.map_rotate] using section_rotate (p.map Vertex.point) n
  | erase => contradiction
  | insert c =>
    obtain _ | ⟨a,_ | ⟨b,tail⟩⟩ := p <;> try contradiction
    obtain ⟨length,mid⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ne,t,ht,eq⟩ := interior_sound mid
    simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff] at length
    simpa only [Change.apply,List.map_cons,eq] using
      insert_straight ne ht (tail.map Vertex.point) (by simpa using length)

def check (p : List Vertex) : List Change → Bool
  | [] => true
  | e::es => one e p && check (e.apply p) es

theorem section_of_check {p : List Vertex} {edits : List Change} (h : check p edits = true) :
    Section (p.map Vertex.point) ((run p edits).map Vertex.point) := by
  induction edits generalizing p with
  | nil => exact Section.id _
  | cons e es ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
    exact (one_sound first).comp (ih rest)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.StraightSubdivision
