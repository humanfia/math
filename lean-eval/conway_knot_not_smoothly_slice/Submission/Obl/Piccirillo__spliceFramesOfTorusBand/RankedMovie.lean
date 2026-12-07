-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/RankedMovie.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.HintedMovie

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.RankedMovie

private theorem coord_repr (a : Vertex) (i : Fin 3) :
    a.point i = (numerator a i : ℚ) / a.den := by fin_cases i <;> rfl

private theorem diff_lt (i : Fin 3) (a b : Vertex) :
    difference i a b < 0 ↔ a.point i < b.point i := by
  rw [coord_repr,coord_repr,div_lt_div_iff₀ (by exact_mod_cast a.den_pos)
    (by exact_mod_cast b.den_pos),difference,sub_neg]
  norm_cast

private theorem diff_eq (i : Fin 3) (a b : Vertex) :
    difference i a b = 0 ↔ a.point i = b.point i := by
  rw [coord_repr,coord_repr,div_eq_div_iff (by exact_mod_cast a.den_pos.ne')
    (by exact_mod_cast b.den_pos.ne'),difference,sub_eq_zero]
  norm_cast

private theorem Axis.increasing {i : Fin 3} (a : Axis i) {j k : ℕ} (h : j < k) (hk : k < a.size) :
    (a.data.get j).point i < (a.data.get k).point i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have step := (diff_lt i ..).mp (a.ordered ⟨k, by omega⟩)
    change (a.data.get k).point i < (a.data.get (k + 1)).point i at step
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (ih h (by omega)).trans step
    · exact step

variable {C : Chart}

private theorem coord_lt (i : Fin 3) {a b : Mark C} (h : a.val.rank i < b.val.rank i) :
    a.vertex.point i < b.vertex.point i := by
  obtain ⟨_,ha⟩ := a.property i
  obtain ⟨lt,hb⟩ := b.property i
  exact (diff_eq i .. |>.mp ha) ▸ ((diff_eq i .. |>.mp hb) ▸ (C i).increasing h lt)

private theorem miss_axis {a c b p q : Mark C} (i : Fin 3)
    (h : (span (a.val.rank i) (c.val.rank i) (b.val.rank i)).misses
      (p.val.rank i) (q.val.rank i) = true) : faceClear a.vertex c.vertex b.vertex p.vertex q.vertex = true := by
  apply faceClear_coordinate i
  simp only [Range.misses,span,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    max_lt_iff,lt_min_iff] at h
  rcases h with ⟨⟨ap,cp,bp⟩,aq,cq,bq⟩|⟨⟨pa,pc,pb⟩,qa,qc,qb⟩
  · left
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨coord_lt i ap,coord_lt i aq⟩
    · exact ⟨coord_lt i cp,coord_lt i cq⟩
    · exact ⟨coord_lt i bp,coord_lt i bq⟩
  · right
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨coord_lt i pa,coord_lt i qa⟩
    · exact ⟨coord_lt i pc,coord_lt i qc⟩
    · exact ⟨coord_lt i pb,coord_lt i qb⟩

private theorem miss_face {a c b p q : Mark C}
    (h : (bounds a.val c.val b.val).misses p.val q.val = true) :
    faceClear a.vertex c.vertex b.vertex p.vertex q.vertex = true := by
  simp only [bounds,Box.misses,Bool.or_eq_true] at h
  rcases h with (hx|hy)|hz
  · exact miss_axis 0 hx
  · exact miss_axis 1 hy
  · exact miss_axis 2 hz

private theorem face_sound {a c b p q : Mark C} {h offset}
    (ok : testFace (bounds a.val c.val b.val) a c b p q h offset = true) :
    faceClear a.vertex c.vertex b.vertex p.vertex q.vertex = true := by
  rcases Bool.or_eq_true_iff.mp ok with hp|hp
  · exact miss_face hp
  · exact hintedFace_sound hp

private theorem edges_sound {a c b p : Mark C} {h offset} {vs : List (Mark C)}
    (ok : testEdges (bounds a.val c.val b.val) a c b p h offset vs = true) :
    ((p.vertex :: vs.map Mark.vertex).zip (vs.map Mark.vertex ++ [a.vertex])).all
      (fun e => faceClear a.vertex c.vertex b.vertex e.1 e.2) = true := by
  induction vs generalizing p offset with
  | nil => simpa using face_sound ok
  | cons q vs ih =>
    simp only [testEdges,Bool.and_eq_true] at ok
    simp [face_sound ok.1,ih ok.2]

private theorem ear_sound {a c b : Mark C} {xs : List (Mark C)} {h : ℕ}
    (ok : ear a c b xs h = true) : earTest a.vertex c.vertex b.vertex (xs.map Mark.vertex) = true := by
  simp only [ear,Bool.and_eq_true] at ok
  simp only [earTest,Bool.and_eq_true,List.isEmpty_map]
  exact ⟨ok.1,edges_sound ok.2⟩

abbrev realize (p : List (Mark C)) := (p.map Mark.vertex).map Vertex.point

private theorem Edit.sound {e : Edit C} {p : List (Mark C)} (ok : e.check p = true) :
    Section (realize p) (realize (e.act p)) := by
  cases e with
  | rotate k => simpa only [realize,act,List.map_rotate] using section_rotate (realize p) k
  | insert v h =>
    rcases p with _|⟨a,_|⟨b,xs⟩⟩ <;> try contradiction
    exact earTest_sound (ear_sound ok)
  | erase h =>
    rcases p with _|⟨a,_|⟨c,_|⟨b,xs⟩⟩⟩ <;> try contradiction
    have step := earTest_sound (ear_sound ok)
    exact ⟨step.2,step.1⟩

theorem section_of_check {p : List (Mark C)} {es : List (Edit C)} (ok : check p es = true) :
    Section (realize p) (realize (run p es)) := by
  induction es generalizing p with
  | nil => exact Section.id _
  | cons e es ih =>
    simp only [check,Bool.and_eq_true] at ok
    exact (Edit.sound ok.1).comp (ih ok.2)

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.RankedMovie

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.RankedMovie

theorem section_to {C : Chart} {p q : List (Mark C)} {es : List (Edit C)}
    (h : check p es = true) (he : (run p es).map Mark.vertex = q.map Mark.vertex) :
    Section (realize p) (realize q) := by
  have m := section_of_check h
  unfold realize at m ⊢
  rwa [he] at m

/-- Interpret both arithmetic checks for a block of edits as a geometric section. -/
theorem section_of_certificate {C : Chart} {p q : List (Mark C)} (h : Certificate p q) :
    Section (realize p) (realize q) := by
  obtain ⟨es,hc,he⟩ := h
  exact section_to (es := es) hc he

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.RankedMovie
