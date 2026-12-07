-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0353 at ecc2894,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/FastPickup/Movie.lean.
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup.Bits

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup

open Submission.Lib.KirbyBands

def polygon (E : Geometry) (p : List ℕ) := (starts E p).map Vertex.point

private def castEdge (E : Geometry) (i : ℕ) : Edge := ((E i).1.point,(E i).2.point)

private theorem zip_maps {α β γ : Type} (f : α → β) (g : α → γ) (p : List α) :
    (p.map f).zip (p.map g) = p.map (fun i => (f i,g i)) := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih]

private theorem loop_edges {E p} (h : Links E p) :
    edges (polygon E p) = p.map (castEdge E) := by
  delta edges
  unfold polygon
  rw [←List.map_rotate,←h]
  simp only [starts,List.map_map,zip_maps,Function.comp_def]
  rfl

private theorem links_rotate {E p} (h : Links E p) (n : ℕ) : Links E (p.rotate n) := by
  unfold Links starts at *
  simpa only [List.map_rotate,List.rotate_rotate,Nat.add_comm 1 n] using
    congrArg (fun l : List Vertex => l.rotate n) h

private theorem length_of_enough {p} (h : enough p = true) : 2 ≤ p.length := by
  obtain _|⟨x,_|⟨y,ys⟩⟩ := p <;> simp_all [enough]

private theorem ear_sound {E old left right rest m C} (valid : Valid rest m)
    (h : ear E old left right rest m C = true) :
    (Links E (old::rest) ↔ Links E (left::right::rest)) ∧
    (Links E (old::rest) → Section (polygon E (old::rest)) (polygon E (left::right::rest))) := by
  simp only [ear,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hm,hr,hlen,hac,hcb⟩,hc⟩ := h
  have len := length_of_enough hlen
  have eq : Links E (old::rest) ↔ Links E (left::right::rest) := by
    simp [Links,starts,List.rotate_cons_succ,hl,hm,hr]
  refine ⟨eq,fun links => ?_⟩
  apply ear_section (a := (E old).1.point) (b := (E old).2.point) (c := (E left).2.point)
    (rest := rest.map (castEdge E)) (L := (middleAxis (E old).1 (E left).2 (E old).2).height)
  · simp [polygon,starts]; omega
  · simp [polygon,starts]; omega
  · rw [loop_edges links]
    rfl
  · rw [loop_edges (eq.mp links)]
    simp [castEdge,hl,hm,hr]
  · exact (Rat.cast_lt (K := ℝ)).mpr ((neg_delta ..).mp hac)
  · exact (Rat.cast_lt (K := ℝ)).mpr ((neg_delta ..).mp hcb)
  · intro e he t ht hm'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    obtain ⟨n,hn⟩ := C.sound hc ((valid.member i).mpr hi)
    exact separates_sound hn ht hm'

private theorem Edit.sound {E} (e : Edit E) {p m} (links : Links E p) (v : Valid p m)
    (good : e.test m p = true) : Links E (e.apply p) ∧ Valid (e.apply p) (e.bits m p) ∧
      Section (polygon E p) (polygon E (e.apply p)) := by
  cases e with
  | rotate n =>
    refine ⟨links_rotate links n,v.rotate n,?_⟩
    simpa only [Edit.apply,polygon,starts,List.map_rotate] using section_rotate (polygon E p) n
  | insert l r C =>
    cases p with
    | nil => cases good
    | cons o rest =>
      simp only [test,Bool.and_eq_true,Bool.not_eq_true'] at good
      have ear' := ear_sound v.tail good.2
      exact ⟨ear'.1.mp links,(v.tail.cons r good.1.1).cons l good.1.2,ear'.2 links⟩
  | erase o C =>
    obtain _|⟨l,_|⟨r,rest⟩⟩ := p
    · cases good
    · cases good
    · simp only [test,Bool.and_eq_true,Bool.not_eq_true'] at good
      have s := ear_sound v.tail.tail good.2
      have q := s.1.mpr links
      have t := s.2 q
      exact ⟨q,v.tail.tail.cons o good.1,t.2,t.1⟩

theorem movie {E} {p : List ℕ} {es : List (Edit E)} {m : ℕ} (hl : Links E p) (v : Valid p m)
    (hc : check p m es = true) : Section (polygon E p) (polygon E (run p es)) := by
  induction es generalizing p m with
  | nil => exact Section.id _
  | cons e es ih =>
    obtain ⟨h,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨links,valid,section'⟩ := e.sound hl v h
    exact section'.comp (ih links valid ht)

/-- Interpret the checked list of polygon edits as a relative polygon isotopy. -/
theorem section_of_checked {E s t} (h : Checked E s t) :
    Section (s.map Vertex.point) (t.map Vertex.point) := by
  obtain ⟨p,es,m,links,valid,steps,start,finish⟩ := h
  simpa only [polygon,start,finish] using movie links (valid_of_test valid) steps

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.FastPickup
