import Submission.Obl.Piccirillo__untwistedBandToConway.SeparatingPlanes

namespace Submission.Obl.Piccirillo__untwistedBandToConway

open Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__spliceFramesOfTorusBand (Vertex Vec Section delta neg_delta ear_section)

inductive LabelEdit
  | erase (index : ℕ)
  | insert (index vertex : ℕ)

def LabelEdit.apply : LabelEdit → Labels → Labels
  | .erase i, p => p.eraseIdx i
  | .insert i c, p => p.insertIdx i c

structure Certificate where
  edit : LabelEdit
  height : Vec
  walls : List Vec

private def earTest (v : ℕ → Vertex) (short long : Labels) (a b c : ℕ) (cert : Certificate) : Bool :=
  let rest := (sides short).erase (a,b)
  decide (3 ≤ short.length ∧ 3 ≤ long.length ∧
    (sides short).Perm ((a,b)::rest) ∧ (sides long).Perm ((a,c)::(c,b)::rest) ∧
    delta cert.height (v a) (v c) < 0 ∧ delta cert.height (v c) (v b) < 0) &&
    wallTest v a b c rest cert.walls

private theorem ear_sound {v : ℕ → Vertex} {p m : Labels} {a b c : ℕ} {cert : Certificate}
    (h : earTest v p m a b c cert = true) :
    Section (drawing v p) (drawing v m) := by
  obtain ⟨hc,hw⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨lp,lm,ep,em,h₁,h₂⟩ := of_decide_eq_true hc
  let rest := (sides p).erase (a,b)
  have permP := ep.map (edgeOf v)
  have permM := em.map (edgeOf v)
  rw [← edges_drawing] at permP permM
  have shortLen : 3 ≤ (drawing v p).length := by simpa only [drawing, List.length_map] using lp
  have longLen : 3 ≤ (drawing v m).length := by simpa only [drawing, List.length_map] using lm
  apply ear_section (a := (v a).point) (b := (v b).point) (c := (v c).point)
    (rest := rest.map (edgeOf v)) (L := cert.height.height) shortLen longLen permP permM
  · change (cert.height.form (v a).point : ℝ) < (cert.height.form (v c).point : ℝ)
    exact Rat.cast_lt.mpr ((neg_delta ..).mp h₁)
  · change (cert.height.form (v c).point : ℝ) < (cert.height.form (v b).point : ℝ)
    exact Rat.cast_lt.mpr ((neg_delta ..).mp h₂)
  · exact clear_of_walls hw

private def previous (p : Labels) (i : ℕ) := p.getD ((i + p.length - 1) % p.length) 0

def Certificate.check (v : ℕ → Vertex) (s : Certificate) (p : Labels) : Bool :=
  match s.edit with
  | .erase i => earTest v (p.eraseIdx i) p (previous p i) (p.getD ((i+1) % p.length) 0) (p.getD i 0) s
  | .insert i c => earTest v p (p.insertIdx i c) (previous p i) (p.getD (i % p.length) 0) c s

private theorem check_sound {v : ℕ → Vertex} (s : Certificate) (p : Labels) (h : s.check v p = true) :
    Section (drawing v p) (drawing v (s.edit.apply p)) := by
  rcases s with ⟨e,ht,ws⟩
  cases e with
  | erase i => exact ⟨(ear_sound h).2, (ear_sound h).1⟩
  | insert i c => exact ear_sound h

/-- Check the supporting planes at each edit and the final cyclic list of labels. -/
def validates (v : ℕ → Vertex) (q : Labels) (p : Labels) : List Certificate → Bool
  | [] => decide (p = q)
  | s :: ss => s.check v p && validates v q (s.edit.apply p) ss

theorem checked_section {v : ℕ → Vertex} {q p : Labels} (movie : List Certificate)
    (h : validates v q p movie = true) : Section (drawing v p) (drawing v q) := by
  induction movie generalizing p with
  | nil =>
    have he : p = q := of_decide_eq_true h
    subst q
    exact Section.id _
  | cons s ss ih =>
    obtain ⟨hs,hm⟩ := Bool.and_eq_true_iff.mp h
    exact (check_sound s p hs).comp (ih hm)

end Submission.Obl.Piccirillo__untwistedBandToConway
