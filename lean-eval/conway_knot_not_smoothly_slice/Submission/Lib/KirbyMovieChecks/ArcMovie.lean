-- Adapted from: here:o018
import Submission.Lib.KirbyMovieChecks.ArcMoves

namespace Submission.Lib.KirbyMovieChecks

open Submission.Lib.KirbyBands

private def spliceTest (expanding : Bool) (short long : Loop) (a b c : Point) (avoid : List Edge) :=
  let rest := (edges short).erase (a,b)
  decide ((edges short).Perm ((a,b)::rest) ∧
    (edges long).Perm ((a,c)::(c,b)::rest) ∧ arcTest a b c rest avoid) &&
    (if expanding then decide (newEdgesTest long [(a,c),(c,b)] rest)
     else decide (newEdgesTest short [(a,b)] rest))

private theorem iso_reverse {p q : Loop} {s : Set Point} (h : IsotopyStep p q s) :
    IsotopyStep q p s := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

private theorem insert_sound {short long : Loop} {a b c : Point} {avoid : List Edge}
    (h : spliceTest true short long a b c avoid = true) (hs : Simple short) :
    IsotopyStep short long (carrier avoid) ∧ Simple long := by
  simp only [spliceTest, ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hq,ht⟩, hn⟩ := h
  exact ⟨arc_isotopy hp hq ht,
    simple_after_replacement (oldEdges := [(a,b)]) (newEdges := [(a,c),(c,b)]) hs hp hq hn⟩

private theorem erase_sound {short long : Loop} {a b c : Point} {avoid : List Edge}
    (h : spliceTest false short long a b c avoid = true) (hs : Simple long) :
    IsotopyStep long short (carrier avoid) ∧ Simple short := by
  simp only [spliceTest, Bool.false_eq_true, Bool.and_eq_true, ite_false, decide_eq_true_eq] at h
  obtain ⟨⟨hp,hq,ht⟩, hn⟩ := h
  exact ⟨iso_reverse (arc_isotopy hp hq ht),
    simple_after_replacement (oldEdges := [(a,c),(c,b)]) (newEdges := [(a,b)]) hs hq hp hn⟩

inductive ArcEdit
  | erase (index : ℕ)
  | insert (index : ℕ) (vertex : Point)

namespace ArcEdit

def apply : ArcEdit → Loop → Loop
  | .erase i, p => p.eraseIdx i
  | .insert i c, p => p.insertIdx i c

private def previous (p : Loop) (i : ℕ) := p.getD ((i + p.length - 1) % p.length) 0

def test (avoid : List Edge) : ArcEdit → Loop → Bool
  | .erase i, p => spliceTest false (p.eraseIdx i) p (previous p i)
      (p.getD ((i+1) % p.length) 0) (p.getD i 0) avoid
  | .insert i c, p => spliceTest true p (p.insertIdx i c) (previous p i)
      (p.getD (i % p.length) 0) c avoid

theorem sound {avoid : List Edge} {e : ArcEdit} {p : Loop} (h : test avoid e p = true)
    (hs : Simple p) : IsotopyStep p (e.apply p) (carrier avoid) ∧ Simple (e.apply p) := by
  cases e
  · exact erase_sound h hs
  · exact insert_sound h hs

end ArcEdit

def endpoint (p : Loop) (movie : List ArcEdit) := movie.foldl (fun q e => e.apply q) p

def movieTest (avoid : List Edge) (p : Loop) : List ArcEdit → Bool
  | [] => true
  | e :: es => e.test avoid p && movieTest avoid (e.apply p) es

theorem movie_valid {avoid : List Edge} {p : Loop} {m : List ArcEdit}
    (hs : Simple p) (h : movieTest avoid p m = true) :
    Relation.ReflTransGen (fun q r => IsotopyStep q r (carrier avoid) ∧ Simple r) p (endpoint p m) := by
  induction m generalizing p with
  | nil => exact .refl
  | cons e es ih =>
    obtain ⟨he, hrest⟩ := Bool.and_eq_true_iff.mp h
    have hstep := ArcEdit.sound he hs
    exact .head hstep (ih hstep.2 hrest)

/-- A checked section of a movie, with its expected terminal coordinates. -/
def MovieSection (avoid : List Edge) (p q : Loop) :=
  Simple p → Relation.ReflTransGen (fun u v => IsotopyStep u v (carrier avoid) ∧ Simple v) p q

theorem section_of_checks {avoid : List Edge} {p q : Loop} (m : List ArcEdit)
    (ht : movieTest avoid p m = true) (he : endpoint p m = q) : MovieSection avoid p q :=
  fun hs => he ▸ movie_valid hs ht

theorem MovieSection.trans {avoid : List Edge} {p q r : Loop}
    (f : MovieSection avoid p q) (g : MovieSection avoid q r) : MovieSection avoid p r := by
  intro hp
  have hm := f hp
  have hq : Simple q := by
    induction hm with
    | refl => exact hp
    | tail _ h _ => exact h.2
  exact hm.trans (g hq)

end Submission.Lib.KirbyMovieChecks
