import Submission.Obl.RankGraphPrivateSegment.Basic

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core

variable {E V U O : Type*}
variable {s t : E → V} {i : U → V} {arcs : O → List E} {a b : O → U}

local notation "flip" => Submission.Obl.RankGraphFoldReduction.Core.flip

 theorem walk_flip_iff (s t : E → V) (P : Word E) (a b : V) :
    Walk s t (P.map flip) a b ↔ Walk t s P a b := by
  induction P generalizing a with
  | nil => rfl
  | cons d P ih =>
    rcases d with ⟨e,c⟩
    cases c <;> simp [walk_cons, ih, source, target,
      Submission.Obl.RankGraphFoldReduction.Core.flip]

 theorem reduced_flip (P : Word E) (h : Reduced P) : Reduced (P.map flip) := by
  apply (List.isChain_map _).mpr
  apply h.imp
  intro d e hde heq
  apply hde
  have := congrArg flip heq
  simpa only [Submission.Obl.RankGraphFoldReduction.Core.flip_flip] using this

 theorem flip_positive_reverse (L : List E) :
    (positive L.reverse).map flip = inverseWord (positive L) := by
  simp [inverseWord, List.map_reverse]


namespace Subdivision

variable (S : Subdivision s t i arcs a b)
include S

 theorem reverse_interior (e : O) :
    (arcs e).reverse.dropLast.map s = ((arcs e).dropLast.map t).reverse := by
  rw [List.dropLast_reverse, List.map_reverse]
  have heq := congrArg List.tail (S.sources e)
  simp only [← List.map_tail, List.tail_cons] at heq
  rw [heq]

 theorem reversed : Subdivision t s i (fun e => (arcs e).reverse) b a where
  nonempty e := by simpa using S.nonempty e
  cover f := by simpa using S.cover f
  edges_nodup e := List.nodup_reverse.mpr (S.edges_nodup e)
  edges_disjoint e f hef z hz := by
    simpa only [List.mem_reverse] using S.edges_disjoint e f hef z (by simpa using hz)
  walk e := by
    apply (walk_flip_iff s t _ _ _).mp
    rw [flip_positive_reverse]
    exact (S.walk e).reverse
  interior_nodup e := by
    rw [S.reverse_interior]
    exact List.nodup_reverse.mpr (S.interior_nodup e)
  interior_old e z hz u := S.interior_old e z (by
    rw [S.reverse_interior, List.mem_reverse] at hz
    exact hz) u
  interior_disjoint e f hef z hz := by
    simpa only [S.reverse_interior, List.mem_reverse] using
      S.interior_disjoint e f hef z (by
        rw [S.reverse_interior, List.mem_reverse] at hz
        exact hz)


 theorem suffix_walk {e : O} {L T : List E} {f : E}
    (he : arcs e = L ++ f :: T) :
    Walk s t (positive (f :: T)) (s f) (i (b e)) := by
  have hw : Walk s t (positive L ++ positive (f :: T)) (i (a e)) (i (b e)) := by
    simpa only [he, List.map_append] using S.walk e
  obtain ⟨z, -, hz⟩ := (walk_append_iff ..).mp hw
  exact ⟨rfl, hz.2⟩

 theorem adjacent {e : O} {L T : List E} {f g : E}
    (he : arcs e = L ++ f :: g :: T) : t f = s g :=
  (S.suffix_walk he).2.1

 theorem forward_or_back {e : O} {L T : List E} {f g : E}
    (he : arcs e = L ++ f :: g :: T) {d : Letter E}
    (hd : source s t d = t f) : d = (g,true) ∨ d = (f,false) := by
  have hf : f ∈ (arcs e).dropLast := by
    simp only [he, List.dropLast_append_cons, List.dropLast_cons_cons]
    simp
  have hg : g ∈ (arcs e).tail := by
    have hmem : g ∈ (L ++ [f]) ++ g :: T := by simp
    have hsub : g ∈ ((L ++ [f]) ++ g :: T).tail := by
      cases L <;> simp
    simpa [he, List.append_assoc] using hsub
  rcases d with ⟨d,c⟩
  cases c
  · exact Or.inr (Prod.ext (S.incoming_unique hf hd) rfl)
  · exact Or.inl (Prod.ext (S.outgoing_unique hg (hd.trans (S.adjacent he))) rfl)

 theorem force_positive {e : O} {L T : List E} {f : E}
    (he : arcs e = L ++ f :: T) {P : Word E} {u : U}
    (hw : Walk s t ((f,true) :: P) (s f) (i u))
    (hr : Reduced ((f,true) :: P)) :
    ∃ R : Word E, (f,true) :: P = positive (f :: T) ++ R ∧
      Walk s t R (i (b e)) (i u) ∧ Reduced R := by
  induction T generalizing L f P with
  | nil =>
    have ht : t f = i (b e) := (S.suffix_walk he).2
    exact ⟨P, rfl, ht ▸ hw.2, hr.tail⟩
  | cons g T ih =>
    cases P with
    | nil =>
      have hf : f ∈ (arcs e).dropLast := by
        simp only [he, List.dropLast_append_cons, List.dropLast_cons_cons]
        simp
      have hz : t f ∈ (arcs e).dropLast.map t := List.mem_map.mpr ⟨f,hf,rfl⟩
      exact False.elim (S.interior_old e _ hz u hw.2)
    | cons d P =>
      have hd : source s t d = t f := hw.2.1.symm
      have hdg : d = (g,true) := by
        rcases S.forward_or_back he hd with h | h
        · exact h
        · subst d
          have hnb := (List.isChain_cons_cons.mp hr).1
          exact False.elim (hnb rfl)
      subst d
      have he' : arcs e = (L ++ [f]) ++ g :: T := by simpa [List.append_assoc] using he
      obtain ⟨R,hR,hwR,hrR⟩ := ih he' ⟨rfl,hw.2.2⟩ hr.tail
      refine ⟨R, ?_, hwR, hrR⟩
      simpa only [positive, List.map_cons, List.cons_append] using
        congrArg (List.cons (f,true)) hR

 theorem first_positive {f : E} {P : Word E} {u v : U}
    (hw : Walk s t ((f,true) :: P) (i u) (i v))
    (hr : Reduced ((f,true) :: P)) :
    ∃ (e : O) (R : Word E),
      (f,true) :: P = positive (arcs e) ++ R ∧
      i u = i (a e) ∧ Walk s t R (i (b e)) (i v) ∧ Reduced R := by
  obtain ⟨e,hf⟩ := S.cover f
  obtain ⟨L,T,he⟩ := List.mem_iff_append.mp hf
  have hL : L = [] := by
    by_contra hne
    have htail : f ∈ (arcs e).tail := by
      cases L with
      | nil => contradiction
      | cons g L => simp [he]
    exact S.interior_old e _ (S.source_internal_of_tail htail) u hw.1.symm
  subst L
  simp only [List.nil_append] at he
  obtain ⟨R,hR,hwR,hrR⟩ := S.force_positive (L := []) he ⟨rfl,hw.2⟩ hr
  refine ⟨e,R,?_,?_,hwR,hrR⟩
  · simpa only [he] using hR
  · have hwa : Walk s t (positive (f :: T)) (i (a e)) (i (b e)) := he ▸ S.walk e
    exact hw.1.trans hwa.1.symm


 theorem first_arc {d : Letter E} {P : Word E} {u v : U}
    (hw : Walk s t (d :: P) (i u) (i v)) (hr : Reduced (d :: P)) :
    ∃ (c : Letter O) (R : Word E),
      d :: P = orientedWord (fun e => positive (arcs e)) c ++ R ∧
      i u = i (source a b c) ∧
      Walk s t R (i (target a b c)) (i v) ∧ Reduced R := by
  rcases d with ⟨f,c⟩
  cases c
  · have hw' : Walk t s ((f,true) :: P.map flip) (i u) (i v) := by
      simpa only [List.map_cons, Submission.Obl.RankGraphFoldReduction.Core.flip,
        Bool.not_false] using (walk_flip_iff t s ((f,false) :: P) (i u) (i v)).mpr hw
    have hr' : Reduced ((f,true) :: P.map flip) := by
      simpa only [List.map_cons, Submission.Obl.RankGraphFoldReduction.Core.flip,
        Bool.not_false] using reduced_flip _ hr
    obtain ⟨e,R,hR,hu,hwR,hrR⟩ := S.reversed.first_positive hw' hr'
    refine ⟨(e,false), R.map flip, ?_, hu, ?_, reduced_flip _ hrR⟩
    · have hR' : (((f,false) :: P).map flip) = positive (arcs e).reverse ++ R := hR
      have hh := congrArg (List.map flip) hR'
      rw [List.map_append, flip_positive_reverse] at hh
      simp only [List.map_map, Function.comp_def,
        Submission.Obl.RankGraphFoldReduction.Core.flip_flip] at hh
      change ((f,false) :: P).map id = inverseWord (positive (arcs e)) ++ R.map flip at hh
      rw [List.map_id] at hh
      exact hh
    · exact (walk_flip_iff s t R (i (a e)) (i v)).mpr hwR
  · obtain ⟨e,R,hR,hu,hwR,hrR⟩ := S.first_positive hw hr
    exact ⟨(e,true),R,hR,hu,hwR,hrR⟩

 theorem oriented_nonempty (d : Letter O) :
    orientedWord (fun e => positive (arcs e)) d ≠ [] := by
  rcases d with ⟨e,c⟩
  cases c <;> simpa [orientedWord, inverseWord] using S.nonempty e

 theorem decompose (hi : Function.Injective i) {P : Word E} {u v : U}
    (hw : Walk s t P (i u) (i v)) (hr : Reduced P) :
    ∃ B : Word O, Walk a b B u v ∧ readWalk (fun e => positive (arcs e)) B = P := by
  induction hn : P.length using Nat.strong_induction_on generalizing P u with
  | ind n ih =>
    cases P with
    | nil =>
      exact ⟨[], hi hw, rfl⟩
    | cons d P =>
      obtain ⟨c,R,hR,hu,hwR,hrR⟩ := S.first_arc hw hr
      have hlen : R.length < n := by
        have heq := congrArg List.length hR
        have hne := List.length_pos_iff.mpr (S.oriented_nonempty c)
        simp only [List.length_append, List.length_cons] at heq hn
        omega
      obtain ⟨B,hB,heB⟩ := ih R.length hlen hwR hrR rfl
      refine ⟨c :: B, ⟨hi hu,hB⟩, ?_⟩
      rw [readWalk_cons, heB]
      exact hR.symm


end Subdivision
end Submission.Obl.RankGraphPrivateSegment
