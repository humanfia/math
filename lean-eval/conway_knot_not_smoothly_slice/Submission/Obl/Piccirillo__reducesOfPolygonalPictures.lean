import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbyPictures
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Motion
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Pants

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures

private def diagram (p : Fin 3 → Loop) : Diagram := ⟨p 0,p 1,p 2⟩

private theorem colors_valid {d : Diagram} (hd : d.Valid) : LinkValid (colors d) := by
  obtain ⟨hr,hb,hg,hrb,hrg,hbg⟩ := hd
  constructor
  · intro i; fin_cases i <;> first | exact hr | exact hb | exact hg
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact hrb | exact hrg | exact hbg | exact hrb.symm | exact hrg.symm | exact hbg.symm

private theorem diagram_valid {p : Fin 3 → Loop} (hp : LinkValid p) : (diagram p).Valid :=
  ⟨hp.1 0,hp.1 1,hp.1 2,hp.2 0 1 (by decide),hp.2 0 2 (by decide),hp.2 1 2 (by decide)⟩

private theorem restrict_step {p q : Loop} {A B : Set Point} (h : IsotopyStep p q B)
    (sub : A ⊆ B) : IsotopyStep p q A := by
  have restrict_expansion {p q : Loop} (h : Expands p q B) : Expands p q A := by
    obtain ⟨a,b,c,r,hi,hd,hr,hp,hq⟩ := h
    exact ⟨a,b,c,r,hi,hd.mono_right sub,hr,hp,hq⟩
  exact h.imp id (Or.imp restrict_expansion restrict_expansion)

private theorem diagram_move {p q : Fin 3 → Loop} (h : LinkStep p q) : Move (diagram p) (diagram q) := by
  obtain ⟨_,_,i,rest,hs⟩ := h
  have sub (a b : Fin 3) (ha : a ≠ i) (hb : b ≠ i) :
      locus (p a) ∪ locus (p b) ⊆ obstacle p i := by
    rintro x (hx|hx)
    · exact ⟨a,ha,hx⟩
    · exact ⟨b,hb,hx⟩
  unfold diagram
  fin_cases i
  · rw [←rest 1 (by decide),←rest 2 (by decide)]
    exact .red (restrict_step hs (sub 1 2 (by decide) (by decide)))
  · rw [←rest 0 (by decide),←rest 2 (by decide)]
    exact .blue (restrict_step hs (sub 0 2 (by decide) (by decide)))
  · rw [←rest 0 (by decide),←rest 1 (by decide)]
    exact .green (restrict_step hs (sub 0 1 (by decide) (by decide)))

private abbrev ReductionSteps := Relation.ReflTransGen (fun d e => Move d e ∧ e.Valid)
private abbrev KnotSteps := Relation.ReflTransGen (fun p q => IsotopyStep p q ∅ ∧ Simple q)

private theorem diagram_movie {p q : Fin 3 → Loop} (h : Movie p q) :
    ReductionSteps (diagram p) (diagram q) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨diagram_move h,diagram_valid h.2.1⟩

private theorem realizes_step {d e : Diagram} (hd : d.Valid) (he : e.Valid)
    (step : Step ZeroLink d e) : ReductionSteps d e := by
  cases step with
  | elementary h => exact .single ⟨h,he⟩
  | motion h => exact diagram_movie (movie_of_motion (colors_valid hd) (colors_valid he) h)
  | blue h bg bd gd => exact .single ⟨.slideBlue (slide_of_pantsMap h bg bd gd),he⟩
  | green h gb gd bd => exact .single ⟨.slideGreen (slide_of_pantsMap h gb gd bd),he⟩

private theorem knot_movie {p q : Fin 1 → Loop} (h : Movie p q) : KnotSteps (p 0) (q 0) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨_,hq,i,_,hi⟩ := h
    obtain rfl := Subsingleton.elim i 0
    exact ih.tail ⟨restrict_step hi (empty_subset _),hq.1 0⟩

private theorem single_valid {p : Loop} (hp : Simple p) : LinkValid (fun _ : Fin 1 => p) :=
  ⟨fun _ => hp,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

theorem realizes_presentation {d : Diagram} {P : PLKnot} (h : Presents ZeroLink d P) : Reduces d P := by
  obtain ⟨hd,last,survivor,finalKnot,pictures,cancel,finish,vert⟩ := h
  have hlast : ReductionSteps d last ∧ last.Valid := by
    clear cancel
    induction pictures with
    | refl => exact ⟨.refl,hd⟩
    | tail _ h ih => exact ⟨ih.1.trans (realizes_step ih.2 h.2 h.1),h.2⟩
  have surviving : Simple survivor := by
    rcases cancel with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hlast.2.2.2.1
    · exact hlast.2.2.1
  refine ⟨hd,last,survivor,finalKnot,hlast.1,cancel,?_,vert⟩
  suffices H : KnotSteps survivor finalKnot ∧ Simple finalKnot from H.1
  clear vert
  induction finish with
  | refl => exact ⟨.refl,surviving⟩
  | tail _ h ih =>
    refine ⟨ih.1.trans ?_,h.2⟩
    rcases h.1 with hstep | motion
    · exact .single ⟨hstep,h.2⟩
    · exact knot_movie (movie_of_motion (single_valid ih.2) (single_valid h.2) motion)

end Submission.Obl.Piccirillo__reducesOfPolygonalPictures

theorem Submission.Piccirillo.reducesOfPolygonalPictures : ∀ (d : Submission.Lib.KirbyBands.Diagram) (P : LeanEval.KnotTheory.PLKnot), Submission.Lib.KirbyPictures.Presents Submission.Lib.KirbyBands.ZeroLink d P → Submission.Lib.KirbyBands.Reduces d P :=
  fun _ _ h => Submission.Obl.Piccirillo__reducesOfPolygonalPictures.realizes_presentation h
