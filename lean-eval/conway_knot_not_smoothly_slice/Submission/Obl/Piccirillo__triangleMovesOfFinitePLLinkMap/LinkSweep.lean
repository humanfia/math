import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.StripSweep

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function
open Submission.Lib.OrientedPolygonMoves Submission.Lib.PolygonalMoves

noncomputable section

def carrier (L : Set PLKnot) : Set R3 := ⋃ P ∈ L, P.image

theorem component_subset {L : Set PLKnot} {P : PLKnot} (hp : P ∈ L) : P.image ⊆ carrier L :=
  subset_iUnion_of_subset P (subset_iUnion_of_subset hp Subset.rfl)

theorem strip_injective_mono {A B : Set R3} {v : R3} (h : StripInjective B v) (hs : A ⊆ B) :
    StripInjective A v := by
  rintro ⟨⟨x,hx⟩,t⟩ ⟨⟨y,hy⟩,s⟩ he
  have eq := h (a₁ := (⟨x,hs hx⟩,t)) (a₂ := (⟨y,hs hy⟩,s)) he
  exact Prod.ext (Subtype.ext (congrArg (fun p : B × unitInterval => p.1.val) eq)) (congrArg (fun p : B × unitInterval => p.2) eq)

theorem strip_disjoint {L : Set PLKnot} {v : R3} (hi : StripInjective (carrier L) v) (hL : IsLink L) :
    L.Pairwise (fun P Q => Disjoint (strip P.image v) (strip Q.image v)) := by
  intro P hp Q hq hn
  apply disjoint_left.mpr
  rintro z ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
  have eq := base_unique hi (component_subset hp hx) (component_subset hq hy) ex ey
  exact disjoint_left.mp (hL.2.2 hp hq hn) hx (eq ▸ hy)

private theorem link_union {L S : Set PLKnot} (hL : IsLink L) (hS : IsLink S)
    (sep : ∀ P ∈ L, Clear S P.image) : IsLink (L ∪ S) := by
  refine ⟨hL.1.union hS.1,?_,?_⟩
  · rintro P (h|h)
    · exact hL.2.1 P h
    · exact hS.2.1 P h
  · rintro P (hp|hp) Q (hq|hq) hn
    · exact hL.2.2 hp hq hn
    · exact sep P hp Q hq
    · exact (sep Q hq P hp).symm
    · exact hS.2.2 hp hq hn

private theorem translate_relative {f : R3 ≃ₜ R3} (F : Realization f) (hf : FinitePL f)
    (L : Set PLKnot) (hfin : L.Finite) (v : R3) : ∀ (S : Set PLKnot), IsLink L → IsLink S →
      (∀ P ∈ L, StripInjective P.image v) →
      L.Pairwise (fun P Q => Disjoint (strip P.image v) (strip Q.image v)) →
      (∀ P ∈ L, Clear S (strip P.image v)) →
      F.linkClass (L ∪ S) = F.linkClass ((translate v '' L) ∪ S) := by
  induction L, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert P L hp hLfin ih =>
    intro S hL hS hi pair away
    have sub := subset_insert P L
    have hP := Adjoins.of_insert hL hp
    have hPm : P ∈ insert P L := mem_insert ..
    have disj {Q : PLKnot} (hq : Q ∈ L) : Disjoint (strip P.image v) (strip Q.image v) :=
      pair hPm (sub hq) (fun e => hp (e ▸ hq))
    have rest : IsLink (L ∪ S) :=
      link_union hP.rest hS (fun Q hq => (away Q (sub hq)).subset (strip_base v))
    have cl : Clear (L ∪ S) (strip P.image v) := by
      rintro Q (hq|hq)
      · exact (disj hq).mono_right (strip_base v)
      · exact away P hPm Q hq
    have step := translate_component F hf (show FreeStrip P (L ∪ S) v from
      ⟨hP.simple,hi P hPm,rest,cl⟩)
    have top : (translate v P).image ⊆ strip P.image v := translate_image v P ▸ strip_top v
    have newP : Adjoins S (translate v P) :=
      ⟨hS,translate_simple _ hP.simple,(away P hPm).subset top⟩
    have further := ih (insert (translate v P) S) hP.rest newP.link
      (fun Q hq => hi Q (sub hq)) (pair.mono sub) (by
        rintro Q hq R (rfl|hr)
        · exact (disj hq).symm.mono_right top
        · exact away Q (sub hq) R hr)
    simpa only [image_insert_eq,insert_union,union_insert] using step.trans (by
      simpa only [union_insert] using further)

theorem translate_link {f : R3 ≃ₜ R3} (F : Realization f) (hf : FinitePL f)
    {L : Set PLKnot} (hL : IsLink L) {v : R3} (hi : StripInjective (carrier L) v) :
    F.linkClass L = F.linkClass (translate v '' L) := by
  have hS : IsLink (∅ : Set PLKnot) := ⟨finite_empty,by simp,by simp⟩
  simpa using translate_relative F hf L hL.1 v ∅ hL hS
    (fun P hp => strip_injective_mono hi (component_subset hp)) (strip_disjoint hi hL)
    (fun _ _ _ hr => hr.elim)

theorem link_translated {L : Set PLKnot} (h : IsLink L) (w : R3) : IsLink (translate w '' L) := by
  refine ⟨h.1.image _,?_,?_⟩
  · rintro _ ⟨P,hp,rfl⟩
    exact translate_simple w (h.2.1 P hp)
  · rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩ hn
    rw [translate_image,translate_image]
    exact disjoint_image_of_injective (add_right_injective w)
      (h.2.2 hp hq (fun eq => hn (congrArg _ eq)))

theorem carrier_translated (L : Set PLKnot) (w : R3) :
    carrier (translate w '' L) = (w + ·) '' carrier L := by
  ext z
  simp only [carrier,mem_iUnion,mem_image]
  constructor
  · rintro ⟨_,⟨P,hp,rfl⟩,hz⟩
    rw [translate_image] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x,⟨P,hp,hx⟩,rfl⟩
  · rintro ⟨x,⟨P,hp,hx⟩,rfl⟩
    exact ⟨_,⟨P,hp,rfl⟩,translate_image w P ▸ mem_image_of_mem _ hx⟩

private theorem injective_shift {A : Set R3} {v : R3} (h : StripInjective A v) (w : R3) :
    StripInjective ((w+·) '' A) v := by
  rintro ⟨⟨_,⟨x,hx,rfl⟩⟩,t⟩ ⟨⟨_,⟨y,hy,rfl⟩⟩,s⟩ he
  change (w+x) + t.val • v = (w+y) + s.val • v at he
  simp only [add_assoc,add_right_inj] at he
  have eq := h (a₁ := (⟨x,hx⟩,t)) (a₂ := (⟨y,hy⟩,s)) he
  exact Prod.ext (Subtype.ext (congrArg (fun p : A × unitInterval => w+p.1.val) eq)) (congrArg (fun p : A × unitInterval => p.2) eq)

theorem iterated_translation {f : R3 ≃ₜ R3} (F : Realization f) (hf : FinitePL f)
    {L : Set PLKnot} (hL : IsLink L) {v : R3} (hi : StripInjective (carrier L) v) (n : ℕ) :
    F.linkClass L = F.linkClass (translate ((n:ℝ) • v) '' L) := by
  induction n with
  | zero =>
    have he : translate 0 = id := funext fun P => knot_ext (by simp [translate_vertices])
    simp [he]
  | succ n ih =>
    let w := (n:ℝ) • v
    have shift := translate_link F hf (link_translated hL w)
      (carrier_translated L w ▸ injective_shift hi w)
    refine ih.trans (shift.trans ?_)
    rw [image_image]
    apply congrArg F.linkClass
    apply image_congr
    intro P _
    apply knot_ext
    simp [translate_vertices,w,List.map_map,Function.comp_def,Nat.cast_succ,add_smul,add_assoc,
      add_left_comm]

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
