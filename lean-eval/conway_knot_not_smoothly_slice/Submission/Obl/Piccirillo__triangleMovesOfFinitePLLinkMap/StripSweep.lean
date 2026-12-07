import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.StripGeometry

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function
open Submission.Lib.PolygonalMoves Submission.Lib.OrientedPolygonMoves
open Submission.Lib.PolygonPresentations Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__displacePolygonByTriangleMoves

noncomputable section

structure FreeStrip (P : PLKnot) (S : Set PLKnot) (v : R3) : Prop where
  simple : P.IsSimple
  inj : StripInjective P.image v
  link : IsLink S
  clear : Clear S (strip P.image v)

theorem FreeStrip.rotate {P S v} (h : FreeStrip P S v) (k : ℕ) : FreeStrip (cyclic P k) S v :=
  ⟨cyclic_simple h.simple k,cyclic_image P k ▸ h.inj,h.link,cyclic_image P k ▸ h.clear⟩

variable {f : R3 ≃ₜ R3} (F : Realization f) (hf : FinitePL f)
variable {P U W : PLKnot} {S : Set PLKnot} {v : R3}

private theorem unrotate (S : Set PLKnot) (k : ℕ) (U W : PLKnot)
    (he : F.classes S (cyclic U k).vertices = F.classes S (cyclic W k).vertices) :
    F.classes S U.vertices = F.classes S W.vertices :=
  (F.classes_rotate S U.vertices k).symm.trans (he.trans (F.classes_rotate S W.vertices k))

include hf

/-- Expand on the incoming edge, then contract on the outgoing edge. -/
private theorem height_second (h : FreeStrip P S v) (hu : Lifted P U v) (hw : Lifted P W v)
    {a b b' c : R3} {l : List R3}
    (eU : U.vertices = a::b::c::l) (eW : W.vertices = a::b'::c::l) :
    F.classes S U.vertices = F.classes S W.vertices := by
  rw [eU,eW]
  by_cases hb : b = b'
  · rw [hb]
  have newb : Over v (vertex P 1) b' := (first_pair eW).2 ▸ hw.vertex_eq 1
  have left := expand_height F hf h.simple h.inj hu h.link h.clear eU (Or.inr ⟨newb,hb⟩)
  have rot (Y : PLKnot) (x : R3) (e : Y.vertices = a::x::c::l) :
      (cyclic Y 1).vertices = x::c::(l++[a]) := by
    change Y.vertices.rotate 1 = _
    simp [e,List.rotate_cons_succ]
  have hu' := hu.cyclic 1
  have oldb : Over v (vertex (cyclic P 1) 0) b := (first_pair (rot U b eU)).1 ▸ hu'.vertex_eq 0
  have H := h.rotate 1
  have right := expand_height F hf H.simple H.inj (hw.cyclic 1) H.link H.clear
    (rot W b' eW) (Or.inl ⟨oldb,Ne.symm hb⟩)
  refine left.trans ?_
  exact (F.classes_cycle S [a] (b'::b::c::l)).trans
    (right.symm.trans (F.classes_cycle S [a] (b'::c::l)).symm)

private theorem height_first (h : FreeStrip P S v) (hu : Lifted P U v) (hw : Lifted P W v)
    {b b' : R3} {r : List R3} (eU : U.vertices = b::r) (eW : W.vertices = b'::r) :
    F.classes S U.vertices = F.classes S W.vertices := by
  have hn := U.three_le
  cases r with
  | nil => simp [eU] at hn
  | cons c t =>
    have ht : t ≠ [] := fun e => by simp [eU,e] at hn
    obtain ⟨l,a,et⟩ : ∃ l a, t = l++[a] := ⟨_,_,(List.dropLast_append_getLast ht).symm⟩
    subst t
    let k := (b::c::l).length
    have rot (Y : PLKnot) (x : R3) (e : Y.vertices = x::c::(l++[a])) :
        (cyclic Y k).vertices = a::x::c::l := by
      change Y.vertices.rotate k = _
      rw [e]
      exact List.rotate_append_length_eq (x::c::l) [a]
    exact unrotate F S k U W (height_second F hf (h.rotate k) (hu.cyclic k) (hw.cyclic k)
      (rot U b eU) (rot W b' eW))

private theorem height_at (h : FreeStrip P S v) (hu : Lifted P U v) (hw : Lifted P W v)
    (pre post : List R3) (b b' : R3)
    (eU : U.vertices = pre++b::post) (eW : W.vertices = pre++b'::post) :
    F.classes S U.vertices = F.classes S W.vertices := by
  have rot (Y : PLKnot) (x : R3) (e : Y.vertices = pre++x::post) :
      (cyclic Y pre.length).vertices = x::(post++pre) := by
    change Y.vertices.rotate pre.length = _
    rw [e,List.rotate_append_length_eq]
    rfl
  exact unrotate F S _ U W (height_first F hf (h.rotate pre.length) (hu.cyclic _) (hw.cyclic _)
    (rot U b eU) (rot W b' eW))

omit hf

private theorem lifted_of_lists (h : List.Forall₂ (Over v) P.vertices U.vertices) :
    Lifted P U v := by
  refine ⟨h.length_eq.symm,fun k => ?_⟩
  have hpos : (0:ℤ) < P.vertices.length := by have := P.three_le; omega
  let i := (k % (P.vertices.length:ℤ)).toNat
  have hi : i < P.vertices.length := by
    have := Int.emod_nonneg k hpos.ne'
    have := Int.emod_lt_of_pos k hpos
    dsimp [i]
    omega
  have hj : i < U.vertices.length := h.length_eq ▸ hi
  change Over v (vertex P k) (vertex U k)
  simp only [vertex,← h.length_eq]
  change Over v (P.vertices.getD i 0) (U.vertices.getD i 0)
  simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,List.get_eq_getElem] using h.get hi hj

def translate (v : R3) (P : PLKnot) : PLKnot := mapPolygon (AffineEquiv.constVAdd ℝ R3 v).toAffineMap P

theorem translate_vertices (v : R3) (P : PLKnot) : (translate v P).vertices = P.vertices.map (v+·) := rfl

theorem translate_image (v : R3) (P : PLKnot) : (translate v P).image = (v+·) '' P.image :=
  mapPolygon_image ..

theorem translate_simple (v : R3) {P : PLKnot} (h : P.IsSimple) : (translate v P).IsSimple :=
  mapPolygon_simple (AffineEquiv.constVAdd ℝ R3 v).injective h

include hf in
theorem translate_class (h : FreeStrip P S v) :
    F.classes S P.vertices = F.classes S (translate v P).vertices := by
  let move (x : R3) := v+x
  have rel (pre post : List R3) : List.Forall₂ (Over v) (pre++post) (pre.map move ++ post) := by
    induction pre with
    | nil =>
      induction post with
      | nil => exact .nil
      | cons x xs ih => exact .cons ⟨0,by simp⟩ ih
    | cons x xs ih => exact .cons ⟨1,by simp [move,add_comm]⟩ ih
  have steps (post pre : List R3) (hv : P.vertices = pre++post) :
      F.classes S (pre.map move ++ post) = F.classes S (P.vertices.map move) := by
    induction post generalizing pre with
    | nil => simp [hv]
    | cons b post ih =>
      let u := pre.map move ++ b::post
      let w := pre.map move ++ move b::post
      have hlen : 3 ≤ (pre++b::post).length := hv ▸ P.three_le
      let U : PLKnot := ⟨u,by simpa [u] using hlen⟩
      let W : PLKnot := ⟨w,by simpa [w] using hlen⟩
      have hU : Lifted P U v := lifted_of_lists (by
        rw [hv]
        exact rel pre (b::post))
      have hW : Lifted P W v := lifted_of_lists (by
        rw [hv]
        simpa [W,w,List.append_assoc] using rel (pre++[b]) post)
      have step := height_at F hf h hU hW (pre.map move) post b (move b) rfl rfl
      exact step.trans (by simpa [W,w,List.append_assoc] using ih (pre++[b]) (by simpa using hv))
  exact steps P.vertices [] rfl

theorem strip_base {A : Set R3} (v : R3) : A ⊆ strip A v :=
  fun x hx => ⟨x,hx,0,by simp⟩

theorem strip_top {A : Set R3} (v : R3) : (v+·) '' A ⊆ strip A v := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,1,by simp [add_comm]⟩

include hf in
theorem translate_component (h : FreeStrip P S v) :
    F.linkClass (insert P S) = F.linkClass (insert (translate v P) S) := by
  have hP : Adjoins S P := ⟨h.link,h.simple,h.clear.subset (strip_base v)⟩
  have hQ : Adjoins S (translate v P) := ⟨h.link,translate_simple v h.simple,
    h.clear.subset (translate_image v P ▸ strip_top v)⟩
  have he := translate_class F hf h
  rw [F.classes_eq hP,F.classes_eq hQ,singleton_eq_singleton_iff] at he
  exact he

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
