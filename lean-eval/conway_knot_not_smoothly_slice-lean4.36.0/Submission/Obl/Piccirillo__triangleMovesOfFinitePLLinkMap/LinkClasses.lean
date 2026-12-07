import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Presentations

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.OrientedPolygonMoves Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonMotion Submission.Lib.PolygonPresentations Submission.Lib.PolygonalMoves
open Submission.Lib.RibbonBoundary

noncomputable section

theorem knot_ext {P Q : PLKnot} (h : P.vertices = Q.vertices) : P = Q := by
  cases P; cases Q; congr 1

/-- Presentations of all mapped oriented components. -/
structure Realization (f : R3 ≃ₜ R3) where
  poly : PLKnot → PLKnot
  oriented : ∀ P, Carries f (loop P) (loop (poly P))

def Realization.ofPL (f : R3 ≃ₜ R3) (hf : FinitePL f) : Realization f :=
  ⟨mapped f hf,mapped_carries f hf⟩

def identRealization : Realization (Homeomorph.refl R3) := ⟨id,fun P => carries_id (loop P)⟩

theorem link_mono {L M : Set PLKnot} (h : IsLink M) (sub : L ⊆ M) : IsLink L :=
  ⟨h.1.subset sub,fun P hp => h.2.1 P (sub hp),h.2.2.mono sub⟩

/-- The conditions for adjoining a distinguished component to a fixed link. -/
structure Adjoins (S : Set PLKnot) (P : PLKnot) : Prop where
  rest : IsLink S
  simple : P.IsSimple
  clear : ∀ R ∈ S, Disjoint P.image R.image

theorem Adjoins.not_mem {S P} (h : Adjoins S P) : P ∉ S := by
  intro hP
  have hn : P.image.Nonempty := loop_range P ▸ range_nonempty (loop P)
  obtain ⟨x,hx⟩ := hn
  exact disjoint_left.mp (h.clear P hP) hx hx

theorem Adjoins.link {S P} (h : Adjoins S P) : IsLink (insert P S) := by
  refine ⟨h.rest.1.insert _,fun Q hQ => ?_,?_⟩
  · rcases hQ with rfl | hQ
    · exact h.simple
    · exact h.rest.2.1 Q hQ
  · intro A hA B hB hn
    rcases hA with rfl | hA <;> rcases hB with rfl | hB
    · exact (hn rfl).elim
    · exact h.clear _ hB
    · exact (h.clear _ hA).symm
    · exact h.rest.2.2 hA hB hn

theorem Adjoins.of_insert {S P} (h : IsLink (insert P S)) (hp : P ∉ S) : Adjoins S P :=
  ⟨link_mono h (subset_insert ..),h.2.1 _ (mem_insert ..),
    fun _ hr => h.2.2 (mem_insert ..) (mem_insert_of_mem _ hr) (fun eq => hp (eq ▸ hr))⟩

theorem Adjoins.reparam {S P Q} (h : Adjoins S P) (k : Carries id (loop P) (loop Q)) :
    Adjoins S Q := by
  have he : P.image = Q.image := by simpa using image_carries k
  exact ⟨h.rest,carries_simple injective_id k h.simple,he ▸ h.clear⟩

variable {f : R3 ≃ₜ R3} (F : Realization f)

theorem Realization.image (P : PLKnot) : (F.poly P).image = f '' P.image :=
  (image_carries (F.oriented P)).symm

theorem Realization.link {L : Set PLKnot} (hL : IsLink L) : IsLink (F.poly '' L) := by
  refine ⟨hL.1.image _,?_,?_⟩
  · rintro _ ⟨P,hp,rfl⟩
    exact carries_simple f.injective (F.oriented P) (hL.2.1 P hp)
  · rintro _ ⟨P,hp,rfl⟩ _ ⟨Q,hq,rfl⟩ hn
    rw [F.image,F.image]
    exact disjoint_image_of_injective f.injective (hL.2.2 hp hq (fun e => hn (congrArg _ e)))

theorem Realization.adjoins {S P} (h : Adjoins S P) : Adjoins (F.poly '' S) (F.poly P) := by
  refine ⟨F.link h.rest,carries_simple f.injective (F.oriented P) h.simple,?_⟩
  rintro _ ⟨R,hr,rfl⟩
  simpa only [F.image] using disjoint_image_of_injective f.injective (h.clear R hr)

theorem carries_insert {P Q : PLKnot} (S : Set PLKnot) (h : Carries id (loop P) (loop Q)) :
    CarriesLink id (insert P S) (insert Q S) := by
  constructor
  · rintro R (rfl|hr)
    · exact ⟨Q,mem_insert ..,h⟩
    · exact ⟨R,mem_insert_of_mem _ hr,carries_id _⟩
  · rintro R (rfl|hr)
    · exact ⟨P,mem_insert ..,h⟩
    · exact ⟨R,mem_insert_of_mem _ hr,carries_id _⟩

def Realization.linkClass (L : Set PLKnot) : Quot Step := Quot.mk Step (F.poly '' L)

theorem Realization.reparam {L M : Set PLKnot} (hL : IsLink L) (hM : IsLink M)
    (h : CarriesLink id L M) : F.linkClass L = F.linkClass M := by
  apply Quot.sound (Step.reparam (F.link hL) (F.link hM) ?_)
  have matchP {P Q : PLKnot} (k : Carries id (loop P) (loop Q)) :
      Carries id (loop (F.poly P)) (loop (F.poly Q)) :=
    carries_cancel (F.oriented P) (carries_comp k (F.oriented Q))
  constructor
  · rintro _ ⟨P,hp,rfl⟩
    obtain ⟨Q,hq,hk⟩ := h.1 P hp
    exact ⟨_,⟨Q,hq,rfl⟩,matchP hk⟩
  · rintro _ ⟨Q,hq,rfl⟩
    obtain ⟨P,hp,hk⟩ := h.2 Q hq
    exact ⟨_,⟨P,hp,rfl⟩,matchP hk⟩

theorem Realization.present {S P Q} (h : Adjoins S P) (k : Carries f (loop P) (loop Q)) :
    F.linkClass (insert P S) = Quot.mk Step (insert Q (F.poly '' S)) := by
  have hg := F.adjoins h
  have he := carries_cancel (F.oriented P) k
  unfold Realization.linkClass
  rw [image_insert_eq]
  exact Quot.sound (.reparam hg.link (hg.reparam he).link (carries_insert _ he))

/-- The classes represented by a cyclic list in a fixed link complement.
A valid list gives a singleton. The formulation also covers lists shorter
than three and makes cyclic changes of starting edge unconditional. -/
def Realization.classes (S : Set PLKnot) (v : List R3) : Set (Quot Step) :=
  {c | ∃ P : PLKnot, P.vertices = v ∧ Adjoins S P ∧ c = F.linkClass (insert P S)}

theorem Realization.classes_eq {S : Set PLKnot} {P : PLKnot} (h : Adjoins S P) :
    F.classes S P.vertices = {F.linkClass (insert P S)} := by
  ext c
  constructor
  · rintro ⟨Q,hq,_,he⟩
    rwa [knot_ext hq] at he
  · rintro rfl
    exact ⟨P,rfl,h,rfl⟩

theorem Realization.classes_congr {v w : List R3} (S : Set PLKnot)
    (hn : 3 ≤ v.length ↔ 3 ≤ w.length)
    (h : ∀ (P Q : PLKnot), P.vertices = v → Q.vertices = w → Carries id (loop P) (loop Q)) :
    F.classes S v = F.classes S w := by
  have forward {v w : List R3} (hn : 3 ≤ v.length → 3 ≤ w.length)
      (h : ∀ (P Q : PLKnot), P.vertices = v → Q.vertices = w → Carries id (loop P) (loop Q)) :
      F.classes S v ⊆ F.classes S w := by
    rintro c ⟨P,rfl,hP,rfl⟩
    let Q : PLKnot := ⟨w,hn P.three_le⟩
    have he := h P Q rfl rfl
    have hQ := hP.reparam he
    exact ⟨Q,rfl,hQ,F.reparam hP.link hQ.link (carries_insert _ he)⟩
  exact Subset.antisymm (forward hn.mp h) (forward hn.mpr (fun Q P hQ hP =>
    carries_cancel (h P Q hP hQ) (carries_id _)))

theorem Realization.classes_rotate (S : Set PLKnot) (v : List R3) (k : ℕ) :
    F.classes S (v.rotate k) = F.classes S v := by
  apply F.classes_congr S (by simp)
  intro Q P hQ hP
  have eq : Q = cyclic P k := knot_ext (by change _ = P.vertices.rotate k; rw [hQ,hP])
  exact eq ▸ carries_cyclic P k

theorem Realization.classes_cycle (S : Set PLKnot) (v w : List R3) :
    F.classes S (v++w) = F.classes S (w++v) := by
  simpa using (F.classes_rotate S (v++w) v.length).symm

theorem Realization.classes_split (S : Set PLKnot) {a b p : R3} (l : List R3)
    (hl : l ≠ []) (hp : p ∈ openSegment ℝ a b) :
    F.classes S (a::b::l) = F.classes S (a::p::b::l) := by
  apply F.classes_congr S (by cases l <;> simp_all)
  intro P Q hP hQ
  apply WalkMap.closed
  rw [hP,hQ,List.headD_cons]
  exact WalkMap.append (v := [a]) (w := [a,p]) (v' := b::l) (w' := b::l)
    (subdivideEdge hp) (WalkMap.ident (b::l) a)

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
