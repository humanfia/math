import Submission.Lib.KirbyPictures

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands

variable {ι : Type} {m : ι → ℕ}

abbrev Vtx (m : ι → ℕ) := (i : ι) × Fin (m i)

def cycleNext [∀ i, NeZero (m i)] (k : Vtx m) : Vtx m := ⟨k.1, k.2 + 1⟩
def cyclePrev [∀ i, NeZero (m i)] (k : Vtx m) : Vtx m := ⟨k.1, k.2 - 1⟩

section
variable [∀ i, NeZero (m i)]

theorem next_prev (k : Vtx m) : cycleNext (cyclePrev k) = k := by cases k with | mk i j => exact congrArg (Sigma.mk i) (sub_add_cancel j 1)
theorem prev_next (k : Vtx m) : cyclePrev (cycleNext k) = k := by cases k with | mk i j => exact congrArg (Sigma.mk i) (add_sub_cancel_right j 1)

theorem cycleNext_inj : Injective (@cycleNext ι m _) := (show LeftInverse _ _ from prev_next).injective

theorem next_ne (hm : ∀ i, 3 ≤ m i) (k : Vtx m) : cycleNext k ≠ k := by
  rcases k with ⟨i,j⟩
  intro h
  have he : j+1 = j := by simpa [cycleNext] using h
  have hv := congrArg Fin.val (show (1 : Fin (m i)) = 0 by simpa using add_left_cancel (he.trans (add_zero j).symm))
  simp [Nat.mod_eq_of_lt (show 1 < m i by have := hm i; omega)] at hv

def ends (k : Vtx m) : Set (Vtx m) := {k, cycleNext k}

def linkLoops (x : Vtx m → Point) (i : ι) : Loop := List.ofFn (fun j => x ⟨i,j⟩)

def linkEdge (x : Vtx m → Point) (e : Vtx m) : Edge := (x e, x (cycleNext e))

theorem edges_ofFn (x : Vtx m → Point) (i : ι) :
    edges (linkLoops x i) = List.ofFn (fun j => linkEdge x ⟨i,j⟩) := by
  apply List.ext_getElem (by simp [edges, linkLoops])
  intro k h₁ h₂
  have hk : k < m i := by simpa using h₂
  simp only [edges, linkLoops, List.getElem_zip, List.getElem_rotate, List.getElem_ofFn,
    List.length_ofFn, linkEdge, cycleNext]
  congr 3
  apply Fin.ext
  simp [Fin.val_add, Nat.add_mod_mod]

theorem mem_edges_ofFn {x : Vtx m → Point} {i : ι} {e : Edge} :
    e ∈ edges (linkLoops x i) ↔ ∃ j : Fin (m i), linkEdge x ⟨i,j⟩ = e := by
  simp [edges_ofFn]

end

def LinkValid (p : ι → Loop) : Prop :=
  (∀ i, Simple (p i)) ∧ ∀ i j, i ≠ j → Disjoint (locus (p i)) (locus (p j))

def obstacle (p : ι → Loop) (i : ι) : Set Point := {x | ∃ j ≠ i, x ∈ locus (p j)}

def LinkStep (p q : ι → Loop) : Prop :=
  LinkValid p ∧ LinkValid q ∧
    ∃ i, (∀ j, j ≠ i → p j = q j) ∧ IsotopyStep (p i) (q i) (obstacle p i)

abbrev Movie (p q : ι → Loop) := Relation.ReflTransGen LinkStep p q

theorem obstacle_congr {p q : ι → Loop} {i : ι} (h : ∀ j, j ≠ i → p j = q j) :
    obstacle p i = obstacle q i := by
  ext x
  constructor <;> rintro ⟨j,hj,hx⟩ <;> refine ⟨j,hj,?_⟩
  · rwa [← h j hj]
  · rwa [h j hj]

theorem LinkStep.reverse {p q : ι → Loop} (h : LinkStep p q) : LinkStep q p := by
  obtain ⟨hp,hq,i,rest,hs⟩ := h
  refine ⟨hq,hp,i,fun j hj => (rest j hj).symm,?_⟩
  rw [← obstacle_congr rest]
  exact hs.elim (fun eq => Or.inl eq.symm) fun h => Or.inr h.symm

theorem Movie.reverse {p q : ι → Loop} (h : Movie p q) : Movie q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head h.reverse ih

theorem valid_change {p : ι → Loop} (hp : LinkValid p) {q : ι → Loop} {i : ι}
    (rest : ∀ j, j ≠ i → p j = q j) (hs : Simple (q i))
    (hd : Disjoint (locus (q i)) (obstacle p i)) : LinkValid q := by
  refine ⟨fun j => ?_,fun j k hjk => ?_⟩
  · by_cases h : j = i
    · exact h ▸ hs
    · rw [←rest _ h]; exact hp.1 j
  · by_cases hj : j = i
    · subst j
      rw [← rest k hjk.symm]
      have hsub : locus (p k) ⊆ obstacle p i := fun _ hx => ⟨k,hjk.symm,hx⟩
      exact hd.mono_right hsub
    by_cases hk : k = i
    · subst k
      rw [← rest j hj]
      have hsub : locus (p j) ⊆ obstacle p i := fun _ hx => ⟨j,hj,hx⟩
      exact (hd.mono_right hsub).symm
    rw [←rest _ hj,←rest _ hk]
    exact hp.2 _ _ hjk

theorem disjoint_obstacle {p : ι → Loop} (hp : LinkValid p) (i : ι) :
    Disjoint (locus (p i)) (obstacle p i) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨j,hj,hy⟩
  exact Set.disjoint_left.mp (hp.2 i j hj.symm) hx hy

/-- Change a finite set of coordinates one at a time. All intermediate configurations
use coordinate values from the two endpoints. -/
theorem change_coordinates {κ α β : Type*} [Fintype κ] {P : (κ → α) → Prop}
    {F : (κ → α) → β} {R : β → β → Prop} {x y : κ → α}
    (mix : ∀ v, (∀ j, v j = x j ∨ v j = y j) → P v)
    (one : ∀ v w, P v → P w → ∀ i, (∀ j, j ≠ i → v j = w j) →
      Relation.ReflTransGen R (F v) (F w)) :
    Relation.ReflTransGen R (F x) (F y) := by
  classical
  let z (s : Finset κ) (i : κ) := if i ∈ s then y i else x i
  have hz (s : Finset κ) : P (z s) := mix _ (fun i => by by_cases hi : i ∈ s <;> simp [z,hi])
  have aux (s : Finset κ) : Relation.ReflTransGen R (F x) (F (z s)) := by
    induction s using Finset.induction with
    | empty => simpa [z] using Relation.ReflTransGen.refl (r := R) (a := F x)
    | insert i s hi ih =>
      exact ih.trans (one _ _ (hz _) (hz _) i (by intro j hj; simp [z,hj]))
  simpa [z] using aux Finset.univ

theorem same_loci [Fintype ι] {p q : ι → Loop} (hp : LinkValid p) (hq : LinkValid q)
    (hs : ∀ i, locus (p i) = locus (q i)) : Movie p q := by
  apply change_coordinates (F := id) (P := fun v => LinkValid v ∧ ∀ i, locus (v i) = locus (p i))
  · intro v h
    have he (i) : locus (v i) = locus (p i) := (h i).elim (fun e => e ▸ rfl) (fun e => e ▸ (hs i).symm)
    refine ⟨⟨fun i => (h i).elim (fun e => e ▸ hp.1 i) (fun e => e ▸ hq.1 i), ?_⟩, he⟩
    intro i j hij
    rw [he,he]; exact hp.2 i j hij
  · intro v w hv hw i rest
    exact .single ⟨hv.1,hw.1,i,rest,Or.inl ((hv.2 i).trans (hw.2 i).symm)⟩

end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
