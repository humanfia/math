import Submission.Obl.RankMarkedCut.Blocks
import Submission.Obl.RankMinimalGraph.Core

namespace Submission.Obl.RankMarkedCut

open Submission.Obl.RankMinimalGraph

variable {D E X : Type*} {α G : Type} [Group G]

/-- The filtered core keeps exactly its exterior port letters. -/
theorem filter_core (mark : X → Bool) (l : D → X) (g : D → List X)
    (L : List D)
    (hl : ∀ i ∈ L, mark (l i) = true)
    (hg : ∀ i ∈ L, ∀ u ∈ g i, mark u = false) :
    (core l g L).filter mark = L.map l := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := hl a (by simp)
    have hga : (g a).filter mark = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro u hu
      simp [hg a (by simp) u hu]
    cases L with
    | nil => simp [ha]
    | cons b L =>
      rw [core_cons_cons, List.filter_append, List.filter_append]
      simp only [List.filter_singleton, ha, ↓reduceIte, hga, List.append_nil]
      rw [ih (fun i hi => hl i (by simp [hi])) (fun i hi => hg i (by simp [hi]))]
      rfl

/-- The exterior port letters occur in the core even with arbitrary gaps. -/
theorem letters_sublist_core (l : D → X) (g : D → List X) (L : List D) :
    (L.map l).Sublist (core l g L) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases L with
    | nil => simp
    | cons b L =>
      rw [core_cons_cons, List.map_cons]
      change (l a :: (b :: L).map l).Sublist (l a :: (g a ++ core l g (b :: L)))
      exact List.Sublist.cons₂ _ (ih.trans (List.sublist_append_right _ _))

/-- The matching convention identifies the two exterior-letter lists. -/
theorem orbit_letters_match (l : D → α × Bool) (ρ : Equiv.Perm D)
    (a b : D) (k : ℕ)
    (hl : ∀ j < k, l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2)) :
    (orbit ρ a k).map l =
      (orbit ρ⁻¹ b k).map (fun i => ((l i).1, !(l i).2)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [orbit, List.getElem_map, List.getElem_range]
    exact hl j (by simpa using hj)

/-- Equality of exterior letters and of internal gap values determines the core value. -/
theorem core_value_eq (x : α → G)
    (l : D → α × Bool) (g : D → List (α × Bool))
    (l' : E → α × Bool) (g' : E → List (α × Bool))
    (L : List D) (R : List E)
    (hl : L.map l = R.map l')
    (hg : L.dropLast.map (fun i => wordValue x (g i)) =
      R.dropLast.map (fun i => wordValue x (g' i))) :
    wordValue x (core l g L) = wordValue x (core l' g' R) := by
  induction L generalizing R with
  | nil =>
    have hR : R = [] := by
      apply List.eq_nil_of_length_eq_zero
      simpa using congrArg List.length hl.symm
    subst R
    rfl
  | cons a L ih =>
    cases R with
    | nil => simp at hl
    | cons b R =>
      have hab : l a = l' b := (List.cons.inj hl).1
      have hLR : L.map l = R.map l' := (List.cons.inj hl).2
      cases L with
      | nil =>
        have hR : R = [] := by
          apply List.eq_nil_of_length_eq_zero
          simpa using congrArg List.length hLR.symm
        subst R
        simp [hab]
      | cons a' L =>
        cases R with
        | nil => simp at hLR
        | cons b' R =>
          have hgap : wordValue x (g a) = wordValue x (g' b) := (List.cons.inj hg).1
          have hrest : (a' :: L).dropLast.map (fun i => wordValue x (g i)) =
              (b' :: R).dropLast.map (fun i => wordValue x (g' i)) := (List.cons.inj hg).2
          rw [core_cons_cons, core_cons_cons, wordValue_append, wordValue_append,
            wordValue_append, wordValue_append, hab, hgap, ih _ hLR hrest]

/-- The raw reversed matching convention identifies the two core values. -/
theorem core_value_match (x : α → G) (l : D → α × Bool)
    (g : D → List (α × Bool)) (ρ : Equiv.Perm D) (a b : D) (k : ℕ)
    (hl : ∀ j < k, l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2))
    (hg : ∀ j, j + 1 < k → wordValue x (g ((ρ ^ j) a)) =
      (wordValue x (g ((ρ⁻¹ ^ (j + 1)) b)))⁻¹) :
    wordValue x (core l g (orbit ρ a k)) =
      wordValue x (core (fun i => ((l i).1, !(l i).2))
        (fun i => inverseWord (g (ρ⁻¹ i))) (orbit ρ⁻¹ b k)) := by
  apply core_value_eq
  · apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [orbit, List.getElem_map, List.getElem_range]
      exact hl j (by simpa using hj)
  · apply List.ext_getElem
    · simp
    · intro j hj hj'
      have hjk : j + 1 < k := by
        simp only [List.length_map, List.length_dropLast, length_orbit] at hj
        omega
      simp only [List.getElem_map, List.getElem_dropLast, orbit, List.getElem_map, List.getElem_range,
        wordValue_inverseWord]
      simpa only [pow_succ', Equiv.Perm.mul_apply] using hg j hjk

end Submission.Obl.RankMarkedCut
